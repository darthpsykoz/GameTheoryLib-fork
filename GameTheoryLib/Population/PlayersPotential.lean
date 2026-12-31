module

public import GameTheoryLib.NormalForm.Potential.Mixed
public import GameTheoryLib.Population.BestResponse
public import GameTheoryLib.Population.Players

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Learning in finite potential games

The players of a finite game change their mixed strategies in continuous time. If each player is a
class of agents, then all results for large populations with several classes apply.

If the game has a weighted potential, then its expected value is a potential of the game with
classes (`IsWeightedPotential.isPotential_toClassGame`). So the best response dynamics, which exist
for all finite games (`exists_isBestResponsePath_toClassGame`), only have equilibria as limit points
(`IsWeightedPotential.isNashEquilibrium_of_mapClusterPt`). The same is true if the players compare
their actions (`IsWeightedPotential.isNashEquilibrium_of_comparisonRule`).

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), equations
(3.63) and (3.64), for the dynamics.
-/

namespace GameTheoryLib.StrategicGame

public section

open Convexity ClassGame Filter MathlibExtras Set
open scoped Topology

variable {N : Type*} [Fintype N] [DecidableEq N] {G : StrategicGame N ℝ}
  [∀ i, Fintype (G.strategy i)]

private theorem isLipschitz_expectedPayoff (i : N) :
    IsLipschitzOnStates (A := G.strategy) fun x => G.expectedPayoff x i := by
  simp only [expectedPayoff_eq_sum]
  exact IsLipschitzOnStates.sum _ fun a _ => (IsLipschitzOnStates.prod _ fun j _ =>
    IsLipschitzOnStates.weights j (a j)).mul (IsLipschitzOnStates.const _)

private theorem expectedPayoff_single_eq (x : G.mixedExtension.Profile) (i : N) (c : G.strategy i)
    (k : N) : G.expectedPayoff (deviate (G := G.mixedExtension) x i (.single c)) k =
      ∑ a : G.Profile, (StdSimplex.single c : StdSimplex ℝ (G.strategy i)).weights (a i) *
        (∏ j ∈ Finset.univ.erase i, (x j).weights (a j)) * G.payoff a k := by
  rw [expectedPayoff_eq_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  congr 2
  · simp [deviate]
  · refine Finset.prod_congr rfl fun j hj => ?_
    simp [deviate, Finset.ne_of_mem_erase hj]

/-- The payoffs of the classes are Lipschitz in the state. -/
theorem isLipschitzOnStates_payoff_toClassGame (i : N) (c : G.strategy i) :
    IsLipschitzOnStates fun x => G.toClassGame.payoff x i c := by
  simp only [toClassGame, expectedPayoff_single_eq]
  exact IsLipschitzOnStates.sum _ fun a _ => ((IsLipschitzOnStates.const _).mul
    (IsLipschitzOnStates.prod _ fun j _ => IsLipschitzOnStates.weights j (a j))).mul
      (IsLipschitzOnStates.const _)

omit [∀ i, Fintype (G.strategy i)] in
/-- **Existence.** In each finite game, a path of the best response dynamics starts at each mixed
profile. -/
theorem exists_isBestResponsePath_toClassGame [∀ i, Finite (G.strategy i)]
    (p : G.mixedExtension.Profile) : ∃ y, G.toClassGame.IsBestResponsePath y ∧ y 0 = p := by
  have := fun i => Fintype.ofFinite (G.strategy i)
  exact exists_isBestResponsePath isLipschitzOnStates_payoff_toClassGame p

/-- **Expected payoffs along a path.** If the probabilities change at the rates `v`, then the
expected payoff of the player `k` changes at the rate `∑ i, ∑ c, v i c * u i c`, where `u i c` is
the expected payoff of `k` if the player `i` uses `c`. -/
private theorem hasDerivWithinAt_expectedPayoff (k : N) {y : ℝ → G.mixedExtension.Profile}
    {v : ∀ i, G.strategy i → ℝ} {t : ℝ}
    (hv : ∀ i c, HasDerivWithinAt (fun s => (y s i).weights c) (v i c) (Ici 0) t) :
    HasDerivWithinAt (fun s => G.expectedPayoff (y s) k)
      (∑ i, ∑ c, v i c *
        G.expectedPayoff (deviate (G := G.mixedExtension) (y t) i (.single c)) k) (Ici 0) t := by
  have h₁ : HasDerivWithinAt
      (fun s => ∑ a : G.Profile, (∏ j, (y s j).weights (a j)) * G.payoff a k)
      (∑ a : G.Profile, (∑ i, (∏ j ∈ Finset.univ.erase i, (y t j).weights (a j)) • v i (a i)) *
        G.payoff a k) (Ici 0) t :=
    HasDerivWithinAt.fun_sum fun a _ =>
      (HasDerivWithinAt.fun_finsetProd fun j _ => hv j (a j)).mul_const _
  simp only [expectedPayoff_eq_sum G (y _) k]
  refine h₁.congr_deriv ?_
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [expectedPayoff_single_eq, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single (a i)]
  · rw [StdSimplex.weights_single, Finsupp.single_eq_same, smul_eq_mul]
    ring
  · intro c _ hc
    rw [StdSimplex.weights_single, Finsupp.single_eq_of_ne hc.symm]
    ring
  · exact fun h => absurd (Finset.mem_univ _) h

variable {w : N → ℝ} {Φ : G.Profile → ℝ}

/-- **A weighted potential of the game gives a potential of the classes.** If the potential has the
weights `w`, then the class of the player `i` has the weight `(w i)⁻¹`. -/
theorem IsWeightedPotential.isPotential_toClassGame (hΦ : G.IsWeightedPotential w Φ)
    (hw : ∀ i, w i ≠ 0) :
    G.toClassGame.IsPotential (fun i => (w i)⁻¹) (G.expectedValue Φ) := by
  intro y v t hv
  let H : StrategicGame N ℝ := ⟨G.strategy, fun σ _ => Φ σ⟩
  have hval (x : G.mixedExtension.Profile) (k : N) :
      G.expectedValue Φ x = H.expectedPayoff x k := (H.expectedPayoff_eq_expectedValue x k).symm
  let hfin (i : N) : Fintype (H.strategy i) := inferInstanceAs (Fintype (G.strategy i))
  rcases isEmpty_or_nonempty N with hN | ⟨⟨k⟩⟩
  · have : (fun s => G.expectedValue Φ (y s)) = fun _ => G.expectedValue Φ (y t) :=
      funext fun s => congrArg _ (Subsingleton.elim _ _)
    rw [this, Finset.univ_eq_empty, Finset.sum_empty]
    exact hasDerivWithinAt_const t _ _
  -- For a negative time, there is nothing to prove.
  rcases lt_or_ge t 0 with ht | ht
  · refine HasFDerivWithinAt.of_notMem_closure ?_
    rw [closure_Ici]
    exact not_le.2 ht
  have h₁ : HasDerivWithinAt (fun s => G.expectedValue Φ (y s)) (∑ i, ∑ c, v i c *
      G.expectedValue Φ (deviate (G := G.mixedExtension) (y t) i (.single c))) (Ici 0) t := by
    have h₀ := hasDerivWithinAt_expectedPayoff (G := H) k (y := y) hv
    simp only [← hval] at h₀
    exact h₀
  refine h₁.congr_deriv (Finset.sum_congr rfl fun i _ => ?_)
  have hsum : ∑ c, v i c = 0 := by
    have h₂ : HasDerivWithinAt (fun s => ∑ c, (y s i).weights c) (∑ c, v i c) (Ici 0) t :=
      HasDerivWithinAt.fun_sum fun c _ => hv i c
    simp only [StdSimplex.total_of_fintype] at h₂
    exact (uniqueDiffOn_Ici 0 t ht).eq_deriv _ h₂ (hasDerivWithinAt_const t _ _)
  have h₃ (c : G.strategy i) :
      G.expectedValue Φ (deviate (G := G.mixedExtension) (y t) i (.single c)) =
        (w i)⁻¹ * G.toClassGame.payoff (y t) i c +
          (G.expectedValue Φ (y t) - (w i)⁻¹ * G.expectedPayoff (y t) i) := by
    have h₄ := hΦ.mixedExtension (y t) i (.single c)
    simp only [smul_eq_mul] at h₄
    change _ =
      (w i)⁻¹ * G.expectedPayoff (deviate (G := G.mixedExtension) (y t) i (.single c)) i + _
    have := hw i
    field_simp
    linarith
  simp only [h₃, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hsum, zero_mul, add_zero,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun c _ => by ring

/-- The expected value of a function of the profile is Lipschitz in the mixed strategies. -/
theorem isLipschitzOnStates_expectedValue : IsLipschitzOnStates (G.expectedValue Φ) := by
  let H : StrategicGame N ℝ := ⟨G.strategy, fun σ _ => Φ σ⟩
  let hfin (i : N) : Fintype (H.strategy i) := inferInstanceAs (Fintype (G.strategy i))
  rcases isEmpty_or_nonempty N with hN | ⟨⟨k⟩⟩
  · exact ⟨0, fun x y => by rw [Subsingleton.elim x y]; simp⟩
  · exact (isLipschitz_expectedPayoff (G := H) k).congr fun x =>
      H.expectedPayoff_eq_expectedValue x k

variable {y : ℝ → G.mixedExtension.Profile} {z : G.mixedExtension.Profile}

omit [∀ i, Fintype (G.strategy i)] in
/-- **Best responses find equilibria in finite potential games.** Let a finite game have a weighted
potential with positive weights. If a path of the best response dynamics comes close to a mixed
profile again and again, then this profile is a Nash equilibrium. This holds for each start. -/
theorem IsWeightedPotential.isNashEquilibrium_of_mapClusterPt [∀ i, Finite (G.strategy i)]
    (hΦ : G.IsWeightedPotential w Φ) (hw : ∀ i, 0 < w i) (hy : G.toClassGame.IsBestResponsePath y)
    (hz : MapClusterPt z atTop y) : G.mixedExtension.IsNashEquilibrium z := by
  have := fun i => Fintype.ofFinite (G.strategy i)
  exact isNashEquilibrium_toClassGame_iff.1 (hy.isNashEquilibrium_of_mapClusterPt
    (fun i => inv_pos.2 (hw i)) (hΦ.isPotential_toClassGame fun i => (hw i).ne')
      isLipschitzOnStates_expectedValue continuous_payoff_toClassGame hz)

/-- **Comparing players find equilibria in finite potential games.** The players compare the
expected payoffs of two actions and move probability to the better one. The rate is the difference
to the power `γ i > 0`. Then each limit point of a path is a Nash equilibrium. -/
theorem IsWeightedPotential.isNashEquilibrium_of_comparisonRule (hΦ : G.IsWeightedPotential w Φ)
    (hw : ∀ i, 0 < w i) {γ : N → ℝ} (hγ : ∀ i, 0 < γ i)
    (hy : ClassGame.IsRevisionPath (perClass (fun i H => H.comparisonRule (γ i)) G.toClassGame) y)
    (hz : MapClusterPt z atTop y) : G.mixedExtension.IsNashEquilibrium z :=
  isNashEquilibrium_toClassGame_iff.1 (hy.isNashEquilibrium_of_mapClusterPt
    (fun i => inv_pos.2 (hw i)) (hΦ.isPotential_toClassGame fun i => (hw i).ne')
      isLipschitzOnStates_expectedValue.continuous continuous_payoff_toClassGame
        (continuous_drift fun i => continuous_comparisonRule continuous_payoff_toClassGame
          (hγ i).le i)
        (hasPositiveCorrelation_perClass fun i _ =>
          PopulationGame.hasPositiveCorrelation_comparisonRule (hγ i))
        (hasNashStationarity_comparisonRule hγ) hz)

omit [∀ i, Fintype (G.strategy i)] in
/-- **One equilibrium.** If a finite game with a weighted potential has only one equilibrium in
mixed strategies, then each path of the best response dynamics converges to it. -/
theorem IsWeightedPotential.tendsto_of_unique [∀ i, Finite (G.strategy i)]
    (hΦ : G.IsWeightedPotential w Φ) (hw : ∀ i, 0 < w i) (hy : G.toClassGame.IsBestResponsePath y)
    (hz : ∀ x, G.mixedExtension.IsNashEquilibrium x → x = z) : Tendsto y atTop (𝓝 z) := by
  have := fun i => Fintype.ofFinite (G.strategy i)
  exact hy.tendsto_of_forall_isNashEquilibrium (φ := id) (fun i => inv_pos.2 (hw i))
    (hΦ.isPotential_toClassGame fun i => (hw i).ne') isLipschitzOnStates_expectedValue
      continuous_payoff_toClassGame continuous_id fun x hx =>
        hz x (isNashEquilibrium_toClassGame_iff.1 hx)

end

end GameTheoryLib.StrategicGame
