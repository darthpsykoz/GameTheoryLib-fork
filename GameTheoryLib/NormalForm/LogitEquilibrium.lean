module

public import GameTheoryLib.MathlibExtras.GibbsLaw
public import GameTheoryLib.NormalForm.Potential.Mixed

import GameTheoryLib.MathlibExtras.Brouwer
import GameTheoryLib.MathlibExtras.SimplexTopology
import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.OrderClosed

/-!
# Logit equilibria

At a logit equilibrium, each player knows the mixed strategies of the others, but makes mistakes. An
action has a probability proportional to `exp (u / η)`, where `u` is its expected payoff and `η > 0`
is the noise of the player.

Such an equilibrium exists in each finite game. Nobody can gain more than `η * log n` by a change,
where `n` is the number of own actions. So if the noise goes to zero, then the limits are Nash
equilibria. Another view is that the players do not make mistakes, but like to be unpredictable:
logit equilibria are the Nash equilibria if the entropy of the own strategy is added to the payoff.

A two-player zero-sum game has only one logit equilibrium.

## References

* `[LT11]`, §5.4.1
-/

namespace GameTheoryLib.StrategicGame

public section

open Convexity Filter MathlibExtras Set
open scoped Topology

variable {N : Type*} [Fintype N] [DecidableEq N] {G : StrategicGame N ℝ}
  [∀ i, Fintype (G.strategy i)] [∀ i, Nonempty (G.strategy i)] {η : N → ℝ}
  {μ ν : G.mixedExtension.Profile}

/-- Each player chooses the actions with exponential weights for the expected payoffs. The noise is
`η i` for player `i`.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), Definition
150. -/
@[expose]
def IsLogitEquilibrium (G : StrategicGame N ℝ) [∀ i, Fintype (G.strategy i)]
    [∀ i, Nonempty (G.strategy i)] (η : N → ℝ) (μ : G.mixedExtension.Profile) : Prop :=
  ∀ i, μ i = gibbs (η i) fun a => G.expectedPayoff (deviate μ i (.single a)) i

/-- At a logit equilibrium, all actions are in use. -/
theorem IsLogitEquilibrium.weights_pos (h : G.IsLogitEquilibrium η μ) (i : N)
    (a : G.strategy i) : 0 < (μ i).weights a := by
  rw [h i]
  exact gibbs_weights_pos _ _ a

/-- At a logit equilibrium, better actions are more frequent. -/
theorem IsLogitEquilibrium.weights_lt_iff (h : G.IsLogitEquilibrium η μ) {i : N} (hη : 0 < η i)
    {a b : G.strategy i} : (μ i).weights a < (μ i).weights b ↔
      G.expectedPayoff (deviate μ i (.single a)) i <
        G.expectedPayoff (deviate μ i (.single b)) i := by
  have h₁ := gibbs_weights_lt_iff hη (a := a) (b := b)
    (u := fun a => G.expectedPayoff (deviate μ i (.single a)) i)
  rwa [← h i] at h₁

omit [∀ i, Nonempty (G.strategy i)] in
private theorem expectedPayoff_deviate_eq_sum (μ : G.mixedExtension.Profile) (i : N)
    (p : MixedStrategy (G.strategy i)) : G.expectedPayoff (deviate μ i p) i =
      ∑ a, p.weights a * G.expectedPayoff (deviate μ i (.single a)) i := by
  rw [G.expectedPayoff_update μ i p, iConvexComb_eq_univ_sum]

/-- **A logit equilibrium is almost a Nash equilibrium.** Nobody gains more than `η * log n`, where
`n` is the number of own actions. -/
theorem IsLogitEquilibrium.expectedPayoff_deviate_le (h : G.IsLogitEquilibrium η μ) {i : N}
    (hη : 0 < η i) (p : MixedStrategy (G.strategy i)) :
    G.expectedPayoff (deviate μ i p) i ≤
      G.expectedPayoff μ i + η i * Real.log (Fintype.card (G.strategy i)) := by
  have hμ : G.expectedPayoff μ i =
      ∑ a, (μ i).weights a * G.expectedPayoff (deviate μ i (.single a)) i := by
    rw [← expectedPayoff_deviate_eq_sum, deviate_eq_self]
  have hle (a : G.strategy i) : G.expectedPayoff (deviate μ i (.single a)) i ≤
      G.expectedPayoff μ i + η i * Real.log (Fintype.card (G.strategy i)) := by
    rw [hμ]
    conv_rhs => rw [h i]
    exact le_sum_gibbs_add hη (fun a => G.expectedPayoff (deviate μ i (.single a)) i) a
  rw [expectedPayoff_deviate_eq_sum]
  refine (Finset.sum_le_sum fun a _ =>
    mul_le_mul_of_nonneg_left (hle a) (p.weights_nonneg a)).trans_eq ?_
  rw [← Finset.sum_mul, p.total_of_fintype, one_mul]

/-- **Logit equilibria and the entropy.** A profile is a logit equilibrium if and only if it is a
Nash equilibrium of the game where the entropy of the own strategy, times `η`, is added to the
payoff.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), Lemma 5,
without a proof. -/
theorem isLogitEquilibrium_iff (hη : ∀ i, 0 < η i) :
    G.IsLogitEquilibrium η μ ↔ ∀ i (p : MixedStrategy (G.strategy i)),
      G.expectedPayoff (deviate μ i p) i -
          η i * ∑ a, p.weights a * Real.log (p.weights a) ≤
        G.expectedPayoff μ i - η i * ∑ a, (μ i).weights a * Real.log ((μ i).weights a) := by
  refine forall_congr' fun i => ?_
  rw [eq_gibbs_iff (hη i)]
  simp only [← expectedPayoff_deviate_eq_sum, deviate_eq_self]

/-- **Potential games.** Take the potential plus the entropies of all players, times their noise.
Each mixed profile where this is maximal is a logit equilibrium. -/
theorem IsExactPotential.isLogitEquilibrium {Φ : G.Profile → ℝ} (hΦ : G.IsExactPotential Φ)
    (hη : ∀ i, 0 < η i) (hμ : ∀ ν : G.mixedExtension.Profile,
      G.expectedValue Φ ν - ∑ i, η i * ∑ a, (ν i).weights a * Real.log ((ν i).weights a) ≤
        G.expectedValue Φ μ - ∑ i, η i * ∑ a, (μ i).weights a * Real.log ((μ i).weights a)) :
    G.IsLogitEquilibrium η μ := by
  refine (isLogitEquilibrium_iff hη).2 fun i p => ?_
  have h₁ := hμ (deviate μ i p)
  have h₂ : G.expectedValue Φ (deviate μ i p) - G.expectedValue Φ μ =
      G.expectedPayoff (deviate μ i p) i - G.expectedPayoff μ i := hΦ.mixedExtension μ i p
  have h₃ : ∑ j ∈ Finset.univ.erase i, η j *
      ∑ a, (deviate μ i p j).weights a * Real.log ((deviate μ i p j).weights a) =
        ∑ j ∈ Finset.univ.erase i, η j * ∑ a, (μ j).weights a * Real.log ((μ j).weights a) :=
    Finset.sum_congr rfl fun j hj => by rw [deviate_of_ne _ _ (Finset.ne_of_mem_erase hj)]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i), deviate_self, h₃] at h₁
  linarith

/-! ### Existence and small noise -/

/-- The expected payoff of an action as a polynomial in the weights of the others. -/
private noncomputable def pay (G : StrategicGame N ℝ) [∀ i, Fintype (G.strategy i)]
    (x : ∀ i, G.strategy i → ℝ) (i : N) (a : G.strategy i) : ℝ :=
  open Classical in
  ∑ s : G.Profile, (∏ j ∈ Finset.univ.erase i, x j (s j)) * (if s i = a then G.payoff s i else 0)

omit [∀ i, Nonempty (G.strategy i)] in
private theorem pay_eq (μ : G.mixedExtension.Profile) (i : N) (a : G.strategy i) :
    pay G (fun j => ⇑(μ j).weights) i a = G.expectedPayoff (deviate μ i (.single a)) i := by
  classical
  rw [pay, expectedPayoff_eq_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hprod : ∏ j ∈ Finset.univ.erase i, (deviate μ i (.single a) j).weights (s j) =
      ∏ j ∈ Finset.univ.erase i, (μ j).weights (s j) :=
    Finset.prod_congr rfl fun j hj => by rw [deviate_of_ne _ _ (Finset.ne_of_mem_erase hj)]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), deviate_self, hprod,
    StdSimplex.weights_single, Finsupp.single_apply]
  by_cases h : s i = a
  · rw [ite_eq_left h, ite_eq_left h.symm, one_mul]
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h), mul_zero, zero_mul, zero_mul]

omit [∀ i, Nonempty (G.strategy i)] in
private theorem continuous_pay (i : N) (a : G.strategy i) : Continuous fun x => pay G x i a := by
  unfold pay
  fun_prop

/-- **Each finite game has a logit equilibrium**, for all noise levels. -/
theorem exists_isLogitEquilibrium (G : StrategicGame N ℝ) [∀ i, Fintype (G.strategy i)]
    [∀ i, Nonempty (G.strategy i)] (η : N → ℝ) : ∃ μ, G.IsLogitEquilibrium η μ := by
  let W (i : N) : Set (G.strategy i → ℝ) := range fun p : MixedStrategy (G.strategy i) => ⇑p.weights
  let f (x : ∀ i, G.strategy i → ℝ) (i : N) (a : G.strategy i) : ℝ :=
    Real.exp (pay G x i a / η i) / ∑ b, Real.exp (pay G x i b / η i)
  have hf (μ : G.mixedExtension.Profile) (i : N) : f (fun j => ⇑(μ j).weights) i =
      ⇑(gibbs (η i) fun a => G.expectedPayoff (deviate μ i (.single a)) i).weights := by
    funext a
    simp only [f, pay_eq, gibbs_weights_eq]
  have hcont : Continuous f := by
    refine continuous_pi fun i => continuous_pi fun a => ?_
    have h (b : G.strategy i) : Continuous fun x => Real.exp (pay G x i b / η i) :=
      Real.continuous_exp.comp ((continuous_pay i b).div_const _)
    exact (h a).div (continuous_finsetSum _ fun b _ => h b) fun x =>
      (Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty).ne'
  obtain ⟨x, hx, hfix⟩ := exists_fixedPoint_of_isCompact_convex (f := f) (C := univ.pi W)
    (univ_pi_nonempty_iff.2 fun i => range_nonempty _)
    (isCompact_univ_pi fun i =>
      isCompact_range (StdSimplex.isEmbedding_toFun_comp_weights ℝ _).continuous)
    (convex_pi fun i _ => convex_range_weights _) hcont.continuousOn (fun x hx i _ => by
      choose μ hμ using fun i => hx i (mem_univ i)
      obtain rfl : (fun j => ⇑(μ j).weights) = x := funext hμ
      rw [hf]
      exact ⟨_, rfl⟩)
  choose μ hμ using fun i => hx i (mem_univ i)
  obtain rfl : (fun j => ⇑(μ j).weights) = x := funext hμ
  refine ⟨μ, fun i => StdSimplex.weights_inj.1 (DFunLike.coe_injective ?_)⟩
  rw [← hf]
  exact (congrFun hfix i).symm

/-- **Little noise.** If the noise of all players goes to zero, then the limits of logit equilibria
are Nash equilibria. -/
theorem isNashEquilibrium_of_tendsto_isLogitEquilibrium {ι : Type*} {l : Filter ι} [l.NeBot]
    {η : ι → N → ℝ} {ν : ι → G.mixedExtension.Profile} (hη : ∀ k i, 0 < η k i)
    (hη₀ : ∀ i, Tendsto (fun k => η k i) l (𝓝 0)) (h : ∀ k, G.IsLogitEquilibrium (η k) (ν k))
    (hν : ∀ i a, Tendsto (fun k => (ν k i).weights a) l (𝓝 ((μ i).weights a))) :
    G.mixedExtension.IsNashEquilibrium μ := by
  have hweights : Tendsto (fun k j => ⇑(ν k j).weights) l (𝓝 fun j => ⇑(μ j).weights) :=
    tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun a => hν i a
  have hpay (i : N) (a : G.strategy i) :
      Tendsto (fun k => G.expectedPayoff (deviate (ν k) i (.single a)) i) l
        (𝓝 (G.expectedPayoff (deviate μ i (.single a)) i)) := by
    simp only [← pay_eq]
    exact ((continuous_pay i a).tendsto _).comp hweights
  intro i p
  have hown : Tendsto (fun k => G.expectedPayoff (ν k) i) l (𝓝 (G.expectedPayoff μ i)) := by
    have h₁ (ν : G.mixedExtension.Profile) : G.expectedPayoff ν i =
        ∑ a, (ν i).weights a * G.expectedPayoff (deviate ν i (.single a)) i := by
      rw [← expectedPayoff_deviate_eq_sum, deviate_eq_self]
    simp only [h₁ (ν _), h₁ μ]
    exact tendsto_finsetSum _ fun a _ => (hν i a).mul (hpay i a)
  have h₂ := hown.add ((hη₀ i).mul_const (Real.log (Fintype.card (G.strategy i))))
  rw [zero_mul, add_zero] at h₂
  have h₃ : Tendsto (fun k => G.expectedPayoff (deviate (ν k) i p) i) l
      (𝓝 (G.expectedPayoff (deviate μ i p) i)) := by
    simp only [expectedPayoff_deviate_eq_sum _ i p]
    exact tendsto_finsetSum _ fun a _ => (hpay i a).const_mul _
  exact le_of_tendsto_of_tendsto' h₃ h₂ fun k => (h k).expectedPayoff_deviate_le (hη k i) p

end

end GameTheoryLib.StrategicGame

namespace GameTheoryLib.TwoPlayerGame

public section

open Convexity MathlibExtras StrategicGame

universe u

/-- **A zero-sum game has only one logit equilibrium**, for each noise. -/
theorem isLogitEquilibrium_unique {A B : Type u} {G : TwoPlayerGame A B ℝ}
    [∀ i, Fintype (G.toStrategicGame.strategy i)] [∀ i, Nonempty (G.toStrategicGame.strategy i)]
    (h₀ : ∀ a b, G.payoff₁ a b + G.payoff₂ a b = 0) {η : TwoPlayer → ℝ} (hη : ∀ i, 0 < η i)
    {μ ν : G.toStrategicGame.mixedExtension.Profile} (hμ : G.toStrategicGame.IsLogitEquilibrium η μ)
    (hν : G.toStrategicGame.IsLogitEquilibrium η ν) : μ = ν := by
  let H := G.toStrategicGame
  have hzero (κ : H.mixedExtension.Profile) :
      H.expectedPayoff κ .row + H.expectedPayoff κ .col = 0 := by
    let p : MixedStrategy A := κ .row
    let q : MixedStrategy B := κ .col
    calc H.expectedPayoff κ .row + H.expectedPayoff κ .col =
          p.iConvexComb (fun a => q.iConvexComb fun b => G.payoff₁ a b) +
            p.iConvexComb (fun a => q.iConvexComb fun b => G.payoff₂ a b) :=
          congrArg₂ (· + ·) (G.expectedPayoff_eq_iConvexComb κ .row)
            (G.expectedPayoff_eq_iConvexComb κ .col)
      _ = 0 := by
          rw [← iConvexComb_add]
          simp only [← iConvexComb_add, h₀, iConvexComb_const]
  let D (i : TwoPlayer) : ℝ := ∑ a, ((μ i).weights a - (ν i).weights a) *
    (H.expectedPayoff (deviate μ i (.single a)) i - H.expectedPayoff (deviate ν i (.single a)) i)
  have hD (i : TwoPlayer) : D i = H.expectedPayoff μ i - H.expectedPayoff (deviate ν i (μ i)) i -
      (H.expectedPayoff (deviate μ i (ν i)) i - H.expectedPayoff ν i) := by
    have h (κ : H.mixedExtension.Profile) (p : MixedStrategy (H.strategy i)) :
        H.expectedPayoff (deviate κ i p) i =
          ∑ a, p.weights a * H.expectedPayoff (deviate κ i (.single a)) i := by
      rw [H.expectedPayoff_update κ i p, iConvexComb_eq_univ_sum]
    have hμ' := h μ (μ i)
    have hν' := h ν (ν i)
    rw [deviate_eq_self] at hμ' hν'
    rw [hμ', hν', h ν (μ i), h μ (ν i)]
    simp only [D, sub_mul, mul_sub, Finset.sum_sub_distrib]
    ring
  have hD₀ (i : TwoPlayer) : 0 ≤ D i := by
    simp only [D]
    rw [hμ i, hν i]
    exact sum_gibbs_sub_mul_nonneg (hη i) _ _
  have h₁ : deviate μ .row (ν .row) = deviate ν .col (μ .col) := by
    funext i
    cases i <;> simp [deviate]
  have h₂ : deviate ν .row (μ .row) = deviate μ .col (ν .col) := by
    funext i
    cases i <;> simp [deviate]
  have hsum : D .row + D .col = 0 := by
    rw [hD, hD, h₁, h₂]
    linarith [hzero μ, hzero ν, hzero (deviate ν .col (μ .col)), hzero (deviate μ .col (ν .col))]
  funext i
  have hi : D i ≤ 0 := by cases i <;> linarith [hD₀ .row, hD₀ .col]
  rw [hμ i, hν i]
  refine gibbs_eq_of_sum_nonpos (hη i) ?_
  simp only [D] at hi
  rw [hμ i, hν i] at hi
  exact hi

end

end GameTheoryLib.TwoPlayerGame
