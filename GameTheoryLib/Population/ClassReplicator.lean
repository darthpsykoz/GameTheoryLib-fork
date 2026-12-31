module

public import GameTheoryLib.MathlibExtras.EmpiricalLaw
public import GameTheoryLib.MathlibExtras.RelativeEntropy
public import GameTheoryLib.Population.Classes
public import Mathlib.Analysis.Calculus.Deriv.Basic

import GameTheoryLib.MathlibExtras.Dissipation
import GameTheoryLib.MathlibExtras.GlobalSolution
import GameTheoryLib.MathlibExtras.GrowthRate
import GameTheoryLib.MathlibExtras.Tilt
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The replicator dynamics with several classes

The agents of a large population belong to different classes. In each class, the share of an action
grows if its payoff is higher than the average payoff of this class. For Lipschitz payoffs, there is
a path from each start.

Take a state `p` and give each class a weight. The *advantage* of `p` in a state `y` says how much
more the classes would earn with `p` instead of their choices in `y`. If the advantage is never
negative along a path, then it tends to zero (`IsReplicatorPath.tendsto_advantage`). So the path
goes to the states in which `p` has no advantage.

One case are load games: all classes choose between the same places, and the payoff is a common part
that falls with the load, plus a number for the class and the place. Then the loads converge to the
loads of the equilibria (`IsReplicatorPath.tendsto_loads`), although there can be many equilibria.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), equation
(3.61), for the dynamics. The proofs follow the case of one class in Sandholm, *Population Games and
Deterministic Evolutionary Dynamics* (2015), Section 13.7.5.1.
-/

namespace GameTheoryLib.ClassGame

public section

open Convexity Filter MathlibExtras Set
open scoped NNReal Topology

variable {Θ : Type*} {A : Θ → Type*} {G : ClassGame Θ A}

/-- The path `y` follows the replicator dynamics from the time `0` on: in each class, the share of
an action grows with its payoff minus the average payoff of the class.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), equation
(3.61). The book gives a mass to each class. Here all classes have the mass one. -/
@[expose] def IsReplicatorPath (G : ClassGame Θ A) (y : ℝ → ∀ θ, StdSimplex ℝ (A θ)) : Prop :=
  ∀ t, 0 ≤ t → ∀ θ a, HasDerivWithinAt (fun s => (y s θ).weights a)
    ((y t θ).weights a * (G.payoff (y t) θ a - (y t θ).iConvexComb (G.payoff (y t) θ))) (Ici 0) t

/-- **The advantage of a state.** This is what the classes would earn more with the choices `p`
instead of their own choices in the state `y`. The class `θ` has the weight `w θ`. -/
@[expose] noncomputable def advantage [Fintype Θ] (G : ClassGame Θ A) (w : Θ → ℝ)
    (p y : ∀ θ, StdSimplex ℝ (A θ)) : ℝ :=
  ∑ θ, w θ * ((p θ).iConvexComb (G.payoff y θ) - (y θ).iConvexComb (G.payoff y θ))

/-- A state has no advantage over itself. -/
@[simp]
theorem advantage_self [Fintype Θ] (w : Θ → ℝ) (p : ∀ θ, StdSimplex ℝ (A θ)) :
    G.advantage w p p = 0 := by
  simp [advantage]

/-- A state is an equilibrium if and only if no other state has a positive advantage in it. -/
theorem isNashEquilibrium_iff_advantage_le [Fintype Θ] {w : Θ → ℝ} (hw : ∀ θ, 0 < w θ)
    {x : ∀ θ, StdSimplex ℝ (A θ)} : G.IsNashEquilibrium x ↔ ∀ y, G.advantage w y x ≤ 0 := by
  rw [isNashEquilibrium_iff_sum_le hw]
  simp only [advantage, mul_sub, Finset.sum_sub_distrib, sub_nonpos]

/-- If all members of each class use the same action at the start, then nothing changes along one
path. The replicator dynamics cannot find an action that nobody uses. -/
theorem isReplicatorPath_const_single (a : ∀ θ, A θ) :
    G.IsReplicatorPath fun _ θ => .single (a θ) := by
  intro t _ θ b
  refine (hasDerivWithinAt_const t _ _).congr_deriv ?_
  by_cases h : b = a θ
  · subst h
    simp
  · rw [StdSimplex.weights_single, Finsupp.single_eq_of_ne h, zero_mul]

section Continuous

variable [∀ θ, Finite (A θ)]

/-- The average payoff of fixed choices is continuous in the state. -/
theorem continuous_iConvexComb_payoff (hG : ∀ θ a, Continuous fun x => G.payoff x θ a) (θ : Θ)
    (p : StdSimplex ℝ (A θ)) : Continuous fun y => p.iConvexComb (G.payoff y θ) := by
  have := Fintype.ofFinite (A θ)
  simp only [iConvexComb_eq_univ_sum]
  exact continuous_finsetSum _ fun a _ => continuous_const.mul (hG θ a)

/-- The average payoff of a class is continuous in the state. -/
theorem continuous_iConvexComb_payoff_self (hG : ∀ θ a, Continuous fun x => G.payoff x θ a)
    (θ : Θ) : Continuous fun y : ∀ θ, StdSimplex ℝ (A θ) => (y θ).iConvexComb (G.payoff y θ) := by
  have := Fintype.ofFinite (A θ)
  simp only [iConvexComb_eq_univ_sum]
  exact continuous_finsetSum _ fun a _ =>
    ((StdSimplex.continuous_weights_apply ℝ a).comp (continuous_apply θ)).mul (hG θ a)

/-- The advantage of a state is continuous. -/
theorem continuous_advantage [Fintype Θ] (hG : ∀ θ a, Continuous fun x => G.payoff x θ a)
    (w : Θ → ℝ) (p : ∀ θ, StdSimplex ℝ (A θ)) : Continuous (G.advantage w p) :=
  continuous_finsetSum _ fun θ _ => continuous_const.mul
    ((continuous_iConvexComb_payoff hG θ (p θ)).sub (continuous_iConvexComb_payoff_self hG θ))

end Continuous

/-! ### Existence of paths -/

/-- **Existence of paths.** If the payoffs are Lipschitz in the choices of all classes, then a path
of the replicator dynamics starts at each state. -/
theorem exists_isReplicatorPath [Fintype Θ] [∀ θ, Fintype (A θ)] {K : ℝ}
    (hK : ∀ x y θ a, |G.payoff x θ a - G.payoff y θ a| ≤ K * ∑ ψ, l1Dist (x ψ) (y ψ))
    (x : ∀ θ, StdSimplex ℝ (A θ)) : ∃ y, G.IsReplicatorPath y ∧ y 0 = x := by
  let z (S : (Σ θ, A θ) → ℝ) (θ : Θ) : StdSimplex ℝ (A θ) := tilt (x θ) fun a => S ⟨θ, a⟩
  let v (S : (Σ θ, A θ) → ℝ) (p : Σ θ, A θ) : ℝ := G.payoff (z S) p.1 p.2
  let L : ℝ≥0 := K.toNNReal
  let n : ℝ≥0 := Fintype.card Θ
  have hL (x y : ∀ θ, StdSimplex ℝ (A θ)) (θ : Θ) (a : A θ) :
      |G.payoff x θ a - G.payoff y θ a| ≤ L * ∑ ψ, l1Dist (x ψ) (y ψ) :=
    (hK x y θ a).trans (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal K)
      (Finset.sum_nonneg fun ψ _ => l1Dist_nonneg _ _))
  have hlip : LipschitzWith (L * (n * 4)) v := by
    refine LipschitzWith.of_dist_le_mul fun S T => ?_
    rw [dist_eq_norm, dist_eq_norm, pi_norm_le_iff_of_nonneg (by positivity)]
    intro p
    refine (hL (z S) (z T) p.1 p.2).trans ?_
    rw [NNReal.coe_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ L.coe_nonneg
    calc ∑ ψ, l1Dist (z S ψ) (z T ψ) ≤ ∑ _ψ : Θ, 4 * ‖S - T‖ := by
          refine Finset.sum_le_sum fun ψ _ => (l1Dist_tilt_le _ _ _).trans ?_
          refine mul_le_mul_of_nonneg_left
            ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun a => ?_) zero_le_four
          exact norm_le_pi_norm (S - T) ⟨ψ, a⟩
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          simp only [n, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_ofNat]
          ring
  let M : ℝ≥0 := ⟨∑ p : Σ θ, A θ, |G.payoff x p.1 p.2| + L * (n * 2), by positivity⟩
  have hbound (S : (Σ θ, A θ) → ℝ) : ‖v S‖ ≤ M := by
    rw [pi_norm_le_iff_of_nonneg M.coe_nonneg]
    intro p
    have h₁ := (hL (z S) x p.1 p.2).trans (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun ψ _ => l1Dist_le_two (z S ψ) (x ψ)) L.coe_nonneg)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h₁
    have h₂ : |G.payoff x p.1 p.2| ≤ ∑ p : Σ θ, A θ, |G.payoff x p.1 p.2| :=
      Finset.single_le_sum (f := fun p : Σ θ, A θ => |G.payoff x p.1 p.2|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ p)
    have h₃ := abs_sub_abs_le_abs_sub (G.payoff (z S) p.1 p.2) (G.payoff x p.1 p.2)
    change |G.payoff (z S) p.1 p.2| ≤
      ∑ p : Σ θ, A θ, |G.payoff x p.1 p.2| + L * ((Fintype.card Θ : ℝ≥0) * 2)
    rw [NNReal.coe_natCast]
    linarith
  obtain ⟨S, hS₀, hS⟩ := exists_forall_hasDerivWithinAt_Ici hlip hbound 0
  refine ⟨fun t => z (S t), fun t ht θ a => ?_, funext fun θ => ?_⟩
  · exact hasDerivWithinAt_tilt (x θ) (S := fun t a => S t ⟨θ, a⟩)
      (fun a => hasDerivWithinAt_pi.mp (hS t ht) ⟨θ, a⟩) a
  · change tilt (x θ) (fun a => S 0 ⟨θ, a⟩) = x θ
    rw [hS₀]
    exact tilt_zero _

/-! ### Where the paths go -/

namespace IsReplicatorPath

variable {y : ℝ → ∀ θ, StdSimplex ℝ (A θ)} {t : ℝ} {w : Θ → ℝ} {p : ∀ θ, StdSimplex ℝ (A θ)}

private theorem exists_rate_le [Finite Θ] [∀ θ, Finite (A θ)]
    (hG : ∀ θ a, Continuous fun x => G.payoff x θ a) :
    ∃ C, ∀ x θ a, |G.payoff x θ a - (x θ).iConvexComb (G.payoff x θ)| ≤ C := by
  have := Fintype.ofFinite Θ
  have := fun θ => Fintype.ofFinite (A θ)
  have h (p : Σ θ, A θ) : ∃ C, ∀ x,
      |G.payoff x p.1 p.2 - (x p.1).iConvexComb (G.payoff x p.1)| ≤ C := by
    obtain ⟨C, hC⟩ := (isCompact_range
      ((hG p.1 p.2).sub (continuous_iConvexComb_payoff_self hG p.1)).abs).bddAbove
    exact ⟨C, fun x => hC ⟨x, rfl⟩⟩
  choose C hC using h
  exact ⟨∑ p, |C p|, fun x θ a => (hC ⟨θ, a⟩ x).trans ((le_abs_self _).trans
    (Finset.single_le_sum (f := fun p => |C p|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ (⟨θ, a⟩ : Σ θ, A θ))))⟩

/-- An action that is in use at time `0` never disappears in finite time. -/
theorem weights_pos [Finite Θ] [∀ θ, Finite (A θ)] (h : G.IsReplicatorPath y)
    (hG : ∀ θ a, Continuous fun x => G.payoff x θ a) {θ : Θ} {a : A θ}
    (ha : 0 < (y 0 θ).weights a) (ht : 0 ≤ t) : 0 < (y t θ).weights a := by
  obtain ⟨C, hC⟩ := exists_rate_le hG
  exact (mul_pos ha (Real.exp_pos _)).trans_le (mul_exp_le (c := -C) (fun s hs => h s hs θ a)
    (fun s _ => (y s θ).weights_nonneg a) (fun s _ => (abs_le.1 (hC (y s) θ a)).1) ht)

section Entropy

variable [Fintype Θ] [∀ θ, Fintype (A θ)]

/-- The relative entropy of `p` falls with the rate of the advantage of `p`. -/
theorem hasDerivWithinAt_relEntropy (h : G.IsReplicatorPath y) (ht : 0 ≤ t)
    (hp : ∀ θ a, 0 < (p θ).weights a → 0 < (y t θ).weights a) :
    HasDerivWithinAt (fun t => ∑ θ, w θ * relEntropy (p θ) (y t θ)) (-G.advantage w p (y t))
      (Ici 0) t := by
  have h₁ : HasDerivWithinAt (fun t => ∑ θ, w θ * relEntropy (p θ) (y t θ))
      (∑ θ, w θ * ((y t θ).iConvexComb (G.payoff (y t) θ) -
        (p θ).iConvexComb (G.payoff (y t) θ))) (Ici 0) t :=
    HasDerivWithinAt.fun_sum fun θ _ =>
      (hasDerivWithinAt_relEntropy_of_rate (h t ht θ) (hp θ)).const_mul (w θ)
  refine h₁.congr_deriv ?_
  rw [advantage, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun θ _ => by ring

end Entropy

variable [Fintype Θ] [∀ θ, Finite (A θ)]

/-- **The advantage tends to zero.** Suppose that along a path, the state `p` never has a negative
advantage. At the start, the path has to use the actions of `p`. Then the advantage of `p` tends to
zero. -/
theorem tendsto_advantage (h : G.IsReplicatorPath y)
    (hG : ∀ θ a, Continuous fun x => G.payoff x θ a) (hw : ∀ θ, 0 ≤ w θ)
    (h₀ : ∀ θ a, 0 < (p θ).weights a → 0 < (y 0 θ).weights a)
    (hp : ∀ t, 0 ≤ t → 0 ≤ G.advantage w p (y t)) :
    Tendsto (fun t => G.advantage w p (y t)) atTop (𝓝 0) := by
  have := fun θ => Fintype.ofFinite (A θ)
  obtain ⟨C, hC⟩ := exists_rate_le hG
  have hpos {t : ℝ} (ht : 0 ≤ t) (θ : Θ) (a : A θ) (ha : 0 < (p θ).weights a) :
      0 < (y t θ).weights a := h.weights_pos hG (h₀ θ a ha) ht
  refine tendsto_zero_of_hasDerivWithinAt_neg
    (fun t ht => h.hasDerivWithinAt_relEntropy (w := w) ht (hpos ht))
    (fun t ht => Finset.sum_nonneg fun θ _ => mul_nonneg (hw θ) (relEntropy_nonneg (hpos ht θ))) hp
    (uniformContinuousOn_comp_path (C := C) (continuous_advantage hG w p) h fun t ht θ a => ?_)
  rw [abs_mul, abs_of_nonneg ((y t θ).weights_nonneg a)]
  exact (mul_le_of_le_one_left (abs_nonneg _) ((y t θ).weights_apply_le_one a)).trans (hC _ θ a)

/-- **Where the path goes.** Suppose that a path stays in a closed set `S` and that `p` never has a
negative advantage in `S`. Let `φ` be a continuous function with the value `c` in all states of `S`
in which `p` has no advantage. Then `φ` tends to `c` along the path. -/
theorem tendsto_of_advantage {Y : Type*} [TopologicalSpace Y] (h : G.IsReplicatorPath y)
    (hG : ∀ θ a, Continuous fun x => G.payoff x θ a) (hw : ∀ θ, 0 ≤ w θ)
    (h₀ : ∀ θ a, 0 < (p θ).weights a → 0 < (y 0 θ).weights a)
    {S : Set (∀ θ, StdSimplex ℝ (A θ))} (hS : IsClosed S) (hyS : ∀ t, 0 ≤ t → y t ∈ S)
    (hp : ∀ x ∈ S, 0 ≤ G.advantage w p x) {φ : (∀ θ, StdSimplex ℝ (A θ)) → Y} {c : Y}
    (hφ : Continuous φ) (hc : ∀ x ∈ S, G.advantage w p x = 0 → φ x = c) :
    Tendsto (fun t => φ (y t)) atTop (𝓝 c) := by
  rw [tendsto_nhds]
  intro U hU hcU
  have hlim := h.tendsto_advantage hG hw h₀ fun t ht => hp _ (hyS t ht)
  -- Outside of `U`, the advantage has a positive minimum.
  have hcomp : IsCompact (S ∩ φ ⁻¹' Uᶜ) :=
    (hS.inter (hU.isClosed_compl.preimage hφ)).isCompact
  rcases (S ∩ φ ⁻¹' Uᶜ).eq_empty_or_nonempty with hempty | hne
  · filter_upwards [eventually_ge_atTop 0] with t ht
    by_contra hmem
    exact (hempty ▸ (⟨hyS t ht, hmem⟩ : y t ∈ S ∩ φ ⁻¹' Uᶜ) : y t ∈ (∅ : Set _))
  · obtain ⟨x₀, hx₀, hmin⟩ := hcomp.exists_isMinOn hne (continuous_advantage hG w p).continuousOn
    have hpos : 0 < G.advantage w p x₀ :=
      (hp x₀ hx₀.1).lt_of_ne fun heq => hx₀.2 (hc x₀ hx₀.1 heq.symm ▸ hcU)
    filter_upwards [hlim.eventually_lt_const hpos, eventually_ge_atTop 0] with t hlt ht
    by_contra hmem
    exact absurd (hmin (⟨hyS t ht, hmem⟩ : y t ∈ S ∩ φ ⁻¹' Uᶜ)) (not_le.2 hlt)

end IsReplicatorPath

/-! ### Load games -/

section Loads

variable {B : Type*} {w : StdSimplex ℝ Θ} {d : B → ℝ → ℝ} {e : Θ → B → ℝ}
  {p y : Θ → StdSimplex ℝ B}

private theorem weights_mem (z : StdSimplex ℝ B) (b : B) : z.weights b ∈ Icc (0 : ℝ) 1 :=
  ⟨z.weights_nonneg b, z.weights_apply_le_one b⟩

private theorem weights_load [Fintype Θ] (z : Θ → StdSimplex ℝ B) (b : B) :
    (w.iConvexComb z).weights b = ∑ θ, w.weights θ * (z θ).weights b := by
  rw [weights_iConvexComb_apply, iConvexComb_eq_univ_sum]

/-- The payoffs of a load game are continuous in the state, if they are continuous in the load. -/
theorem continuous_payoff_loadGame [Finite Θ] [Finite B] {c : Θ → B → ℝ → ℝ}
    (hc : ∀ θ b, ContinuousOn (c θ b) (Icc 0 1)) (θ : Θ) (b : B) :
    Continuous fun x => (loadGame w c).payoff x θ b := by
  have := Fintype.ofFinite Θ
  refine (hc θ b).comp_continuous ?_ fun x => weights_mem (w.iConvexComb x) b
  simp only [weights_load]
  exact continuous_finsetSum _ fun ψ _ => continuous_const.mul
    ((StdSimplex.continuous_weights_apply ℝ b).comp (continuous_apply ψ))

/-- A load game has a path from each start, if the payoffs are Lipschitz in the load. -/
theorem exists_isReplicatorPath_loadGame [Finite Θ] [Finite B] {c : Θ → B → ℝ → ℝ} {K : ℝ}
    (hc : ∀ θ b, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, |c θ b s - c θ b t| ≤ K * |s - t|)
    (x : Θ → StdSimplex ℝ B) : ∃ y, (loadGame w c).IsReplicatorPath y ∧ y 0 = x := by
  have := Fintype.ofFinite Θ
  have := Fintype.ofFinite B
  refine exists_isReplicatorPath (K := K) (fun x y θ b => ?_) x
  have hK : 0 ≤ K := by
    have := (abs_nonneg _).trans (hc θ b 1 (right_mem_Icc.2 zero_le_one) 0
      (left_mem_Icc.2 zero_le_one))
    simpa using this
  refine (hc θ b _ (weights_mem _ b) _ (weights_mem _ b)).trans (mul_le_mul_of_nonneg_left ?_ hK)
  rw [weights_load, weights_load, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ψ _ => ?_)
  rw [← mul_sub, abs_mul, abs_of_nonneg (w.weights_nonneg ψ)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (w.weights_apply_le_one ψ)).trans
    (Finset.single_le_sum (f := fun b => |(x ψ).weights b - (y ψ).weights b|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ b))

/-- **The advantage in a load game.** Let the payoff be a common part, plus a number for the class
and the place. The advantage of `p` in the state `y` has two parts. The first part is what the
classes would lose in the state `p` if they changed to `y`. The second part compares the loads. -/
theorem advantage_loadGame_eq [Fintype Θ] [Fintype B] (p y : Θ → StdSimplex ℝ B) :
    (loadGame w fun θ b s => d b s + e θ b).advantage w.weights p y =
      -(loadGame w fun θ b s => d b s + e θ b).advantage w.weights y p +
        ∑ b, ((w.iConvexComb p).weights b - (w.iConvexComb y).weights b) *
          (d b ((w.iConvexComb y).weights b) - d b ((w.iConvexComb p).weights b)) := by
  have h₁ : ∑ b, ((w.iConvexComb p).weights b - (w.iConvexComb y).weights b) *
      (d b ((w.iConvexComb y).weights b) - d b ((w.iConvexComb p).weights b)) =
      ∑ θ, w.weights θ * ∑ b, ((p θ).weights b - (y θ).weights b) *
        (d b ((w.iConvexComb y).weights b) - d b ((w.iConvexComb p).weights b)) := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [weights_load p b, weights_load y b, ← Finset.sum_sub_distrib, Finset.sum_mul]
    exact Finset.sum_congr rfl fun θ _ => by ring
  rw [h₁, advantage, advantage, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun θ _ => ?_
  simp only [iConvexComb_eq_univ_sum, loadGame, ← Finset.sum_sub_distrib, ← mul_neg, ← mul_add,
    ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  exact congrArg _ (Finset.sum_congr rfl fun b _ => by ring)

/-- The part of the advantage that compares the loads is not negative, if the common part falls with
the load. -/
theorem load_mul_nonneg (hd : ∀ b, AntitoneOn (d b) (Icc 0 1)) (p y : Θ → StdSimplex ℝ B) (b : B) :
    0 ≤ ((w.iConvexComb p).weights b - (w.iConvexComb y).weights b) *
      (d b ((w.iConvexComb y).weights b) - d b ((w.iConvexComb p).weights b)) := by
  have hy := weights_mem (w.iConvexComb y) b
  have hp := weights_mem (w.iConvexComb p) b
  rcases le_total ((w.iConvexComb y).weights b) ((w.iConvexComb p).weights b) with h | h
  · exact mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 (hd b hy hp h))
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 h) (sub_nonpos.2 (hd b hp hy h))

/-- **The loads converge.** Let the payoff of a class at a place be a common part that falls with
the load, plus a number for the class and the place. Take an equilibrium `p` and a path that uses
all actions of `p` at the start. Then the loads of the path converge to the loads of `p`. There can
be other equilibria with the same loads, so the states of the single classes need not converge
to `p`. -/
theorem IsReplicatorPath.tendsto_loads [Finite Θ] [Finite B]
    (hd : ∀ b, StrictAntiOn (d b) (Icc 0 1)) (hdc : ∀ b, ContinuousOn (d b) (Icc 0 1))
    (hw : ∀ θ, 0 < w.weights θ) {y : ℝ → Θ → StdSimplex ℝ B}
    (h : (loadGame w fun θ b s => d b s + e θ b).IsReplicatorPath y)
    (hp : (loadGame w fun θ b s => d b s + e θ b).IsNashEquilibrium p)
    (h₀ : ∀ θ b, 0 < (p θ).weights b → 0 < (y 0 θ).weights b) :
    Tendsto (fun t => w.iConvexComb (y t)) atTop (𝓝 (w.iConvexComb p)) := by
  have := Fintype.ofFinite Θ
  have := Fintype.ofFinite B
  have hload (b : B) : Continuous fun x : Θ → StdSimplex ℝ B => (w.iConvexComb x).weights b := by
    simp only [weights_load]
    exact continuous_finsetSum _ fun ψ _ => continuous_const.mul
      ((StdSimplex.continuous_weights_apply ℝ b).comp (continuous_apply ψ))
  have hterm (x : Θ → StdSimplex ℝ B) (b : B) :=
    load_mul_nonneg (w := w) (fun b => (hd b).antitoneOn) p x b
  have hle (x : Θ → StdSimplex ℝ B) := advantage_loadGame_eq (w := w) (d := d) (e := e) p x
  have hneg := (isNashEquilibrium_iff_advantage_le hw).1 hp
  refine h.tendsto_of_advantage (w := w.weights) (p := p) (φ := fun x => w.iConvexComb x)
    (continuous_payoff_loadGame fun θ b => (hdc b).add continuousOn_const) w.weights_nonneg h₀
    isClosed_univ (fun _ _ => mem_univ _) (fun x _ => ?_) ?_ fun x _ hx => ?_
  · rw [hle]
    exact add_nonneg (neg_nonneg.2 (hneg x)) (Finset.sum_nonneg fun b _ => hterm x b)
  · exact (StdSimplex.isEmbedding_toFun_comp_weights ℝ B).continuous_iff.2 (continuous_pi hload)
  · rw [hle] at hx
    have h₁ := (Finset.sum_eq_zero_iff_of_nonneg fun b _ => hterm x b).1
      (le_antisymm (by linarith [hneg x]) (Finset.sum_nonneg fun b _ => hterm x b))
    refine StdSimplex.weights_inj.1 (Finsupp.ext fun b => ?_)
    rcases mul_eq_zero.1 (h₁ b (Finset.mem_univ b)) with h | h
    · exact (sub_eq_zero.1 h).symm
    · exact (hd b).injOn (weights_mem _ b) (weights_mem _ b) (sub_eq_zero.1 h)

end Loads

end

end GameTheoryLib.ClassGame
