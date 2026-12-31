module

public import GameTheoryLib.MathlibExtras.EmpiricalLaw
public import GameTheoryLib.NormalForm.MixedStrategy
public import Mathlib.Analysis.Calculus.Deriv.Basic

import GameTheoryLib.MathlibExtras.GlobalSolution
import GameTheoryLib.MathlibExtras.Tilt
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The replicator dynamics of a game with several players

Each player has a mixed strategy, and it changes with the time. The share of an action grows if its
payoff is larger than the average payoff of the player. For each finite game and each start, there
is a path that follows these dynamics for all times (`exists_isReplicatorPath`).

For one large population, see `GameTheoryLib.Population.Replicator`. The proof uses scores in the
same way: the score of an action is its accumulated payoff.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), equation
(6.17).
-/

namespace GameTheoryLib.StrategicGame

public section

open Convexity MathlibExtras Set
open scoped NNReal

variable {N : Type*} [Fintype N] [DecidableEq N] {G : StrategicGame N ℝ}

/-- The replicator dynamics of a game with several players: the share of an action grows with the
payoff of this action minus the average payoff.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), equation
(6.17). -/
@[expose] noncomputable def replicator (G : StrategicGame N ℝ) (x : G.mixedExtension.Profile)
    (i : N) (c : G.strategy i) : ℝ :=
  (x i).weights c * (G.expectedPayoff (deviate x i (.single c)) i - G.expectedPayoff x i)

/-- The path `y` follows the replicator dynamics from the time `0` on. -/
@[expose] def IsReplicatorPath (G : StrategicGame N ℝ) (y : ℝ → G.mixedExtension.Profile) : Prop :=
  ∀ t, 0 ≤ t → ∀ i c, HasDerivWithinAt (fun s => (y s i).weights c) (replicator G (y t) i c)
    (Set.Ici 0) t

omit [DecidableEq N] in
/-- The probabilities of a profile under two independent products differ by at most the sum of the
distances of the strategies. -/
theorem abs_prod_weights_sub_le {A : N → Type*} [∀ i, Fintype (A i)]
    (x y : ∀ i, MixedStrategy (A i)) (a : ∀ i, A i) :
    |∏ j, (x j).weights (a j) - ∏ j, (y j).weights (a j)| ≤ ∑ j, l1Dist (x j) (y j) := by
  classical
  have h (s : Finset N) : |∏ j ∈ s, (x j).weights (a j) - ∏ j ∈ s, (y j).weights (a j)| ≤
      ∑ j ∈ s, l1Dist (x j) (y j) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.sum_insert hi]
      have h₁ : |∏ j ∈ s, (y j).weights (a j)| ≤ 1 := by
        rw [abs_of_nonneg (Finset.prod_nonneg fun j _ => (y j).weights_nonneg _)]
        exact Finset.prod_le_one₀ (fun j _ => (y j).weights_nonneg _)
          fun j _ => (y j).weights_apply_le_one _
      have h₂ : |(x i).weights (a i)| ≤ 1 := by
        rw [abs_of_nonneg ((x i).weights_nonneg _)]
        exact (x i).weights_apply_le_one _
      have h₃ : |(x i).weights (a i) - (y i).weights (a i)| ≤ l1Dist (x i) (y i) :=
        Finset.single_le_sum (f := fun b => |(x i).weights b - (y i).weights b|)
          (fun _ _ => abs_nonneg _) (Finset.mem_univ (a i))
      calc |(x i).weights (a i) * ∏ j ∈ s, (x j).weights (a j) -
            (y i).weights (a i) * ∏ j ∈ s, (y j).weights (a j)|
          = |((x i).weights (a i) - (y i).weights (a i)) * ∏ j ∈ s, (y j).weights (a j) +
              (x i).weights (a i) *
                (∏ j ∈ s, (x j).weights (a j) - ∏ j ∈ s, (y j).weights (a j))| := by
            congr 1
            ring
        _ ≤ l1Dist (x i) (y i) * 1 + 1 * ∑ j ∈ s, l1Dist (x j) (y j) := by
            refine (abs_add_le _ _).trans ?_
            rw [abs_mul, abs_mul]
            exact add_le_add (mul_le_mul h₃ h₁ (abs_nonneg _) ((abs_nonneg _).trans h₃))
              (mul_le_mul h₂ ih (abs_nonneg _) zero_le_one)
        _ = _ := by ring
  exact h Finset.univ

/-- **The replicator dynamics have solutions.** For each finite game and each start, there is a path
that follows the replicator dynamics for all times. -/
theorem exists_isReplicatorPath [∀ i, Finite (G.strategy i)] (x : G.mixedExtension.Profile) :
    ∃ y, IsReplicatorPath G y ∧ y 0 = x := by
  classical
  have := fun i => Fintype.ofFinite (G.strategy i)
  let z (S : (Σ i, G.strategy i) → ℝ) : G.mixedExtension.Profile :=
    fun i => tilt (x i) fun c => S ⟨i, c⟩
  let v (S : (Σ i, G.strategy i) → ℝ) (p : Σ i, G.strategy i) : ℝ :=
    G.expectedPayoff (deviate (G := G.mixedExtension) (z S) p.1 (StdSimplex.single p.2)) p.1
  let M : ℝ≥0 := ⟨∑ a : G.Profile, ∑ i, |G.payoff a i|, by positivity⟩
  have hM (a : G.Profile) (i : N) : |G.payoff a i| ≤ M :=
    (Finset.single_le_sum (f := fun i => |G.payoff a i|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ i)).trans (Finset.single_le_sum (f := fun a => ∑ i, |G.payoff a i|)
        (fun _ _ => by positivity) (Finset.mem_univ a))
  have hv (S : (Σ i, G.strategy i) → ℝ) (p : Σ i, G.strategy i) :
      v S p = ∑ a : G.Profile, (∏ j, (z S j).weights (a j)) * G.payoff (deviate a p.1 p.2) p.1 := by
    refine (G.iConvexComb_independentProduct_deviate (z S) p.1 p.2).symm.trans ?_
    rw [iConvexComb_eq_univ_sum]
    simp only [independentProduct_weights]
  have hz (S T : (Σ i, G.strategy i) → ℝ) :
      ∑ j, l1Dist (z S j) (z T j) ≤ Fintype.card N * (4 * ‖S - T‖) := by
    rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
    refine Finset.sum_le_sum fun j _ => (l1Dist_tilt_le _ _ _).trans ?_
    refine mul_le_mul_of_nonneg_left ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun c => ?_)
      zero_le_four
    exact norm_le_pi_norm (S - T) ⟨j, c⟩
  let n : ℝ≥0 := Fintype.card G.Profile
  let m : ℝ≥0 := Fintype.card N
  have hlip : LipschitzWith (n * (m * 4 * M)) v := by
    refine LipschitzWith.of_dist_le_mul fun S T => ?_
    rw [dist_eq_norm, dist_eq_norm, pi_norm_le_iff_of_nonneg (by positivity)]
    intro p
    rw [Pi.sub_apply, hv, hv, ← Finset.sum_sub_distrib, Real.norm_eq_abs]
    calc _ ≤ ∑ _a : G.Profile, (m * 4 * M * ‖S - T‖ : ℝ) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
          rw [← sub_mul, abs_mul]
          calc _ ≤ (Fintype.card N * (4 * ‖S - T‖)) * (M : ℝ) :=
                mul_le_mul ((abs_prod_weights_sub_le _ _ a).trans (hz S T)) (hM _ _)
                  (abs_nonneg _) (by positivity)
            _ = _ := by
                simp only [m, NNReal.coe_natCast]
                ring
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          simp only [n, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_ofNat]
          ring
  have hbound (S : (Σ i, G.strategy i) → ℝ) : ‖v S‖ ≤ M := by
    rw [pi_norm_le_iff_of_nonneg M.coe_nonneg]
    intro p
    change |G.expectedPayoff (deviate (G := G.mixedExtension) (z S) p.1 (StdSimplex.single p.2))
      p.1| ≤ M
    rw [← iConvexComb_independentProduct_deviate, abs_le]
    constructor
    · rw [← iConvexComb_const (independentProduct (z S)) (-(M : ℝ))]
      exact iConvexComb_mono fun a _ => (abs_le.1 (hM _ _)).1
    · rw [← iConvexComb_const (independentProduct (z S)) (M : ℝ)]
      exact iConvexComb_mono fun a _ => (abs_le.1 (hM _ _)).2
  obtain ⟨S, hS₀, hS⟩ := exists_forall_hasDerivWithinAt_Ici hlip hbound 0
  refine ⟨fun t => z (S t), fun t ht i c => ?_, funext fun i => ?_⟩
  · have h := hasDerivWithinAt_tilt (x i) (S := fun t c => S t ⟨i, c⟩)
      (fun c => hasDerivWithinAt_pi.mp (hS t ht) ⟨i, c⟩) c
    refine h.congr_deriv ?_
    have h₁ := G.expectedPayoff_update (z (S t)) i (z (S t) i)
    rw [deviate, Function.update_eq_self] at h₁
    rw [replicator, h₁]
  · change tilt (x i) (fun c => S 0 ⟨i, c⟩) = x i
    rw [hS₀]
    exact tilt_zero _

end

end GameTheoryLib.StrategicGame
