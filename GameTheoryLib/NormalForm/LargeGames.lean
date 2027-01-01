module

public import GameTheoryLib.MathlibExtras.EmpiricalLaw
public import GameTheoryLib.NormalForm.ApproximateNash

import GameTheoryLib.MathlibExtras.ShapleyFolkman
import GameTheoryLib.MathlibExtras.SimplexProduct
import GameTheoryLib.MathlibExtras.StdSimplex
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Convex.Combination
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Games with many players

The payoff of a player depends on the own action and on a *distribution*: each action of each player
belongs to one of finitely many classes, and only the share of the players in each class matters.
For example, all players have the same actions, and the payoffs depend on how many players use each
action. Different players may have different payoffs.

Such a game need not have a Nash equilibrium in pure actions. But if there are many players, then it
has a pure profile at which nobody can gain much. For `m` classes, `n` players, and payoffs that are
`L`-Lipschitz in the distribution, the error is at most `L (4 m + 2) / n`
(`exists_isApproxNashEquilibrium_of_lipschitz`). If the payoffs are only continuous, then there is
a pure profile that is good for all players whose payoffs are not too sensitive to the distribution
(`exists_forall_gain_le`, `exists_forall_card_exists_gain_le`).

For the proof, let every player answer a distribution `q` by a mixed action. By a fixed-point
theorem, there are best answers that give the distribution `q` again. Then `n q` is a point in the
convex hull of a sum of `n` sets, one for the pure best answers of each player. By the
Shapley–Folkman theorem, all but at most `m` players can use a pure best answer. Let the others use
a pure best answer as well. This changes the distribution by at most `2 m / n`.

Reference: Khan & Sun, *Non-Cooperative Games with Many Players*, in: *Handbook of Game Theory* 3
(2002), ch. 46, §3.1 for the model with a continuum of players, and Corollary 10 for finitely many
players. Corollary 10 is for a compact set of actions. It is not true as it is printed, see
`GameTheoryLib.Examples.NormalForm.SensitivePlayer`. Note 88 says that the Shapley–Folkman theorem
was used for a finite set of actions. The chapter does not show this proof, and the proof and the
constants here are our own.
-/

namespace GameTheoryLib

open Filter Finset MathlibExtras StrategicGame Convexity
open scoped Pointwise Topology

public section

variable {N Y : Type*} [Fintype N] [Nonempty N] {A : N → Type*}

/-- The game in which the payoff of a player depends on the own action and on the distribution of
the classes `f j a` of the actions of all players `j`, including this player. If all players have
the same set of actions and `f j a = a`, then this is the distribution of the actions.

Reference: Khan & Sun, *Non-Cooperative Games with Many Players*, in: *Handbook of Game Theory* 3
(2002), ch. 46, §3.1. -/
@[expose]
noncomputable def distributionGame (f : ∀ i, A i → Y) (u : ∀ i, A i → StdSimplex ℝ Y → ℝ) :
    StrategicGame N ℝ where
  strategy := A
  payoff σ i := u i (σ i) (empiricalLaw fun j => f j (σ j))

variable {f : ∀ i, A i → Y} {u : ∀ i, A i → StdSimplex ℝ Y → ℝ}

/-- The share of a class is the number of players in it, divided by the number of all players. -/
theorem weights_empiricalLaw [DecidableEq Y] (g : N → Y) (y : Y) :
    (empiricalLaw g).weights y = #{i | g i = y} / Fintype.card N := by
  have h := iConvexComb_empiricalLaw g fun b => (StdSimplex.single b : StdSimplex ℝ Y).weights y
  rw [← weights_iConvexComb_apply, StdSimplex.iConvexComb_single] at h
  rw [h]
  simp [Finsupp.single_apply, Finset.sum_boole]

variable [Fintype Y]

/-- If one player changes the class, then the distribution changes by at most `2 / n`. -/
theorem l1Dist_empiricalLaw_update_le [DecidableEq N] (g : N → Y) (i : N) (y : Y) :
    l1Dist (empiricalLaw (Function.update g i y)) (empiricalLaw g) ≤ 2 / Fintype.card N := by
  classical
  have hn : (0 : ℝ) < Fintype.card N := by exact_mod_cast Fintype.card_pos
  have hw (τ : N → Y) (b : Y) :
      (empiricalLaw τ).weights b = (∑ j, if τ j = b then (1 : ℝ) else 0) / Fintype.card N := by
    rw [weights_empiricalLaw, Finset.sum_boole]
  have hd (b : Y) : |(empiricalLaw (Function.update g i y)).weights b - (empiricalLaw g).weights b|
      ≤ ((if y = b then (1 : ℝ) else 0) + if g i = b then 1 else 0) / Fintype.card N := by
    rw [hw, hw, ← sub_div, abs_div, abs_of_pos hn, ← sum_sub_distrib,
      sum_eq_single i (fun j _ hj => by simp [hj]) (by simp), Function.update_self]
    gcongr
    split_ifs <;> norm_num
  refine (sum_le_sum fun b _ => hd b).trans_eq ?_
  rw [← sum_div, sum_add_distrib]
  norm_num

variable [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]

/-- **Almost a fixed point in pure actions.** Let the payoffs be continuous in the distribution.
Then there are a distribution `q` and a pure profile such that every player uses a best action
against `q`, and the distribution of the profile differs from `q` by at most `2 m / n`, for `m`
classes and `n` players. -/
theorem exists_forall_le_and_l1Dist_le (f : ∀ i, A i → Y) (hu : ∀ i a, Continuous (u i a)) :
    ∃ (σ : ∀ i, A i) (q : StdSimplex ℝ Y), (∀ i a, u i a q ≤ u i (σ i) q) ∧
      l1Dist (empiricalLaw fun i => f i (σ i)) q ≤ 2 * Fintype.card Y / Fintype.card N := by
  classical
  let (i : N) := Fintype.ofFinite (A i)
  have hn : (0 : ℝ) < Fintype.card N := by exact_mod_cast Fintype.card_pos
  let avg (x : ∀ i, StdSimplex ℝ (A i)) : StdSimplex ℝ Y :=
    (StdSimplex.barycenter (K := ℝ) (M := N)).iConvexComb fun i => (x i).map (f i)
  have havg (x : ∀ i, StdSimplex ℝ (A i)) (y : Y) :
      (avg x).weights y = (∑ i, ((x i).map (f i)).weights y) / Fintype.card N := by
    simp only [avg, weights_iConvexComb_apply, iConvexComb_eq_univ_sum,
      StdSimplex.weights_barycenter_apply, ← mul_sum, div_eq_inv_mul]
  have hcont : Continuous avg := by
    refine (StdSimplex.isEmbedding_toFun_comp_weights ℝ Y).continuous_iff.2
      (continuous_pi fun y => ?_)
    change Continuous fun x => (avg x).weights y
    simp only [havg]
    exact (continuous_finsetSum _ fun i _ => (StdSimplex.continuous_weights_apply ℝ y).comp
      ((StdSimplex.continuous_map ℝ (f i)).comp (continuous_apply i))).div_const _
  obtain ⟨x, hx⟩ := exists_forall_iConvexComb_le (F := fun x i a => u i a (avg x))
    fun i a => (hu i a).comp hcont
  let q := avg x
  have hsupp (i : N) := (iConvexComb_max_iff (x i) fun a => u i a q).1 (hx i)
  -- The classes of the pure best answers of a player, as unit vectors.
  let s (i : N) : Set (Y → ℝ) :=
    {v | ∃ a, (∀ b, u i b q ≤ u i a q) ∧ v = Pi.single (f i a) 1}
  have hmem (i : N) : (fun y => ((x i).map (f i)).weights y) ∈ convexHull ℝ (s i) := by
    have h : (fun y => ((x i).map (f i)).weights y) =
        ∑ a ∈ (x i).weights.support, (x i).weights a • (Pi.single (f i a) 1 : Y → ℝ) := by
      ext y
      simp [StdSimplex.map, Finsupp.mapDomain, Finsupp.sum, Finsupp.finsetSum_apply,
        Finset.sum_apply, Pi.single_apply, Finsupp.single_apply, eq_comm]
    rw [h]
    refine (convex_convexHull ℝ _).sum_mem (fun a _ => (x i).weights_nonneg a) ?_ fun a ha =>
      subset_convexHull ℝ _ ⟨a, hsupp i a ha, rfl⟩
    exact (x i).total
  obtain ⟨y, hy, hsum, hbad⟩ := exists_sum_eq_of_mem_convexHull_sum s
    (x := ∑ i, fun y => ((x i).map (f i)).weights y) (by
      rw [convexHull_sum]
      exact Set.finsetSum_mem_finsetSum _ _ _ fun i _ => hmem i)
  have hbest (i : N) : ∃ a, (∀ b, u i b q ≤ u i a q) ∧
      (y i ∈ s i → y i = Pi.single (f i a) 1) := by
    by_cases h : y i ∈ s i
    · obtain ⟨a, ha, hya⟩ := h
      exact ⟨a, ha, fun _ => hya⟩
    · obtain ⟨a, ha⟩ := Finite.exists_max fun a => u i a q
      exact ⟨a, ha, fun h' => absurd h' h⟩
  choose σ hσ hσy using hbest
  refine ⟨σ, q, hσ, ?_⟩
  have hunit (a : Y) : (∀ b, 0 ≤ (Pi.single a 1 : Y → ℝ) b) ∧
      ∑ b, (Pi.single a 1 : Y → ℝ) b = 1 :=
    ⟨fun b => by rw [Pi.single_apply]; split_ifs <;> norm_num, by simp [Pi.single_apply]⟩
  have hsimplex (i : N) : (∀ a, 0 ≤ y i a) ∧ ∑ a, y i a = 1 := by
    refine convexHull_min (t := {v : Y → ℝ | (∀ a, 0 ≤ v a) ∧ ∑ a, v a = 1}) ?_ ?_ (hy i)
    · rintro _ ⟨a, -, rfl⟩
      exact hunit (f i a)
    · intro v hv w hw c d hc hd hcd
      refine ⟨fun a => add_nonneg (mul_nonneg hc (hv.1 a)) (mul_nonneg hd (hw.1 a)), ?_⟩
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum, hv.2, hw.2]
      simpa using hcd
  have hdist (i : N) : ∑ a, |(Pi.single (f i (σ i)) 1 : Y → ℝ) a - y i a| ≤
      if y i ∈ s i then 0 else 2 := by
    split_ifs with h
    · rw [hσy i h]
      simp
    · have h₁ := hunit (f i (σ i))
      calc _ ≤ ∑ a, ((Pi.single (f i (σ i)) 1 : Y → ℝ) a + y i a) := sum_le_sum fun a _ =>
            (abs_sub _ _).trans_eq
              (by rw [abs_of_nonneg (h₁.1 a), abs_of_nonneg ((hsimplex i).1 a)])
        _ = 2 := by
          rw [sum_add_distrib, h₁.2, (hsimplex i).2]
          norm_num
  have hdiff (a : Y) : |(empiricalLaw fun i => f i (σ i)).weights a - q.weights a| ≤
      (∑ i, |(Pi.single (f i (σ i)) 1 : Y → ℝ) a - y i a|) / Fintype.card N := by
    have h₁ := congrFun hsum a
    simp only [Finset.sum_apply] at h₁
    have h₂ : (empiricalLaw fun i => f i (σ i)).weights a =
        (∑ i, (Pi.single (f i (σ i)) 1 : Y → ℝ) a) / Fintype.card N := by
      rw [weights_empiricalLaw, ← Finset.sum_boole]
      simp [Pi.single_apply, eq_comm]
    rw [h₂, havg, ← h₁, ← sub_div, abs_div, abs_of_pos hn, ← sum_sub_distrib]
    gcongr
    exact abs_sum_le_sum_abs _ _
  calc l1Dist (empiricalLaw fun i => f i (σ i)) q
      ≤ ∑ a, (∑ i, |(Pi.single (f i (σ i)) 1 : Y → ℝ) a - y i a|) / Fintype.card N :=
        sum_le_sum fun a _ => hdiff a
    _ = (∑ i, ∑ a, |(Pi.single (f i (σ i)) 1 : Y → ℝ) a - y i a|) / Fintype.card N := by
        rw [← sum_div, sum_comm]
    _ ≤ (∑ i, if y i ∈ s i then (0 : ℝ) else 2) / Fintype.card N := by
        gcongr with i
        exact hdist i
    _ = 2 * {i | y i ∉ s i}.ncard / Fintype.card N := by
        rw [Set.ncard_eq_toFinset_card', sum_ite, sum_const_zero, zero_add, sum_const, nsmul_eq_mul,
          mul_comm]
        congr 4
        ext i
        simp
    _ ≤ _ := by
        have h : ({i | y i ∉ s i}.ncard : ℝ) ≤ Fintype.card Y := by
          exact_mod_cast hbad.trans_eq (Module.finrank_fintype_fun_eq_card ℝ)
        gcongr

section Equilibria

variable [DecidableEq N]

omit [Fintype Y] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)] in
private theorem payoff_deviate (σ : ∀ i, A i) (i : N) (a : A i) :
    (distributionGame f u).payoff (Function.update σ i a) i =
      u i a (empiricalLaw (Function.update (fun j => f j (σ j)) i (f i a))) := by
  have h : (fun j => f j (Function.update σ i a j)) =
      Function.update (fun j => f j (σ j)) i (f i a) := by
    ext j
    exact Function.apply_update (fun j => f j) σ i a j
  change u i (Function.update σ i a i) (empiricalLaw fun j => f j (Function.update σ i a j)) = _
  rw [h, Function.update_self]

omit [∀ i, Finite (A i)] [∀ i, Nonempty (A i)] in
private theorem l1Dist_deviate_le {σ : ∀ i, A i} {q : StdSimplex ℝ Y}
    (hd : l1Dist (empiricalLaw fun i => f i (σ i)) q ≤ 2 * Fintype.card Y / Fintype.card N)
    (i : N) (a : A i) :
    l1Dist (empiricalLaw (Function.update (fun j => f j (σ j)) i (f i a))) q ≤
      (2 * Fintype.card Y + 2) / Fintype.card N := by
  rw [add_div, add_comm]
  refine le_trans ?_ (add_le_add (l1Dist_empiricalLaw_update_le (fun j => f j (σ j)) i (f i a)) hd)
  simp only [l1Dist, ← sum_add_distrib]
  exact sum_le_sum fun b _ => abs_sub_le _ _ _

/-- **Games with many players have almost-equilibria in pure actions.** Let `δ` be at least
`(2 m + 2) / n`, for `m` classes and `n` players. Then there is a pure profile that is good for each
player whose payoffs change by at most `ε` if the distribution changes by at most `δ`. Such a player
cannot gain more than `2 ε` by another action, no matter if the distribution stays the same or if
the move changes it.

Reference: Khan & Sun, *Non-Cooperative Games with Many Players*, in: *Handbook of Game Theory* 3
(2002), ch. 46, Corollary 10, with other assumptions. The proof and the constant are our own. -/
theorem exists_forall_gain_le (f : ∀ i, A i → Y) (hu : ∀ i a, Continuous (u i a)) {δ : ℝ}
    (hδ : (2 * Fintype.card Y + 2) / Fintype.card N ≤ δ) :
    ∃ σ : ∀ i, A i, ∀ (i : N) (ε : ℝ), (∀ a p q, l1Dist p q ≤ δ → |u i a p - u i a q| ≤ ε) →
      ∀ a, u i a (empiricalLaw fun j => f j (σ j)) ≤
          u i (σ i) (empiricalLaw fun j => f j (σ j)) + 2 * ε ∧
        (distributionGame f u).payoff (Function.update σ i a) i ≤
          (distributionGame f u).payoff σ i + 2 * ε := by
  obtain ⟨σ, q, hσ, hd⟩ := exists_forall_le_and_l1Dist_le f hu
  refine ⟨σ, fun i ε hε a => ?_⟩
  have hd' : l1Dist (empiricalLaw fun i => f i (σ i)) q ≤ δ :=
    hd.trans (le_trans (by gcongr; linarith) hδ)
  have h₁ := (abs_le.1 (hε (σ i) _ q hd')).1
  have h₂ := (abs_le.1 (hε a _ q hd')).2
  have h₃ := (abs_le.1 (hε a _ q ((l1Dist_deviate_le hd i a).trans hδ))).2
  have h₄ := hσ i a
  refine ⟨by linarith, ?_⟩
  rw [payoff_deviate]
  change _ ≤ u i (σ i) (empiricalLaw fun j => f j (σ j)) + _
  linarith

/-- **Large games with Lipschitz payoffs** have almost-equilibria in pure actions. For `m` classes
and `n` players, no player can gain more than `L (4 m + 2) / n`. -/
theorem exists_isApproxNashEquilibrium_of_lipschitz (f : ∀ i, A i → Y) {L : ℝ} (hL : 0 ≤ L)
    (hu : ∀ i a p q, |u i a p - u i a q| ≤ L * l1Dist p q) :
    ∃ σ, (distributionGame f u).IsApproxNashEquilibrium
      (L * (4 * Fintype.card Y + 2) / Fintype.card N) σ := by
  have hc (i : N) (a : A i) : Continuous (u i a) := by
    refine continuous_iff_continuousAt.mpr fun p => ?_
    have h : Continuous fun q : StdSimplex ℝ Y => L * l1Dist q p :=
      continuous_const.mul (continuous_l1Dist.comp (Continuous.prodMk_left p))
    refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg)
      (fun q => hu i a q p) ?_)
    simpa [l1Dist] using h.tendsto p
  obtain ⟨σ, q, hσ, hd⟩ := exists_forall_le_and_l1Dist_le f hc
  refine ⟨σ, fun i a => ?_⟩
  have h₁ := (abs_le.1 ((hu i (σ i) _ q).trans (mul_le_mul_of_nonneg_left hd hL))).1
  have h₂ := (abs_le.1 ((hu i a _ q).trans
    (mul_le_mul_of_nonneg_left (l1Dist_deviate_le hd i a) hL))).2
  have h₃ := hσ i a
  have h₄ : L * (4 * Fintype.card Y + 2) / Fintype.card N =
      L * ((2 * Fintype.card Y + 2) / Fintype.card N) +
        L * (2 * Fintype.card Y / Fintype.card N) := by ring
  refine (payoff_deviate σ i a).trans_le ?_
  change _ ≤ u i (σ i) (empiricalLaw fun j => f j (σ j)) + _
  linarith

end Equilibria

/-- Finitely many continuous payoff functions have a common modulus of continuity. -/
theorem exists_forall_abs_sub_le_of_finite {B : Type*} [Finite B]
    {V : Set (B → StdSimplex ℝ Y → ℝ)} (hV : V.Finite) (hc : ∀ v ∈ V, ∀ b, Continuous (v b))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ v ∈ V, ∀ b p q, l1Dist p q ≤ δ → |v b p - v b q| ≤ ε := by
  have := hV.to_subtype
  choose C hC₀ hC using fun k : V × B =>
    exists_abs_sub_le_add_mul_l1Dist (hc k.1 k.1.2 k.2) (half_pos hε)
  obtain ⟨M, hM⟩ := (Set.finite_range C).bddAbove
  have hM₀ : 0 < |M| + 1 := by positivity
  refine ⟨ε / 2 / (|M| + 1), by positivity, fun v hv b p q h => (hC (⟨v, hv⟩, b) p q).trans ?_⟩
  have h₁ : C (⟨v, hv⟩, b) ≤ |M| + 1 :=
    (hM ⟨_, rfl⟩).trans ((le_abs_self M).trans (lt_add_one _).le)
  have h₂ : C (⟨v, hv⟩, b) * l1Dist p q ≤ (|M| + 1) * (ε / 2 / (|M| + 1)) :=
    mul_le_mul h₁ h (l1Dist_nonneg p q) hM₀.le
  rw [mul_div_cancel₀ _ hM₀.ne'] at h₂
  linarith

/-- **Many players with similar payoffs.** All players have the same finite set of actions. Let `V`
be a set of payoff functions with a common modulus of continuity. For example, `V` is finite, see
`exists_forall_abs_sub_le_of_finite`, or compact. For every `ε > 0`, if there are enough players,
then there is a pure profile at which no player with a payoff function in `V` can gain more than
`ε`. The other players may have any continuous payoffs.

Reference: Khan & Sun, *Non-Cooperative Games with Many Players*, in: *Handbook of Game Theory* 3
(2002), ch. 46, Corollary 10, for a finite set of actions. The book claims this for all players. -/
theorem exists_forall_card_exists_gain_le {B : Type*} [Finite B] [Nonempty B]
    {V : Set (B → StdSimplex ℝ Y → ℝ)}
    (hV : ∀ ε > 0, ∃ δ > 0, ∀ v ∈ V, ∀ b p q, l1Dist p q ≤ δ → |v b p - v b q| ≤ ε)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ (N : Type*) [Fintype N] [Nonempty N] [DecidableEq N] (f : N → B → Y)
      (u : N → B → StdSimplex ℝ Y → ℝ), (∀ i b, Continuous (u i b)) → n₀ ≤ Fintype.card N →
        ∃ σ : N → B, ∀ i, u i ∈ V → ∀ b,
          u i b (empiricalLaw fun j => f j (σ j)) ≤
              u i (σ i) (empiricalLaw fun j => f j (σ j)) + ε ∧
            (distributionGame f u).payoff (Function.update σ i b) i ≤
              (distributionGame f u).payoff σ i + ε := by
  obtain ⟨δ, hδ, h⟩ := hV (ε / 2) (half_pos hε)
  obtain ⟨n₀, hn₀⟩ := exists_nat_ge ((2 * Fintype.card Y + 2) / δ)
  refine ⟨n₀, fun N _ _ _ f u hu hN => ?_⟩
  have hn : (0 : ℝ) < Fintype.card N := by exact_mod_cast Fintype.card_pos
  obtain ⟨σ, hσ⟩ := exists_forall_gain_le (A := fun _ => B) f hu (δ := δ) (by
    rw [div_le_iff₀ hn, ← div_le_iff₀' hδ]
    exact hn₀.trans (by exact_mod_cast hN))
  refine ⟨σ, fun i hi b => ?_⟩
  simpa only [mul_div_cancel₀ ε two_ne_zero] using hσ i (ε / 2) (h _ hi) b

end

end GameTheoryLib
