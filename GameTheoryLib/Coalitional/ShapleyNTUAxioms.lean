module

public import GameTheoryLib.Coalitional.ShapleyNTU
public import Mathlib.Analysis.Convex.Basic

import GameTheoryLib.Coalitional.Bargaining.Proportional
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The theorem of Aumann about the Shapley value without transferable utility

Shapley payoffs compare the payoffs of different players, and this needs a justification. Aumann
(1985) describes them with axioms. They join the axioms of Shapley for games with transferable
utility and the axioms of Nash for bargaining problems.

We look at *standard* games: the set that all players can reach together has no flat pieces parallel
to an axis and no corners, and it is large enough compared with the other coalitions. A *solution*
assigns a set of payoffs to each standard game that has a Shapley payoff.

* A solution with the first five axioms only contains Shapley payoffs
  (`SatisfiesBasicAxioms.isShapleyPayoff`).
* The Shapley payoffs are the only solution that is also independent of irrelevant alternatives
  (`SatisfiesAumannAxioms.mem_iff`).
-/

namespace GameTheoryLib

open Finset
open scoped Pointwise

namespace NTUGame

@[expose] public section

variable {N : Type*} [Fintype N]

/-- A **standard** game without transferable utility.

Reference: McLean, *Values of Non-Transferable Utility Games*, in: Handbook of Game Theory 3 (2002),
§1.3, conditions (1) to (3). -/
structure IsStandard [DecidableEq N] (V : NTUGame N) : Prop where
  nonempty : ∀ S : Finset N, S.Nonempty → (V.feasible S).Nonempty
  convex : ∀ S : Finset N, S.Nonempty → Convex ℝ (V.feasible S)
  /-- If the other players get nothing, then everything that a coalition can reach is possible for
  all players, after one change of the origin. -/
  exists_sub_mem : ∀ S : Finset N, S.Nonempty → ∃ a : N → ℝ, ∀ x ∈ V.feasible S,
    (fun i => if i ∈ S then x i else 0) - a ∈ V.feasible univ
  /-- Two different efficient payoffs cannot be compared. -/
  eq_of_le : ∀ x y, V.IsBoundaryPayoff univ x → V.IsBoundaryPayoff univ y → y ≤ x → x = y
  /-- There is only one normal direction at each efficient payoff. -/
  smooth : ∀ x, V.IsBoundaryPayoff univ x → ∀ p q : N → ℝ, p ≠ 0 → q ≠ 0 →
    (∀ y ∈ V.feasible univ, ∑ i, p i * y i ≤ ∑ i, p i * x i) →
      (∀ y ∈ V.feasible univ, ∑ i, q i * y i ≤ ∑ i, q i * x i) →
        ∃ c : ℝ, 0 < c ∧ q = c • p

/-- A standard game that has a Shapley payoff. -/
def IsAdmissible [DecidableEq N] (V : NTUGame N) : Prop :=
  V.IsStandard ∧ ∃ x, V.IsShapleyPayoff x

/-- In the game `U`, each coalition can add what it can reach in `V` and in `W`. We take the
closure, because a sum of closed sets does not have to be closed. -/
def IsSum (U V W : NTUGame N) : Prop :=
  ∀ S : Finset N, S.Nonempty → U.feasible S = closure (V.feasible S + W.feasible S)

/-- The first five axioms of Aumann for a solution `ψ`, which assigns a set of payoffs to each game.

Reference: McLean, *Values of Non-Transferable Utility Games*, in: Handbook of Game Theory 3 (2002),
§3.2, axioms A0 to A4, after Aumann (1985). -/
structure SatisfiesBasicAxioms [DecidableEq N] (ψ : NTUGame N → Set (N → ℝ)) : Prop where
  nonempty : ∀ V, V.IsAdmissible → (ψ V).Nonempty
  efficient : ∀ V, V.IsAdmissible → ∀ x ∈ ψ V, V.IsBoundaryPayoff univ x
  /-- If the sum of two solutions is efficient in the sum of the games, then it is a solution. -/
  additive : ∀ U V W, U.IsAdmissible → V.IsAdmissible → W.IsAdmissible → IsSum U V W →
    ∀ x ∈ ψ V, ∀ y ∈ ψ W, U.IsBoundaryPayoff univ (x + y) → x + y ∈ ψ U
  /-- If only the players in `T` are needed for one unit, then they share it equally. -/
  unanimity : ∀ T : Finset N, T.Nonempty →
    ψ (CoalitionalGame.unanimityGame T : CoalitionalGame N ℝ).toNTUGame =
      {fun i => if i ∈ T then 1 / (T.card : ℝ) else 0}
  covariant : ∀ V, V.IsAdmissible → ∀ c hc x, x ∈ ψ (V.scale c hc) ↔ (fun i => x i / c i) ∈ ψ V

/-- The axioms of Aumann. The last one is the independence of irrelevant alternatives: the
solution stays if all players together lose other possibilities, and nothing else changes.

Reference: McLean, *Values of Non-Transferable Utility Games*, in: Handbook of Game Theory 3 (2002),
§3.2, axioms A0 to A5, after Aumann (1985). -/
structure SatisfiesAumannAxioms [DecidableEq N] (ψ : NTUGame N → Set (N → ℝ)) : Prop
    extends SatisfiesBasicAxioms ψ where
  independent : ∀ V W, V.IsAdmissible → W.IsAdmissible → V.feasible univ ⊆ W.feasible univ →
    (∀ S : Finset N, S.Nonempty → S ≠ univ → V.feasible S = W.feasible S) →
      ∀ x ∈ ψ W, x ∈ V.feasible univ → x ∈ ψ V

end

variable {N : Type*} [Fintype N] [DecidableEq N] {U V W : NTUGame N} {w x : N → ℝ}

/-! ### Normal directions -/

private theorem IsStandard.isBoundedFor (h : V.IsStandard)
    (hx : ∀ y ∈ V.feasible univ, ∑ i, w i * y i ≤ ∑ i, w i * x i) : V.IsBoundedFor w := by
  intro S hS
  obtain ⟨a, ha⟩ := h.exists_sub_mem S hS
  refine ⟨∑ i, w i * x i + ∑ i, w i * a i, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  have := hx _ (ha y hy)
  simp only [Pi.sub_apply, mul_sub, sum_sub_distrib, mul_ite, mul_zero, sum_ite_mem,
    univ_inter] at this
  simp only
  linarith

private theorem IsStandard.exists_normal [Nonempty N] (h : V.IsStandard)
    (hx : V.IsBoundaryPayoff univ x) :
    ∃ w : N → ℝ, (∀ i, 0 < w i) ∧ ∀ y ∈ V.feasible univ, ∑ i, w i * y i ≤ ∑ i, w i * x i := by
  obtain ⟨w, hw, hw₀, hmax⟩ := BargainingGame.exists_weights_of_convex
    (h.convex univ univ_nonempty) hx.1 fun y hy hlt => by
      obtain ⟨i, -, hi⟩ := hx.2 y hy
      exact (hlt i).not_ge hi
  refine ⟨w, fun i => lt_of_le_of_ne (hw i) fun hi => ?_, hmax⟩
  -- Otherwise, player `i` could give up something, and the payoffs are still efficient.
  let y : N → ℝ := x - Pi.single i 1
  have hyx : y ≤ x := sub_le_self _ (Pi.single_nonneg.2 zero_le_one)
  have hsum : ∑ j, w j * y j = ∑ j, w j * x j := by
    simp only [y, Pi.sub_apply, mul_sub, sum_sub_distrib, Pi.single_apply, mul_ite, mul_one,
      mul_zero, sum_ite_eq', mem_univ, ite_true, ← hi, sub_zero]
  obtain ⟨k, hk⟩ := Function.ne_iff.1 hw₀
  have hy : V.IsBoundaryPayoff univ y := by
    refine ⟨V.mem_of_le _ x hx.1 y fun j _ => hyx j, fun z hz => ?_⟩
    by_contra! hlt
    have : ∑ j, w j * y j < ∑ j, w j * z j :=
      sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left (hlt j (mem_univ j)).le (hw j))
        ⟨k, mem_univ k, mul_lt_mul_of_pos_left (hlt k (mem_univ k))
          (lt_of_le_of_ne (hw k) (Ne.symm hk))⟩
    linarith [hmax z hz]
  have := congrFun (h.eq_of_le x y hx hy hyx) i
  simp only [y, Pi.sub_apply, Pi.single_eq_same] at this
  linarith

/-- In a standard game, the weights are determined by the normal direction. -/
private theorem IsStandard.isShapleyPayoffFor [Nonempty N] (h : V.IsStandard)
    (hx : V.IsShapleyPayoff x) (hw : ∀ i, 0 < w i)
    (hmax : ∀ y ∈ V.feasible univ, ∑ i, w i * y i ≤ ∑ i, w i * x i) :
    V.IsShapleyPayoffFor w x := by
  have hb := hx.isBoundaryPayoff
  obtain ⟨p, hp⟩ := hx
  have i : N := Classical.arbitrary N
  have hne {q : N → ℝ} (hq : ∀ i, 0 < q i) : q ≠ 0 := fun h => (hq i).ne' (congrFun h i)
  obtain ⟨c, hc, rfl⟩ := h.smooth x hb p w (hne hp.pos) (hne hw) (fun y hy => hp.sum_le hy) hmax
  exact hp.smul hc

/-! ### Games in which all players together can transfer utility -/

omit [Fintype N] [DecidableEq N] in
private theorem sum_const_div (S : Finset N) (hS : S.Nonempty) (a : ℝ) :
    ∑ _ ∈ S, a / (S.card : ℝ) = a := by
  rw [sum_const, nsmul_eq_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hS.card_ne_zero)]

private theorem isStandard_of_halfSpace [Nonempty N] {a : ℝ}
    (hV : V.feasible univ = {x | ∑ i, x i ≤ a})
    (hne : ∀ S : Finset N, S.Nonempty → (V.feasible S).Nonempty)
    (hconv : ∀ S : Finset N, S.Nonempty → Convex ℝ (V.feasible S))
    (hb : ∀ S : Finset N, S.Nonempty → ∃ b, ∀ x ∈ V.feasible S, ∑ i ∈ S, x i ≤ b) :
    V.IsStandard where
  nonempty := hne
  convex := hconv
  exists_sub_mem S hS := by
    obtain ⟨b, hb⟩ := hb S hS
    refine ⟨fun _ => (b - a) / (univ : Finset N).card, fun x hx => ?_⟩
    rw [hV]
    simp only [Set.mem_ofPred_eq, Pi.sub_apply, sum_sub_distrib, sum_const_div _ univ_nonempty,
      sum_ite_mem, univ_inter]
    linarith [hb x hx]
  eq_of_le x y hx hy hle := by
    have h := (sum_eq_sum_iff_of_le fun i _ => hle i).1 ((hy.sum_eq hV).trans (hx.sum_eq hV).symm)
    exact funext fun i => (h i (mem_univ i)).symm
  smooth x hx p q hp₀ hq₀ hp hq := by
    have i : N := Classical.arbitrary N
    have hsum := hx.sum_eq hV
    rw [hV] at hp hq
    have key {p : N → ℝ} (hp₀ : p ≠ 0)
        (hp : ∀ y : N → ℝ, ∑ i, y i ≤ a → ∑ i, p i * y i ≤ ∑ i, p i * x i) :
        0 < p i ∧ ∀ j, p j = p i := by
      have he := eq_of_forall_sum_le hsum hp
      refine ⟨lt_of_le_of_ne ?_ fun h => hp₀ (funext fun j => (he j i).trans h.symm),
        fun j => he j i⟩
      have := hp (x - Pi.single i 1) (by simp [sum_sub_distrib, hsum])
      simpa [mul_sub, sum_sub_distrib, Pi.single_apply] using this
    obtain ⟨hp₁, hp₂⟩ := key hp₀ hp
    obtain ⟨hq₁, hq₂⟩ := key hq₀ hq
    refine ⟨q i / p i, div_pos hq₁ hp₁, funext fun j => ?_⟩
    rw [Pi.smul_apply, smul_eq_mul, hp₂ j, hq₂ j, div_mul_cancel₀ _ hp₁.ne']

private theorem isAdmissible_toNTUGame [Nonempty N] (G : CoalitionalGame N ℝ) :
    G.toNTUGame.IsAdmissible := by
  refine ⟨isStandard_of_halfSpace (a := G.worth univ) rfl (fun S hS => ?_) (fun S _ => ?_)
    fun S _ => ⟨G.worth S, fun x hx => hx⟩, _, isShapleyPayoff_toNTUGame_iff.2 rfl⟩
  · exact ⟨fun _ => G.worth S / S.card, (sum_const_div S hS _).le⟩
  · intro x hx y hy s t hs ht hst
    change ∑ i ∈ S, (s * x i + t * y i) ≤ G.worth S
    rw [sum_add_distrib, ← mul_sum, ← mul_sum]
    calc _ ≤ s * G.worth S + t * G.worth S :=
          add_le_add (mul_le_mul_of_nonneg_left hx hs) (mul_le_mul_of_nonneg_left hy ht)
      _ = G.worth S := by rw [← add_mul, hst, one_mul]

/-- The worths of `G` are the largest sums of payoffs in `V`. -/
private def HasSums (V : NTUGame N) (G : CoalitionalGame N ℝ) : Prop :=
  ∀ S : Finset N, S.Nonempty → (V.feasible S).Nonempty ∧
    IsLUB ((fun x => ∑ i ∈ S, x i) '' V.feasible S) (G.worth S)

private theorem HasSums.isShapleyPayoffFor {G : CoalitionalGame N ℝ} (h : HasSums V G)
    (hx : G.shapleyValue ∈ V.feasible univ) : V.IsShapleyPayoffFor (fun _ => 1) G.shapleyValue := by
  have e (S : Finset N) : (fun x : N → ℝ => ∑ i ∈ S, 1 * x i) '' V.feasible S =
      (fun x => ∑ i ∈ S, x i) '' V.feasible S := by simp only [one_mul]
  have hG : V.weightedGame (fun _ => 1) = G := by
    refine CoalitionalGame.ext fun S => ?_
    rcases S.eq_empty_or_nonempty with rfl | hS
    · rw [CoalitionalGame.worth_empty, CoalitionalGame.worth_empty]
    change sSup _ = _
    rw [e]
    exact (h S hS).2.csSup_eq ((h S hS).1.image _)
  exact ⟨fun _ => one_pos, hx, fun S hS => by rw [e]; exact ⟨_, (h S hS).2.1⟩, fun i => by
    rw [hG, one_mul]⟩

omit [Fintype N] [DecidableEq N] in
private theorem HasSums.isSum [Finite N] {G : CoalitionalGame N ℝ} (h : HasSums V G) :
    IsSum G.toNTUGame V (0 : CoalitionalGame N ℝ).toNTUGame := by
  have := Fintype.ofFinite N
  intro S hS
  refine Set.Subset.antisymm (fun x hx => ?_) ?_
  · change ∑ i ∈ S, x i ≤ G.worth S at hx
    refine Metric.mem_closure_iff.2 fun ε hε => ?_
    have hc : (0 : ℝ) < S.card := Nat.cast_pos.2 hS.card_pos
    have hlt : ∑ i ∈ S, (x i - ε / 2) < G.worth S := by
      rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
      have := mul_pos hc (half_pos hε)
      linarith
    obtain ⟨_, ⟨z, hz, rfl⟩, hz'⟩ := (lt_isLUB_iff (h S hS).2).1 hlt
    refine ⟨fun i => x i - ε / 2, ⟨z, hz, (fun i => x i - ε / 2) - z, ?_, by simp⟩, ?_⟩
    · change ∑ i ∈ S, ((fun i => x i - ε / 2) - z) i ≤ 0
      simp only [Pi.sub_apply, sum_sub_distrib] at hz' ⊢
      linarith
    · refine ((dist_pi_le_iff (half_pos hε).le).2 fun i => ?_).trans_lt (half_lt_self hε)
      rw [Real.dist_eq, sub_sub_cancel, abs_of_pos (half_pos hε)]
  · refine closure_minimal ?_ (G.toNTUGame.isClosed_feasible S)
    rintro _ ⟨y, hy, z, hz, rfl⟩
    change ∑ i ∈ S, (y i + z i) ≤ G.worth S
    change ∑ i ∈ S, z i ≤ 0 at hz
    rw [sum_add_distrib]
    linarith [(h S hS).2.1 ⟨y, hy, rfl⟩]

/-! ### Change of the units -/

omit [Fintype N] [DecidableEq N] in
private theorem convex_scale {c : N → ℝ} {hc : ∀ i, 0 < c i} {S : Finset N}
    (h : Convex ℝ (V.feasible S)) : Convex ℝ ((V.scale c hc).feasible S) := by
  intro x hx y hy s t hs ht hst
  have := h hx hy hs ht hst
  change (fun i => (s * x i + t * y i) / c i) ∈ V.feasible S
  convert this using 2 with i
  change _ = s * (x i / c i) + t * (y i / c i)
  ring

omit [Fintype N] [DecidableEq N] in
private theorem nonempty_scale {c : N → ℝ} {hc : ∀ i, 0 < c i} {S : Finset N}
    (h : (V.feasible S).Nonempty) : ((V.scale c hc).feasible S).Nonempty := by
  obtain ⟨x, hx⟩ := h
  refine ⟨fun i => x i * c i, ?_⟩
  change (fun i => x i * c i / c i) ∈ V.feasible S
  simpa only [mul_div_cancel_right₀ _ (hc _).ne'] using hx

private theorem IsAdmissible.scale (h : V.IsAdmissible) {c : N → ℝ} (hc : ∀ i, 0 < c i) :
    (V.scale c hc).IsAdmissible := by
  obtain ⟨h, x, hx⟩ := h
  refine ⟨⟨fun S hS => nonempty_scale (h.nonempty S hS), fun S hS => convex_scale (h.convex S hS),
    fun S hS => ?_, fun x y hx hy hle => ?_, fun x hx p q hp₀ hq₀ hp hq => ?_⟩,
      fun i => x i * c i, isShapleyPayoff_scale.2 ?_⟩
  · obtain ⟨a, ha⟩ := h.exists_sub_mem S hS
    refine ⟨fun i => a i * c i, fun x hx => ?_⟩
    have := ha _ hx
    change (fun i => ((if i ∈ S then x i else 0) - a i * c i) / c i) ∈ V.feasible univ
    convert this using 2 with i
    have := (hc i).ne'
    rw [Pi.sub_apply, sub_div, mul_div_cancel_right₀ _ this, ite_div, zero_div]
  · have := h.eq_of_le _ _ (isBoundaryPayoff_scale.1 hx) (isBoundaryPayoff_scale.1 hy)
      fun i => div_le_div_of_nonneg_right (hle i) (hc i).le
    exact funext fun i => (div_left_inj₀ (hc i).ne').1 (congrFun this i)
  · have hne {p : N → ℝ} (hp : p ≠ 0) : (fun i => p i * c i) ≠ 0 := fun h₀ => hp (funext fun i =>
      (mul_eq_zero.1 (congrFun h₀ i)).resolve_right (hc i).ne')
    have hmax {p : N → ℝ}
        (hp : ∀ y ∈ (V.scale c hc).feasible univ, ∑ i, p i * y i ≤ ∑ i, p i * x i) :
        ∀ y ∈ V.feasible univ, ∑ i, p i * c i * y i ≤ ∑ i, p i * c i * (x i / c i) := by
      intro y hy
      have := hp (fun i => y i * c i) (by
        change (fun i => y i * c i / c i) ∈ V.feasible univ
        simpa only [mul_div_cancel_right₀ _ (hc _).ne'] using hy)
      rw [← sum_scale_eq hc]
      refine le_trans (le_of_eq (sum_congr rfl fun i _ => ?_)) this
      ring
    obtain ⟨t, ht, he⟩ := h.smooth _ (isBoundaryPayoff_scale.1 hx) _ _ (hne hp₀) (hne hq₀)
      (hmax hp) (hmax hq)
    refine ⟨t, ht, funext fun i => mul_right_cancel₀ (hc i).ne' ?_⟩
    have := congrFun he i
    simp only [Pi.smul_apply, smul_eq_mul] at this ⊢
    rw [this, mul_assoc]
  · simpa only [mul_div_cancel_right₀ _ (hc _).ne'] using hx

/-- With the units of the weights, the largest sums are the worths of the weighted game. -/
private theorem hasSums_scale (h : V.IsStandard) (hw : ∀ i, 0 < w i) (hb : V.IsBoundedFor w) :
    HasSums (V.scale w hw) (V.weightedGame w) := by
  intro S hS
  refine ⟨nonempty_scale (h.nonempty S hS), ?_⟩
  have e := image_scale (V := V) (w := fun _ => 1) (hc := hw) S
  simp only [one_mul] at e
  rw [e]
  exact isLUB_csSup ((h.nonempty S hS).image _) (hb S hS)

/-! ### Games with transferable utility -/

omit [Fintype N] [DecidableEq N] in
private theorem isSum_add (G H : CoalitionalGame N ℝ) :
    IsSum (G + H).toNTUGame G.toNTUGame H.toNTUGame := by
  intro S hS
  refine Set.Subset.antisymm (fun x hx => subset_closure ?_)
    (closure_minimal ?_ ((G + H).toNTUGame.isClosed_feasible S))
  · change ∑ i ∈ S, x i ≤ G.worth S + H.worth S at hx
    refine ⟨x - fun _ => H.worth S / S.card, ?_, fun _ => H.worth S / S.card,
      (sum_const_div S hS _).le, sub_add_cancel _ _⟩
    change ∑ i ∈ S, (x i - H.worth S / S.card) ≤ G.worth S
    rw [sum_sub_distrib, sum_const_div S hS]
    linarith
  · rintro _ ⟨y, hy, z, hz, rfl⟩
    change ∑ i ∈ S, (y i + z i) ≤ G.worth S + H.worth S
    rw [sum_add_distrib]
    exact add_le_add hy hz

section Transferable

variable {ψ : NTUGame N → Set (N → ℝ)} [Nonempty N]

private theorem SatisfiesBasicAxioms.sum_eq (h : SatisfiesBasicAxioms ψ) {G : CoalitionalGame N ℝ}
    (hx : x ∈ ψ G.toNTUGame) : ∑ i, x i = G.worth univ :=
  (h.efficient _ (isAdmissible_toNTUGame G) x hx).sum_eq rfl

private theorem SatisfiesBasicAxioms.add_mem (h : SatisfiesBasicAxioms ψ)
    {G H : CoalitionalGame N ℝ} {y : N → ℝ} (hx : x ∈ ψ G.toNTUGame) (hy : y ∈ ψ H.toNTUGame) :
    x + y ∈ ψ (G + H).toNTUGame := by
  have hsum : ∑ i, (x + y) i = (G + H).worth univ := by
    simp only [Pi.add_apply, sum_add_distrib, h.sum_eq hx, h.sum_eq hy, CoalitionalGame.worth_add]
  refine h.additive _ _ _ (isAdmissible_toNTUGame _) (isAdmissible_toNTUGame _)
    (isAdmissible_toNTUGame _) (isSum_add G H) x hx y hy ⟨hsum.le, fun z hz => ?_⟩
  by_contra! hlt
  exact (sum_lt_sum_of_nonempty univ_nonempty hlt).not_ge (hsum ▸ hz)

private theorem SatisfiesBasicAxioms.eq_zero (h : SatisfiesBasicAxioms ψ)
    (hx : x ∈ ψ (0 : CoalitionalGame N ℝ).toNTUGame) : x = 0 := by
  have hu := h.unanimity univ univ_nonempty
  have h₁ := h.add_mem hx (hu ▸ Set.mem_singleton _)
  rw [zero_add, hu] at h₁
  exact add_eq_right.1 h₁

private theorem SatisfiesBasicAxioms.unique (h : SatisfiesBasicAxioms ψ) {G : CoalitionalGame N ℝ}
    {y : N → ℝ} (hx : x ∈ ψ G.toNTUGame) (hy : y ∈ ψ G.toNTUGame) : x = y := by
  obtain ⟨z, hz⟩ := h.nonempty _ (isAdmissible_toNTUGame (-G))
  have h₁ := h.add_mem hx hz
  have h₂ := h.add_mem hy hz
  rw [add_neg_cancel] at h₁ h₂
  exact add_right_cancel ((h.eq_zero h₁).trans (h.eq_zero h₂).symm)

omit [Fintype N] [DecidableEq N] [Nonempty N] in
private theorem scale_toNTUGame (G : CoalitionalGame N ℝ) {c : ℝ} (hc : 0 < c) :
    G.toNTUGame.scale (fun _ => c) (fun _ => hc) = (c • G).toNTUGame := by
  have : (G.toNTUGame.scale (fun _ => c) fun _ => hc).feasible = (c • G).toNTUGame.feasible := by
    funext S
    ext x
    change ∑ i ∈ S, x i / c ≤ G.worth S ↔ ∑ i ∈ S, x i ≤ c * G.worth S
    rw [← sum_div, div_le_iff₀' hc]
  cases h₁ : G.toNTUGame.scale (fun _ => c) fun _ => hc
  cases h₂ : (c • G).toNTUGame
  rw [h₁, h₂] at this
  cases this
  rfl

private theorem SatisfiesBasicAxioms.smul_mem (h : SatisfiesBasicAxioms ψ)
    {G : CoalitionalGame N ℝ} (hx : x ∈ ψ G.toNTUGame) (c : ℝ) :
    c • x ∈ ψ (c • G).toNTUGame := by
  have hpos {c : ℝ} (hc : 0 < c) : c • x ∈ ψ (c • G).toNTUGame := by
    rw [← scale_toNTUGame G hc, h.covariant _ (isAdmissible_toNTUGame G)]
    simpa only [Pi.smul_apply, smul_eq_mul, mul_div_cancel_left₀ _ hc.ne'] using hx
  obtain ⟨z, hz⟩ := h.nonempty _ (isAdmissible_toNTUGame (c • G))
  rcases lt_trichotomy c 0 with hc | rfl | hc
  · have h₁ := h.add_mem hz (hpos (neg_pos.2 hc))
    rw [neg_smul, add_neg_cancel, neg_smul] at h₁
    rwa [← add_neg_eq_zero.1 (h.eq_zero h₁)]
  · rw [zero_smul] at hz ⊢
    rw [zero_smul]
    rwa [← h.eq_zero hz]
  · exact hpos hc

/-- With transferable utility, only the Shapley value satisfies the axioms. -/
private theorem SatisfiesBasicAxioms.toNTUGame_eq (h : SatisfiesBasicAxioms ψ)
    (G : CoalitionalGame N ℝ) : ψ G.toNTUGame = {G.shapleyValue} := by
  let u (T : Finset N) : N → ℝ := fun i => if i ∈ T then 1 / (T.card : ℝ) else 0
  have hmem (T : Finset N) : G.dividend T • u T ∈
      ψ (G.dividend T • (CoalitionalGame.unanimityGame T : CoalitionalGame N ℝ)).toNTUGame := by
    rcases T.eq_empty_or_nonempty with rfl | hT
    · obtain ⟨z, hz⟩ := h.nonempty _ (isAdmissible_toNTUGame (0 : CoalitionalGame N ℝ))
      rw [CoalitionalGame.dividend_empty, zero_smul, zero_smul]
      rwa [h.eq_zero hz] at hz
    · exact h.smul_mem (by rw [h.unanimity T hT]; rfl) _
  have hsum (s : Finset (Finset N)) : ∑ T ∈ s, G.dividend T • u T ∈
      ψ (∑ T ∈ s, G.dividend T •
        (CoalitionalGame.unanimityGame T : CoalitionalGame N ℝ)).toNTUGame := by
    induction s using Finset.induction_on with
    | empty =>
      obtain ⟨z, hz⟩ := h.nonempty _ (isAdmissible_toNTUGame (0 : CoalitionalGame N ℝ))
      rw [sum_empty, sum_empty]
      rwa [h.eq_zero hz] at hz
    | insert T s hT ih =>
      rw [sum_insert hT, sum_insert hT]
      exact h.add_mem (hmem T) ih
  have h₁ := hsum univ
  rw [CoalitionalGame.sum_dividend_smul_unanimityGame] at h₁
  have h₂ : ∑ T, G.dividend T • u T = G.shapleyValue := by
    funext i
    rw [CoalitionalGame.shapleyValue, CoalitionalGame.shapleyValueOn_eq_sum_dividend,
      powerset_univ, Finset.sum_apply, sum_filter]
    refine sum_congr rfl fun T _ => ?_
    simp only [u, Pi.smul_apply, smul_eq_mul, mul_ite, mul_zero, mul_one_div]
  rw [h₂] at h₁
  exact Set.eq_singleton_iff_unique_mem.2 ⟨h₁, fun y hy => h.unique hy h₁⟩

/-! ### The theorem -/

/-- **A solution with the first five axioms only contains Shapley payoffs.**

Reference: McLean, *Values of Non-Transferable Utility Games*, in: Handbook of Game Theory 3 (2002),
Lemma 3.2.2 and Theorem 3.2.5, after Aumann (1985). -/
public theorem SatisfiesBasicAxioms.isShapleyPayoff (h : SatisfiesBasicAxioms ψ)
    (hV : V.IsAdmissible) (hx : x ∈ ψ V) : V.IsShapleyPayoff x := by
  have hb := h.efficient V hV x hx
  obtain ⟨w, hw, hmax⟩ := hV.1.exists_normal hb
  have hbdd := hV.1.isBoundedFor hmax
  have hs := hasSums_scale hV.1 hw hbdd
  have h₁ : (fun i => w i * x i) ∈ ψ (V.scale w hw) := by
    rw [h.covariant V hV]
    simpa only [mul_div_cancel_left₀ _ (hw _).ne'] using hx
  obtain ⟨z, hz⟩ := h.nonempty _ (isAdmissible_toNTUGame (0 : CoalitionalGame N ℝ))
  rw [h.eq_zero hz] at hz
  have hworth : (V.weightedGame w).worth univ = ∑ i, w i * x i := worth_weightedGame_eq hb.1 hmax
  have h₂ := h.additive _ _ _ (isAdmissible_toNTUGame (V.weightedGame w)) (hV.scale hw)
    (isAdmissible_toNTUGame 0) hs.isSum _ h₁ _ hz (by
      rw [add_zero]
      refine ⟨hworth.ge, fun y hy => ?_⟩
      by_contra! hlt
      exact (sum_lt_sum_of_nonempty univ_nonempty hlt).not_ge (hworth ▸ hy))
  rw [add_zero, h.toNTUGame_eq] at h₂
  exact ⟨w, hw, hb.1, hbdd, congrFun h₂⟩

/-- The Shapley payoffs satisfy the axioms. -/
public theorem satisfiesAumannAxioms_isShapleyPayoff :
    SatisfiesAumannAxioms fun V : NTUGame N => {x | V.IsShapleyPayoff x} where
  nonempty _ hV := hV.2
  efficient _ _ _ hx := hx.isBoundaryPayoff
  additive U V W hU hV hW hsum x hx y hy hb := by
    obtain ⟨w, hw, hmax⟩ := hU.1.exists_normal hb
    have hsub {p q : N → ℝ} (hp : p ∈ V.feasible univ) (hq : q ∈ W.feasible univ) :
        ∑ i, w i * p i + ∑ i, w i * q i ≤ ∑ i, w i * x i + ∑ i, w i * y i := by
      have := hmax (p + q) (by
        rw [hsum univ univ_nonempty]
        exact subset_closure ⟨p, hp, q, hq, rfl⟩)
      simpa only [Pi.add_apply, mul_add, sum_add_distrib] using this
    have hxV := hx.isBoundaryPayoff.1
    have hyW := hy.isBoundaryPayoff.1
    have h₁ := hV.1.isShapleyPayoffFor hx hw fun p hp => by linarith [hsub hp hyW]
    have h₂ := hW.1.isShapleyPayoffFor hy hw fun q hq => by linarith [hsub hxV hq]
    have hbdd := hU.1.isBoundedFor hmax
    have hG : U.weightedGame w = V.weightedGame w + W.weightedGame w := by
      refine CoalitionalGame.ext fun S => ?_
      rcases S.eq_empty_or_nonempty with rfl | hS
      · rw [CoalitionalGame.worth_empty, CoalitionalGame.worth_empty]
      rw [CoalitionalGame.worth_add]
      refine IsLUB.csSup_eq ⟨?_, fun b hb => ?_⟩ ((hU.1.nonempty S hS).image _)
      · rintro _ ⟨z, hz, rfl⟩
        rw [hsum S hS] at hz
        refine closure_minimal (t := {z | ∑ i ∈ S, w i * z i ≤
          (V.weightedGame w).worth S + (W.weightedGame w).worth S}) ?_
          (isClosed_le (by fun_prop) continuous_const) hz
        rintro _ ⟨p, hp, q, hq, rfl⟩
        simp only [Set.mem_ofPred_eq, Pi.add_apply, mul_add, sum_add_distrib]
        exact add_le_add (h₁.bounded.le_worth hS hp) (h₂.bounded.le_worth hS hq)
      · rw [← le_sub_iff_add_le]
        refine csSup_le ((hV.1.nonempty S hS).image _) ?_
        rintro _ ⟨p, hp, rfl⟩
        rw [le_sub_comm]
        refine csSup_le ((hW.1.nonempty S hS).image _) ?_
        rintro _ ⟨q, hq, rfl⟩
        have := hb ⟨p + q, by rw [hsum S hS]; exact subset_closure ⟨p, hp, q, hq, rfl⟩, rfl⟩
        simp only [Pi.add_apply, mul_add, sum_add_distrib] at this ⊢
        linarith
    refine ⟨w, hw, hb.1, hbdd, fun i => ?_⟩
    rw [hG, CoalitionalGame.shapleyValue, CoalitionalGame.shapleyValueOn_add, Pi.add_apply, mul_add,
      h₁.eq i, h₂.eq i]
    rfl
  unanimity T hT := by
    ext x
    rw [Set.mem_ofPred_eq, isShapleyPayoff_toNTUGame_iff, Set.mem_singleton_iff]
    rw [CoalitionalGame.shapleyValue_unanimityGame hT]
  covariant _ _ _ _ _ := isShapleyPayoff_scale
  independent V W hV hW hsub heq x hx hxV := by
    obtain ⟨w, h⟩ := hx
    have hG : V.weightedGame w = W.weightedGame w := by
      refine CoalitionalGame.ext fun S => ?_
      rcases S.eq_empty_or_nonempty with rfl | hS
      · rw [CoalitionalGame.worth_empty, CoalitionalGame.worth_empty]
      by_cases hS' : S = univ
      · subst hS'
        rw [worth_weightedGame_eq hxV fun y hy => h.sum_le (hsub hy),
          worth_weightedGame_eq h.mem fun y hy => h.sum_le hy]
      · change sSup _ = sSup _
        rw [heq S hS hS']
    refine ⟨w, h.pos, hxV, hV.1.isBoundedFor fun y hy => h.sum_le (hsub hy), fun i => ?_⟩
    rw [hG, h.eq i]

/-- In the game `V`, let all players together transfer utility up to the sum `a`. -/
private def enlarge (V : NTUGame N) (a : ℝ) : NTUGame N where
  feasible S := if S = univ then {x | ∑ i, x i ≤ a} else V.feasible S
  isClosed_feasible S := by
    split_ifs
    · exact isClosed_le (by fun_prop) continuous_const
    · exact V.isClosed_feasible S
  mem_of_le S x hx y h := by
    split_ifs at hx ⊢ with hS
    · subst hS
      exact (sum_le_sum h).trans hx
    · exact V.mem_of_le S x hx y h

/-- **The theorem of Aumann.** On the standard games that have a Shapley payoff, the set of all
Shapley payoffs is the only solution that satisfies the axioms.

Reference: McLean, *Values of Non-Transferable Utility Games*, in: Handbook of Game Theory 3 (2002),
Theorem 3.2.4, after Aumann (1985). -/
public theorem SatisfiesAumannAxioms.mem_iff (h : SatisfiesAumannAxioms ψ) (hV : V.IsAdmissible) :
    x ∈ ψ V ↔ V.IsShapleyPayoff x := by
  refine ⟨fun hx => h.isShapleyPayoff hV hx, fun hx => ?_⟩
  obtain ⟨w, hx⟩ := hx
  have hw := hx.pos
  have hs := hasSums_scale hV.1 hw hx.bounded
  set G := V.weightedGame w
  have hGx : G.shapleyValue = fun i => w i * x i := funext fun i => (hx.eq i).symm
  let W := (V.scale w hw).enlarge (G.worth univ)
  have hWN : W.feasible univ = {x | ∑ i, x i ≤ G.worth univ} := ite_eq_left rfl
  have hWS {S : Finset N} (hS : S ≠ univ) : W.feasible S = (V.scale w hw).feasible S :=
    ite_eq_right hS
  have hsW : HasSums W G := by
    intro S hS
    by_cases hS' : S = univ
    · subst hS'
      have hmem : (fun _ => G.worth univ / (univ : Finset N).card) ∈ W.feasible univ := by
        rw [hWN]
        exact (sum_const_div univ univ_nonempty _).le
      refine ⟨⟨_, hmem⟩, IsGreatest.isLUB ⟨⟨_, hmem, sum_const_div univ univ_nonempty _⟩, ?_⟩⟩
      rintro _ ⟨y, hy, rfl⟩
      rw [hWN] at hy
      exact hy
    · rw [hWS hS']
      exact hs S hS
  have hW : W.IsAdmissible := by
    refine ⟨isStandard_of_halfSpace hWN (fun S hS => (hsW S hS).1) (fun S hS => ?_)
      fun S hS => ⟨G.worth S, fun y hy => (hsW S hS).2.1 ⟨y, hy, rfl⟩⟩, G.shapleyValue, _,
        hsW.isShapleyPayoffFor ?_⟩
    · by_cases hS' : S = univ
      · subst hS'
        rw [hWN]
        exact (isAdmissible_toNTUGame G).1.convex univ univ_nonempty
      · rw [hWS hS']
        exact convex_scale (hV.1.convex S hS)
    · rw [hWN]
      exact G.sum_shapleyValue.le
  -- The solution of the larger game is the Shapley value.
  have hmem : (fun i => w i * x i) ∈ ψ W := by
    obtain ⟨q, hq⟩ := h.nonempty W hW
    obtain ⟨z, hz⟩ := h.nonempty _ (isAdmissible_toNTUGame (0 : CoalitionalGame N ℝ))
    rw [h.eq_zero hz] at hz
    have hqs := (h.efficient W hW q hq).sum_eq hWN
    have h₁ := h.additive _ _ _ (isAdmissible_toNTUGame G) hW (isAdmissible_toNTUGame 0)
      hsW.isSum q hq 0 hz (by
        rw [add_zero]
        refine ⟨hqs.le, fun y hy => ?_⟩
        by_contra! hlt
        exact (sum_lt_sum_of_nonempty univ_nonempty hlt).not_ge (hqs ▸ hy))
    rw [add_zero, h.toNTUGame_eq, Set.mem_singleton_iff, hGx] at h₁
    rwa [← h₁]
  have hmem' : (fun i => w i * x i) ∈ (V.scale w hw).feasible univ := by
    change (fun i => w i * x i / w i) ∈ V.feasible univ
    simpa only [mul_div_cancel_left₀ _ (hw _).ne'] using hx.mem
  have h₂ := h.independent (V.scale w hw) W (hV.scale hw) hW (fun y hy => by
    rw [hWN]
    exact (hs univ univ_nonempty).2.1 ⟨y, hy, rfl⟩) (fun S _ hS => (hWS hS).symm) _ hmem hmem'
  rw [h.covariant V hV] at h₂
  simpa only [mul_div_cancel_left₀ _ (hw _).ne'] using h₂

end Transferable

end NTUGame

end GameTheoryLib
