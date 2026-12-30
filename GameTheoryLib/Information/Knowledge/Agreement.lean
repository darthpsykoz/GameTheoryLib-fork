module

public import GameTheoryLib.Information.Knowledge.CommonKnowledge
public import GameTheoryLib.MathlibExtras.StdSimplex
public import Mathlib.Basic.Real.Basic

import Mathlib.Basic.Finite.Prod
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Order.OrderIsoNat
import Mathlib.Tactic.Linarith

/-!
# Agreeing to disagree

The players have the same prior on the states of the world but different information. If their
conditional expectations of a quantity are common knowledge, these expectations are equal. So the
players cannot agree to disagree. For the same reason, it cannot be common knowledge that both sides
of a bet expect to win.

If the expectations are not common knowledge, the players can announce them. Everybody learns from
the announcements of the others, and the new expectations are announced again. For finitely many
states this ends in agreement.
-/

namespace GameTheoryLib

public section

open Convexity MathlibExtras

variable {N Ω : Type*} (p : StdSimplex ℝ Ω) {r : Setoid Ω} {f : Ω → ℝ} {q : ℝ} {ω : Ω}

/-- The conditional expectation of `f` for a player with the information `r` in the state `ω`. For
the indicator function of an event, this is the conditional probability. If the cell of `ω` has
probability zero, it is the expectation under the prior.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed., 2020), Section 9.2. -/
@[expose]
noncomputable def posteriorMean (r : Setoid Ω) (f : Ω → ℝ) (ω : Ω) : ℝ :=
  (condOn p {ω' | r ω ω'}).iConvexComb f

theorem posteriorMean_congr {ω' : Ω} (h : r ω ω') :
    posteriorMean p r f ω = posteriorMean p r f ω' := by
  have : {x | r ω x} = {x | r ω' x} := Set.ext fun x =>
    ⟨fun hx => r.trans (r.symm h) hx, fun hx => r.trans h hx⟩
  rw [posteriorMean, posteriorMean, this]

theorem posteriorMean_neg (r : Setoid Ω) (f : Ω → ℝ) (ω : Ω) :
    posteriorMean p r (fun ω => -f ω) ω = -posteriorMean p r f ω := by
  have h := iConvexComb_const_mul (condOn p {ω' | r ω ω'}) (-1) f
  rw [posteriorMean, posteriorMean]
  simpa only [neg_one_mul] using h

variable {p} in
/-- In a state of positive probability, the conditional expectation is a quotient of two sums. -/
theorem posteriorMean_eq_iff (hω : 0 < p.weights ω) : posteriorMean p r f ω = q ↔
    p.iConvexComb ({ω' | r ω ω'}.indicator f) = eventWeight p {ω' | r ω ω'} * q := by
  classical
  have h : 0 < eventWeight p {ω' | r ω ω'} := by
    rw [eventWeight, iConvexComb_indicator]
    refine Finset.sum_pos' (fun x _ => mul_nonneg (p.weights_nonneg x) zero_le_one) ⟨ω, ?_, ?_⟩
    · exact Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr hω.ne', r.refl ω⟩
    · rwa [mul_one]
  rw [← eventWeight_mul_iConvexComb_condOn, posteriorMean]
  exact (mul_right_inj' h.ne').symm

/-- The law of iterated expectations on an event `C` that the player can recognize. -/
theorem iConvexComb_indicator_posteriorMean (r : Setoid Ω) (f : Ω → ℝ) {C : Set Ω}
    (hC : ∀ ω ∈ C, ∀ ω', r ω ω' → ω' ∈ C) :
    p.iConvexComb (C.indicator (posteriorMean p r f)) = p.iConvexComb (C.indicator f) := by
  classical
  rw [iConvexComb_indicator, iConvexComb_indicator]
  set S := p.weights.support.filter (· ∈ C)
  -- Compare the two sums on each cell.
  rw [← Finset.sum_fiberwise_of_maps_to (g := Quotient.mk r) (t := S.image (Quotient.mk r))
      fun ω hω => Finset.mem_image_of_mem _ hω,
    ← Finset.sum_fiberwise_of_maps_to (s := S) (g := Quotient.mk r)
      (t := S.image (Quotient.mk r)) (f := fun ω => p.weights ω * f ω)
      fun ω hω => Finset.mem_image_of_mem _ hω]
  refine Finset.sum_congr rfl fun c hc => ?_
  obtain ⟨ω, hω, rfl⟩ := Finset.mem_image.mp hc
  have hcell : S.filter (fun x => Quotient.mk r x = Quotient.mk r ω) =
      p.weights.support.filter (· ∈ {ω' | r ω ω'}) := by
    ext x
    simp only [S, Finset.mem_filter, Set.mem_ofPred_eq, Quotient.eq]
    exact ⟨fun h => ⟨h.1.1, r.symm h.2⟩, fun h =>
      ⟨⟨h.1, hC ω (Finset.mem_filter.mp hω).2 x h.2⟩, r.symm h.2⟩⟩
  rw [hcell, ← iConvexComb_indicator p _ f, ← eventWeight_mul_iConvexComb_condOn p _ f, eventWeight,
    iConvexComb_indicator, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [mul_one, posteriorMean_congr p (r.symm (Finset.mem_filter.mp hx).2), posteriorMean]

variable {p} {F : N → Setoid Ω}

private theorem class_closed (F : N → Setoid Ω) (ω : Ω) (i : N) :
    ∀ x ∈ {ω' | (⨆ i, F i) ω ω'}, ∀ y, F i x y → y ∈ {ω' | (⨆ i, F i) ω ω'} :=
  fun _ hx _ hy => (⨆ i, F i).trans hx (le_iSup F i hy)

private theorem eventWeight_class_pos (F : N → Setoid Ω) (hω : 0 < p.weights ω) :
    0 < eventWeight p {ω' | (⨆ i, F i) ω ω'} := by
  classical
  rw [eventWeight, iConvexComb_indicator]
  refine Finset.sum_pos' (fun x _ => mul_nonneg (p.weights_nonneg x) zero_le_one) ⟨ω, ?_, ?_⟩
  · exact Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr hω.ne', (⨆ i, F i).refl ω⟩
  · rwa [mul_one]

/-- If the conditional expectation of a player is common knowledge, it is the mean of `f` on
everything that can be reached from the true state. -/
theorem iConvexComb_indicator_class_eq {i : N}
    (h : IsCommonKnowledge F {ω' | posteriorMean p (F i) f ω' = q} ω) :
    p.iConvexComb ({ω' | (⨆ i, F i) ω ω'}.indicator f) =
      eventWeight p {ω' | (⨆ i, F i) ω ω'} * q := by
  rw [← iConvexComb_indicator_posteriorMean p (F i) f (class_closed F ω i), mul_comm, eventWeight,
    ← iConvexComb_const_mul]
  congr 1
  ext x
  by_cases hx : x ∈ {ω' | (⨆ i, F i) ω ω'}
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, mul_one]
    exact isCommonKnowledge_iff.mp h x hx
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, mul_zero]

/-- **The agreement theorem.** If it is common knowledge which conditional expectations two players
have, then these are equal.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed., 2020), Theorem 9.32, for the probability
of an event. -/
theorem eq_of_isCommonKnowledge_posteriorMean {q' : ℝ} {i j : N} (hω : 0 < p.weights ω)
    (hi : IsCommonKnowledge F {ω' | posteriorMean p (F i) f ω' = q} ω)
    (hj : IsCommonKnowledge F {ω' | posteriorMean p (F j) f ω' = q'} ω) : q = q' :=
  mul_left_cancel₀ (eventWeight_class_pos F hω).ne'
    ((iConvexComb_indicator_class_eq hi).symm.trans (iConvexComb_indicator_class_eq hj))

/-- **No bets.** It cannot be common knowledge that one player expects to win a bet and that the
other player expects to win the opposite bet.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed., 2020), Section 9.2 and Exercise 9.29. -/
theorem not_isCommonKnowledge_bet {i j : N} (hω : 0 < p.weights ω) :
    ¬ IsCommonKnowledge F {ω' | 0 < posteriorMean p (F i) f ω' ∧
      0 < posteriorMean p (F j) (fun ω => -f ω) ω'} ω := by
  classical
  intro h
  have h₀ := isCommonKnowledge_iff.mp h
  have hpos {i : N} {f : Ω → ℝ} (h : ∀ x, (⨆ i, F i) ω x → 0 < posteriorMean p (F i) f x) :
      0 < p.iConvexComb ({ω' | (⨆ i, F i) ω ω'}.indicator f) := by
    rw [← iConvexComb_indicator_posteriorMean p (F i) f (class_closed F ω i), iConvexComb_indicator]
    refine Finset.sum_pos' (fun x hx => mul_nonneg (p.weights_nonneg x)
      (h x (Finset.mem_filter.mp hx).2).le) ⟨ω, ?_, mul_pos hω (h ω ((⨆ i, F i).refl ω))⟩
    exact Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr hω.ne', (⨆ i, F i).refl ω⟩
  have h₁ := hpos fun x hx => (h₀ x hx).1
  have h₂ := hpos fun x hx => (h₀ x hx).2
  have h₃ : {ω' | (⨆ i, F i) ω ω'}.indicator (fun ω => -f ω) =
      fun x => -1 * {ω' | (⨆ i, F i) ω ω'}.indicator f x := by
    ext x
    by_cases hx : x ∈ {ω' | (⨆ i, F i) ω ω'}
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, neg_one_mul]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, mul_zero]
  rw [h₃, iConvexComb_const_mul] at h₂
  linarith

section Announcements

variable (p) (f)

/-- All players announce their conditional expectations at the same time. Afterwards everybody can
distinguish the states with different announcements.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed., 2020), Section 9.2, where the players
take turns. -/
@[expose]
noncomputable def announce (F : N → Setoid Ω) (i : N) : Setoid Ω :=
  F i ⊓ ⨅ j, Setoid.ker (posteriorMean p (F j) f)

/-- After the announcements a player cannot distinguish two states iff they could not do so before
and nobody announces different numbers. -/
theorem announce_iff {i : N} {ω' : Ω} : announce p f F i ω ω' ↔
    F i ω ω' ∧ ∀ j, posteriorMean p (F j) f ω = posteriorMean p (F j) f ω' := by
  refine and_congr_right' ⟨fun h j => h _ ⟨j, rfl⟩, ?_⟩
  rintro h _ ⟨j, rfl⟩
  exact h j

/-- **Announcements end in agreement.** After finitely many rounds of announcements, all players
have the same conditional expectation in every state of positive probability.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed., 2020), Section 9.2 and Exercise 9.28. -/
theorem exists_forall_posteriorMean_eq [Finite N] [Finite Ω] (F : N → Setoid Ω) :
    ∃ T, ∀ t ≥ T, ∀ ω, 0 < p.weights ω → ∀ i j,
      posteriorMean p ((announce p f)^[t] F i) f ω =
        posteriorMean p ((announce p f)^[t] F j) f ω := by
  let G : ℕ → N → Setoid Ω := fun t => (announce p f)^[t] F
  have hstep (t : ℕ) : G (t + 1) = announce p f (G t) := Function.iterate_succ_apply' _ _ _
  have hanti : Antitone G := antitone_nat_of_succ_le fun t => by
    rw [hstep]
    exact fun i => inf_le_left
  have : Finite (Setoid Ω) := Finite.of_injective (fun r : Setoid Ω => (r : Ω → Ω → Prop))
    fun r s h => Setoid.ext fun a b => iff_of_eq (congrFun (congrFun h a) b)
  obtain ⟨T, hT⟩ := WellFoundedGT.monotone_chain_condition (α := (N → Setoid Ω)ᵒᵈ)
    ⟨G, fun _ _ h => hanti h⟩
  refine ⟨T, fun t ht ω hω i j => ?_⟩
  have hfix : announce p f (G t) = G t := by
    rw [← hstep]
    exact (hT (t + 1) (ht.trans t.le_succ)).symm.trans (hT t ht)
  -- Nobody learns from the last announcements, so they were common knowledge.
  have hck (k : N) : IsCommonKnowledge (G t)
      {ω' | posteriorMean p (G t k) f ω' = posteriorMean p (G t k) f ω} ω := by
    have hle : ⨆ i, G t i ≤ Setoid.ker (posteriorMean p (G t k) f) := iSup_le fun i => by
      rw [← hfix]
      refine inf_le_right.trans ((iInf_le _ k).trans_eq ?_)
      rw [hfix]
    exact isCommonKnowledge_iff.mpr fun ω' h => (hle h).symm
  exact eq_of_isCommonKnowledge_posteriorMean hω (hck i) (hck j)

end Announcements

end

end GameTheoryLib
