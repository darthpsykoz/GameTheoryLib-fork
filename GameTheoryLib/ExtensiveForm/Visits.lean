module

public import GameTheoryLib.ExtensiveForm.Behavioral
public import GameTheoryLib.ExtensiveForm.Subgame
public import Mathlib.Geometry.Convex.ConvexSpace.Topology
public import Mathlib.Topology.Algebra.Ring.Real

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Visits to information sets

The nodes of an information set are reached with different probabilities. This file sums a function
of the continuation over these nodes, weighted by the probabilities. If a player changes the
behavioral strategy, then the change of the payoff is a sum over the visited information sets of the
player, with one term for each deviation in a single move.

If the player has perfect recall, then all nodes of an information set are reached after the same
own moves. So a new strategy of the player multiplies all their probabilities by the same number.
-/

namespace GameTheoryLib

@[expose] public section

open Convexity MathlibExtras

universe u v w

variable {N : Type u}

namespace GameTree

variable {I : InformationSets.{u, v, w} N}

/-- The expected payoffs if the players use behavioral strategies.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed., 2020), §6.1. -/
noncomputable def behavioralPayoff (b : I.BehavioralProfile) : GameTree I → N → ℝ
  | .terminal u, i => u i
  | .chance (finite := _) p next, i => p.iConvexComb fun c => (next c).behavioralPayoff b i
  | .decision j k next, i => (b j k).iConvexComb fun a => (next a).behavioralPayoff b i

/-- The expected payoffs if the first decision follows `b'`, and all later ones follow `b`. -/
noncomputable def oneShotPayoff (b' b : I.BehavioralProfile) : GameTree I → N → ℝ
  | .decision j k next, i => (b' j k).iConvexComb fun a => (next a).behavioralPayoff b i
  | t, i => t.behavioralPayoff b i

/-- The sum of `F` over the nodes of the information set `h` of player `i`, weighted by the
probabilities with which play reaches them. Here `F` is a function of the tree that starts at the
node. -/
noncomputable def visitSum (b : I.BehavioralProfile) (i : N) (h : I.label i) (F : GameTree I → ℝ) :
    GameTree I → ℝ
  | .terminal _ => 0
  | .chance (finite := _) p next => p.iConvexComb fun c => (next c).visitSum b i h F
  | .decision j k next =>
      (open Classical in
        if (⟨j, k⟩ : Σ j, I.label j) = ⟨i, h⟩ then F (.decision j k next) else 0) +
      (b j k).iConvexComb fun a => (next a).visitSum b i h F

/-- Every branch of a chance move has a positive probability. -/
def HasFullChance : GameTree I → Prop
  | .terminal _ => True
  | .chance (finite := _) p next => ∀ c, 0 < p.weights c ∧ (next c).HasFullChance
  | .decision _ _ next => ∀ a, (next a).HasFullChance

variable {b b' : I.BehavioralProfile} {i : N} {h : I.label i} {F F' : GameTree I → ℝ}

/-- The recursion agrees with the average over the terminal histories. -/
theorem behavioralPayoff_eq (b : I.BehavioralProfile) (t : GameTree I) (i : N) :
    t.behavioralPayoff b i = (t.behavioralOutcome b).iConvexComb fun z => t.payoff z i := by
  induction t with
  | terminal u =>
    exact (Convexity.iConvexComb_single (R := ℝ) (PUnit.unit : PUnit.{w + 1})
      (fun _ => u i)).symm
  | chance p next ih =>
    rw [behavioralPayoff]
    simp_rw [ih]
    exact Convexity.iConvexComb_assoc'' p (fun j => (next j).behavioralOutcome b)
      (fun j z => (next j).payoff z i)
  | decision j h next ih =>
    rw [behavioralPayoff]
    simp_rw [ih]
    exact Convexity.iConvexComb_assoc'' (b j h) (fun a => (next a).behavioralOutcome b)
      (fun a z => (next a).payoff z i)

theorem oneShotPayoff_self (b : I.BehavioralProfile) (t : GameTree I) (i : N) :
    t.oneShotPayoff b b i = t.behavioralPayoff b i := by
  cases t <;> rfl

/-- Only the values of `F` at the nodes of the information set matter. -/
theorem visitSum_congr (hF : ∀ next, F (.decision i h next) = F' (.decision i h next))
    (t : GameTree I) : t.visitSum b i h F = t.visitSum b i h F' := by
  induction t with
  | terminal u => rfl
  | chance p next ih => simp only [visitSum, ih]
  | decision j k next ih =>
    simp only [visitSum, ih]
    split_ifs with hk
    · cases hk
      rw [hF]
    · rfl

theorem visitSum_nonneg (hF : ∀ t, 0 ≤ F t) (t : GameTree I) : 0 ≤ t.visitSum b i h F := by
  induction t with
  | terminal u => exact le_rfl
  | chance p next ih =>
    exact (iConvexComb_const p 0).symm.trans_le (iConvexComb_mono fun c _ => ih c)
  | decision j k next ih =>
    refine add_nonneg (by split_ifs; exacts [hF _, le_rfl]) ?_
    exact (iConvexComb_const (b j k) 0).symm.trans_le (iConvexComb_mono fun c _ => ih c)

theorem visitSum_const_mul (c : ℝ) (t : GameTree I) :
    t.visitSum b i h (fun r => c * F r) = c * t.visitSum b i h F := by
  induction t with
  | terminal u => exact (mul_zero c).symm
  | chance p next ih => simp only [visitSum, ih, iConvexComb_const_mul]
  | decision j k next ih =>
    simp only [visitSum, ih, iConvexComb_const_mul, mul_add, mul_ite, mul_zero]

theorem visitSum_sub (t : GameTree I) :
    t.visitSum b i h (fun r => F r - F' r) = t.visitSum b i h F - t.visitSum b i h F' := by
  induction t with
  | terminal u => exact (sub_zero 0).symm
  | chance p next ih => simp only [visitSum, ih, iConvexComb_sub]
  | decision j k next ih =>
    simp only [visitSum, ih, iConvexComb_sub]
    split_ifs <;> ring

/-- An information set that does not occur is not visited. -/
theorem visitSum_of_not_occurs {t : GameTree I} (ht : ¬ t.Occurs ⟨i, h⟩) :
    t.visitSum b i h F = 0 := by
  induction t with
  | terminal u => rfl
  | chance p next ih =>
    simp only [visitSum, fun c => ih c fun hc => ht ⟨c, hc⟩, iConvexComb_const]
  | decision j k next ih =>
    simp only [visitSum, fun c => ih c fun hc => ht (Or.inr ⟨c, hc⟩), iConvexComb_const, add_zero]
    exact ite_eq_right fun hk => ht (Or.inl hk.symm)

private theorem iConvexComb_pos {ι : Type*} (p : StdSimplex ℝ ι) {f : ι → ℝ} (hf : ∀ i, 0 ≤ f i)
    {i : ι} (hp : 0 < p.weights i) (hi : 0 < f i) : 0 < p.iConvexComb f := by
  classical
  refine (mul_pos hp hi).trans_le ((iConvexComb_ite p i (f i)).symm.trans_le ?_)
  refine iConvexComb_mono fun j _ => ?_
  split_ifs with hj
  · rw [hj]
  · exact hf j

/-- If all actions and all branches of chance moves have positive probabilities, then every
information set is reached with a positive probability. -/
theorem visitSum_one_pos (hb : ∀ i h a, 0 < (b i h).weights a) {t : GameTree I}
    (ht : t.HasFullChance) (hocc : t.Occurs ⟨i, h⟩) : 0 < t.visitSum b i h fun _ => 1 := by
  have hnonneg (t : GameTree I) : 0 ≤ t.visitSum b i h fun _ => 1 :=
    visitSum_nonneg (fun _ => zero_le_one) t
  induction t with
  | terminal u => exact hocc.elim
  | chance p next ih =>
    obtain ⟨c, hc⟩ := hocc
    exact iConvexComb_pos p (fun c => hnonneg _) (ht c).1 (ih c (ht c).2 hc)
  | decision j k next ih =>
    rw [visitSum]
    obtain hk | ⟨a, ha⟩ := hocc
    · rw [ite_eq_left hk.symm]
      refine add_pos_of_pos_of_nonneg one_pos ?_
      exact (iConvexComb_const (b j k) 0).symm.trans_le (iConvexComb_mono fun c _ => hnonneg _)
    · refine add_pos_of_nonneg_of_pos (by split_ifs <;> norm_num) ?_
      exact iConvexComb_pos _ (fun c => hnonneg _) (hb j k a) (ih a (ht a) ha)

variable [DecidableEq N]

/-- **The value of a deviation.** If player `i` changes the strategy, then the change of the payoff
is a sum over the visited nodes of the player. Each term compares the new action at this node with
the old one, if the player returns to the old strategy after this move. -/
theorem behavioralPayoff_update_sub [Fintype (I.label i)] (b : I.BehavioralProfile)
    (β : I.BehavioralStrategy i) (t : GameTree I) :
    t.behavioralPayoff (Function.update b i β) i - t.behavioralPayoff b i =
      ∑ g, t.visitSum (Function.update b i β) i g fun r =>
        r.oneShotPayoff (Function.update b i β) b i - r.behavioralPayoff b i := by
  classical
  induction t with
  | terminal u => simp [visitSum, behavioralPayoff]
  | chance p next ih =>
    simp only [visitSum, behavioralPayoff, ← iConvexComb_sub, ih, iConvexComb_finsetSum]
  | decision j k next ih =>
    simp only [visitSum, Finset.sum_add_distrib, ← iConvexComb_finsetSum, ← ih, iConvexComb_sub]
    have : ∑ g, (if (⟨j, k⟩ : Σ j, I.label j) = ⟨i, g⟩ then
        (decision j k next).oneShotPayoff (Function.update b i β) b i -
          (decision j k next).behavioralPayoff b i else 0) =
        (decision j k next).oneShotPayoff (Function.update b i β) b i -
          (decision j k next).behavioralPayoff b i := by
      by_cases hj : j = i
      · subst hj
        rw [Finset.sum_eq_single k]
        · exact ite_eq_left rfl
        · exact fun g _ hg => ite_eq_right fun h => hg (by cases h; rfl)
        · exact fun h => absurd (Finset.mem_univ k) h
      · rw [Finset.sum_eq_zero fun g _ => ite_eq_right fun h => hj (congrArg Sigma.fst h)]
        simp only [oneShotPayoff, behavioralPayoff, Function.update_of_ne hj, sub_self]
    rw [this]
    simp only [oneShotPayoff, behavioralPayoff]
    ring

/-- Without absent-mindedness, the way to an information set does not depend on what happens
there. -/
theorem visitSum_update_self [DecidableEq (I.label i)] {t : GameTree I}
    (ht : t.NoAbsentMindedness i) (b : I.BehavioralProfile) (p : MixedStrategy (I.action i h)) :
    t.visitSum (Function.update b i (Function.update (b i) h p)) i h F = t.visitSum b i h F := by
  induction t with
  | terminal u => rfl
  | chance p next ih => simp only [visitSum, fun c => ih c (ht c)]
  | decision j k next ih =>
    simp only [visitSum, fun a => ih a (ht a).2]
    congr 1
    by_cases hj : j = i
    · subst hj
      by_cases hk : k = h
      · subst hk
        simp only [fun a => visitSum_of_not_occurs (b := b) (F := F) ((ht a).1 rfl),
          iConvexComb_const]
      · rw [Function.update_self, Function.update_of_ne hk]
    · rw [Function.update_of_ne hj]

section Recall

/-- The probability that a behavioral strategy takes the recorded actions. -/
noncomputable def recordWeight (β : I.BehavioralStrategy i) (e : List (I.Move i)) : ℝ :=
  (e.map fun x => (β x.1).weights x.2).prod

omit [DecidableEq N] in
theorem recordWeight_append (β : I.BehavioralStrategy i) (e : List (I.Move i)) (x : I.Move i) :
    recordWeight β (e ++ [x]) = recordWeight β e * (β x.1).weights x.2 := by
  simp [recordWeight]

omit [DecidableEq N] in
private theorem recordWeight_pos {β : I.BehavioralStrategy i} (hβ : ∀ h a, 0 < (β h).weights a)
    (e : List (I.Move i)) : 0 < recordWeight β e :=
  match e with
  | [] => one_pos
  | x :: e => mul_pos (hβ x.1 x.2) (recordWeight_pos hβ e)

/-- If all nodes of the information set have the record `e'`, then another strategy of the player
changes all their probabilities by the same factor. -/
private theorem visitSum_update_aux (b : I.BehavioralProfile) (β : I.BehavioralStrategy i)
    {e' : List (I.Move i)} {t : GameTree I} {e : List (I.Move i)}
    (he : ∀ e₁, t.Experience i h e e₁ → e₁ = e') :
    recordWeight β e * t.visitSum (Function.update b i β) i h F * recordWeight (b i) e' =
      recordWeight (b i) e * t.visitSum b i h F * recordWeight β e' := by
  induction t generalizing e with
  | terminal u => simp [visitSum]
  | chance p next ih =>
    simp only [visitSum]
    rw [mul_right_comm, mul_right_comm _ _ (recordWeight β e'), ← iConvexComb_const_mul,
      ← iConvexComb_const_mul]
    congr 1
    funext c
    linear_combination ih c fun e₁ h₁ => he e₁ ⟨c, h₁⟩
  | decision j k next ih =>
    simp only [visitSum]
    have hroot (hk : (⟨j, k⟩ : Σ j, I.label j) = ⟨i, h⟩) : e = e' := he e (Or.inl ⟨hk, rfl⟩)
    have hnext : recordWeight β e * recordWeight (b i) e' *
        ((Function.update b i β j k).iConvexComb fun a =>
          (next a).visitSum (Function.update b i β) i h F) =
        recordWeight (b i) e * recordWeight β e' *
          (b j k).iConvexComb fun a => (next a).visitSum b i h F := by
      let := Fintype.ofFinite (I.action j k)
      rw [iConvexComb_eq_univ_sum, iConvexComb_eq_univ_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      have := ih a (e := I.record i k a e) fun e₁ h₁ => he e₁ (Or.inr ⟨a, h₁⟩)
      by_cases hj : j = i
      · subst hj
        rw [I.record_self, recordWeight_append, recordWeight_append] at this
        rw [Function.update_self]
        linear_combination this
      · rw [I.record_of_ne hj] at this
        rw [Function.update_of_ne hj]
        linear_combination (b j k).weights a * this
    split_ifs with hk
    · obtain rfl := hroot hk
      linear_combination hnext
    · linear_combination hnext

/-- A longer record at the start is kept at each node. -/
theorem Experience.of_append {t : GameTree I} {p e e' : List (I.Move i)}
    (he : t.Experience i h e e') : t.Experience i h (p ++ e) (p ++ e') := by
  induction t generalizing e with
  | terminal u => exact he
  | chance q next ih => exact he.imp fun c hc => ih c hc
  | decision j k next ih =>
    refine he.imp (fun h => ⟨h.1, congrArg _ h.2⟩) fun ⟨a, ha⟩ => ⟨a, ?_⟩
    have : I.record i k a (p ++ e) = p ++ I.record i k a e := by
      by_cases hj : j = i
      · subst hj
        simp
      · rw [I.record_of_ne hj, I.record_of_ne hj]
    rw [this]
    exact ih a ha

/-- The functions only have to agree at the nodes of the information set. -/
private theorem visitSum_congr_experience {t : GameTree I} {e : List (I.Move i)}
    (hF : ∀ r e', (∀ g e₁, r.Experience i g e' e₁ → t.Experience i g e e₁) →
      t.Experience i h e e' → F r = F' r) :
    t.visitSum b i h F = t.visitSum b i h F' := by
  induction t generalizing e with
  | terminal u => rfl
  | chance p next ih =>
    simp only [visitSum]
    congr 1
    exact funext fun c => ih c fun r e' hr he' =>
      hF r e' (fun g e₁ h₁ => ⟨c, hr g e₁ h₁⟩) ⟨c, he'⟩
  | decision j k next ih =>
    simp only [visitSum]
    congr 1
    · split_ifs with hk
      · exact hF _ e (fun _ _ h => h) (Or.inl ⟨hk, rfl⟩)
      · rfl
    · congr 1
      exact funext fun a => ih a (e := I.record i k a e) fun r e' hr he' =>
        hF r e' (fun g e₁ h₁ => Or.inr ⟨a, hr g e₁ h₁⟩) (Or.inr ⟨a, he'⟩)

/-- Summing over the visits to `h` counts each later visit to `g` once for each visit to `h` on the
way. This number is the same for all nodes of `g`. -/
private theorem visitSum_visitSum_aux [DecidableEq (I.label i)] {g : I.label i}
    {e' : List (I.Move i)} {t : GameTree I} {e : List (I.Move i)}
    (he : ∀ e₁, t.Experience i g e e₁ → e₁ = e') :
    t.visitSum b i h (visitSum b i g F) +
        (e.countP fun x => x.1 = h : ℝ) * t.visitSum b i g F =
      ((e'.countP fun x => x.1 = h : ℝ) + if g = h then 1 else 0) * t.visitSum b i g F := by
  induction t generalizing e with
  | terminal u => simp [visitSum]
  | chance p next ih =>
    simp only [visitSum]
    rw [← iConvexComb_const_mul, ← iConvexComb_const_mul, ← iConvexComb_add]
    congr 1
    exact funext fun c => ih c fun e₁ h₁ => he e₁ ⟨c, h₁⟩
  | decision j k next ih =>
    have hchild (a : I.action j k) := ih a (e := I.record i k a e) fun e₁ h₁ =>
      he e₁ (Or.inr ⟨a, h₁⟩)
    have hroot (hk : (⟨j, k⟩ : Σ j, I.label j) = ⟨i, g⟩) : e = e' := he e (Or.inl ⟨hk, rfl⟩)
    by_cases hj : j = i
    · subst hj
      have hcount (a : I.action j k) : ((I.record j k a e).countP fun x => x.1 = h : ℝ) =
          (e.countP fun x => x.1 = h : ℝ) + if k = h then 1 else 0 := by
        rw [I.record_self, List.countP_append]
        by_cases hk : k = h <;> simp [hk]
      simp only [hcount] at hchild
      have hsum := congrArg (b j k).iConvexComb (funext hchild)
      simp only [iConvexComb_add, iConvexComb_const_mul] at hsum
      rw [visitSum, visitSum]
      have hg : ((⟨j, k⟩ : Σ j, I.label j) = ⟨j, g⟩) ↔ k = g := by simp
      have hh : ((⟨j, k⟩ : Σ j, I.label j) = ⟨j, h⟩) ↔ k = h := by simp
      simp only [hg, hh] at hroot ⊢
      by_cases h1 : k = g
      · obtain rfl := hroot h1
        subst h1
        by_cases h2 : k = h
        · subst h2
          simp only [ite_true] at hsum ⊢
          linear_combination hsum
        · simp only [h2, ite_false] at hsum ⊢
          linear_combination hsum
      · by_cases h2 : k = h
        · subst h2
          simp only [h1, ite_true, ite_false] at hsum ⊢
          linear_combination hsum
        · simp only [h1, h2, ite_false] at hsum ⊢
          linear_combination hsum
    · simp only [I.record_of_ne hj] at hchild
      have hsum := congrArg (b j k).iConvexComb (funext hchild)
      simp only [iConvexComb_add, iConvexComb_const_mul] at hsum
      rw [visitSum, visitSum, ite_eq_right fun h => hj (congrArg Sigma.fst h),
        ite_eq_right fun h => hj (congrArg Sigma.fst h), zero_add, zero_add]
      exact hsum

/-- With perfect recall, a new strategy of the player changes the probabilities of all nodes of an
information set by the same factor. -/
theorem PerfectRecall.exists_visitSum_update {t : GameTree I} (ht : t.PerfectRecall i)
    (hb : ∀ h a, 0 < (b i h).weights a) (β : I.BehavioralStrategy i) (g : I.label i) :
    ∃ c, ∀ F, t.visitSum (Function.update b i β) i g F = c * t.visitSum b i g F := by
  by_cases hocc : t.Occurs ⟨i, g⟩
  · obtain ⟨e', he'⟩ := exists_experience_of_occurs hocc []
    refine ⟨recordWeight β e' / recordWeight (b i) e', fun F => ?_⟩
    have := visitSum_update_aux (F := F) b β fun e₁ h₁ => ht g e₁ e' h₁ he'
    simp only [recordWeight, List.map_nil, List.prod_nil, one_mul] at this
    rw [div_mul_eq_mul_div, eq_div_iff (recordWeight_pos hb e').ne']
    exact this.trans (mul_comm _ _)
  · exact ⟨0, fun F => by rw [visitSum_of_not_occurs hocc, zero_mul]⟩

/-- Let play start in the information set `h`, and let the player use a new strategy from there on.
With perfect recall, the probabilities of all nodes of a later information set are proportional to
the ones from before. -/
theorem PerfectRecall.exists_visitSum_visitSum_update {t : GameTree I} (ht : t.PerfectRecall i)
    (hb : ∀ h a, 0 < (b i h).weights a) (β : I.BehavioralStrategy i) (h g : I.label i) :
    ∃ c, ∀ F, t.visitSum b i h (visitSum (Function.update b i β) i g F) =
      c * t.visitSum b i g F := by
  classical
  by_cases hocc : t.Occurs ⟨i, g⟩
  swap
  · refine ⟨0, fun F => ?_⟩
    rw [zero_mul, visitSum_congr_experience (F' := fun _ => 0 * 1) (e := []) fun r e' hr _ => ?_,
      visitSum_const_mul, zero_mul]
    rw [zero_mul]
    refine visitSum_of_not_occurs fun hg => hocc ?_
    obtain ⟨e₁, h₁⟩ := exists_experience_of_occurs hg e'
    exact (hr g e₁ h₁).occurs
  obtain ⟨e', he'⟩ := exists_experience_of_occurs hocc []
  by_cases hocc' : t.Occurs ⟨i, h⟩
  swap
  · exact ⟨0, fun F => by rw [visitSum_of_not_occurs hocc', zero_mul]⟩
  obtain ⟨p, hp⟩ := exists_experience_of_occurs hocc' []
  let s := e'.drop p.length
  let n : ℝ := (e'.countP fun x => x.1 = h : ℝ) + if g = h then 1 else 0
  refine ⟨recordWeight β s / recordWeight (b i) s * n, fun F => ?_⟩
  have hcount := visitSum_visitSum_aux (b := b) (h := h) (F := F) (e := [])
    fun e₁ h₁ => ht g e₁ e' h₁ he'
  simp only [List.countP_nil, Nat.cast_zero, zero_mul, add_zero] at hcount
  rw [mul_assoc, ← hcount, ← visitSum_const_mul]
  refine visitSum_congr_experience (e := []) fun r e₀ hr he₀ => ?_
  obtain rfl := ht h e₀ p he₀ hp
  have := visitSum_update_aux (t := r) (F := F) (h := g) (e' := s) (e := []) b β fun e₁ h₁ => by
    have h₂ := hr g _ (by simpa using h₁.of_append (p := e₀))
    simp [s, ← ht g _ _ h₂ he']
  simp only [recordWeight, List.map_nil, List.prod_nil, one_mul] at this
  rw [div_mul_eq_mul_div, eq_div_iff (recordWeight_pos hb s).ne']
  exact this.trans (mul_comm _ _)

end Recall

end GameTree

end

end GameTheoryLib
