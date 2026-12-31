module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Bounds.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# An election with a baton

Some players want to elect one of them at random. The first player holds a baton. Each holder passes
the baton to a random player who did not have it before. The last holder is elected.

The members of a group `B` do not choose at random. They want that one of them is elected.

- `BatonGame.isGreatest_chance`: the largest probability for the group is the number `chance s t`.
  Here the first holder is not in the group, and `s` other players outside of the group and `t`
  members do not yet have the baton. The best plan is to pass the baton to a player outside of the
  group. The number is given by a recursion.
- `BatonGame.div_le_chance`: this is at least the share `t / (s + t)` of the group.
- `BatonGame.chance_le_log`: it is at most `e * t * log (s + 1) / (s + 1)`. So a group has almost no
  chance if it is much smaller than `s / log s`.

Reference: Linial, *Game-Theoretic Aspects of Computing*, in *Handbook of Game Theory* 2 (1994),
ch. 38, Example 4.6, pages 1382 and 1383. The source has the recursion and mentions a sharper bound
of Ajtai and Linial without a proof. The bound and the proofs here are our own.
-/

namespace GameTheoryLib.Coalitional.BatonGame

public section

open Finset

/-- The largest probability that a member of the group is elected. The holder of the baton is not in
the group. Without the baton until now are `s` players outside of the group and `t` members.

Reference: Linial, *Game-Theoretic Aspects of Computing* (1994), page 1383. -/
@[expose] noncomputable def chance : ℕ → ℕ → ℝ
  | 0, t => if t = 0 then 0 else 1
  | s + 1, t => ((s + 1) * chance s t + t * chance s (t - 1)) / (s + 1 + t)

/-! ### Bounds -/

/-- Without a member there is no chance. -/
@[simp] theorem chance_zero_right (s : ℕ) : chance s 0 = 0 := by
  induction s with
  | zero => simp [chance]
  | succ s ih => simp [chance, ih]

/-- The chance is a probability. -/
theorem chance_mem_Icc (s t : ℕ) : chance s t ∈ Set.Icc 0 1 := by
  induction s generalizing t with
  | zero => by_cases h : t = 0 <;> simp [chance, h]
  | succ s ih =>
    have h₁ := ih t
    have h₂ := ih (t - 1)
    have h₃ := h₁.1
    have h₄ := h₂.1
    refine ⟨by rw [chance]; positivity, ?_⟩
    rw [chance, div_le_one (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left h₁.2 (show (0 : ℝ) ≤ s + 1 by positivity),
      mul_le_mul_of_nonneg_left h₂.2 (Nat.cast_nonneg (α := ℝ) t)]

/-- A larger group has a larger chance. -/
theorem chance_mono (s : ℕ) : Monotone (chance s) := by
  refine monotone_nat_of_le_succ fun t => ?_
  induction s generalizing t with
  | zero => by_cases h : t = 0 <;> simp [chance, h]
  | succ s ih =>
    -- Both sides are averages. One is at most `chance s t`, and the other one is at least this.
    have h₁ : chance s (t - 1) ≤ chance s t := by
      cases t with
      | zero => exact le_rfl
      | succ t => exact ih t
    have h₂ : chance (s + 1) t ≤ chance s t := by
      rw [chance, div_le_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α := ℝ) t)]
    refine h₂.trans ?_
    rw [chance, le_div_iff₀ (by positivity), Nat.add_sub_cancel]
    nlinarith [mul_le_mul_of_nonneg_left (ih t) (show (0 : ℝ) ≤ s + 1 by positivity)]

/-- With one member, the chance is the share of this player. -/
theorem chance_one (s : ℕ) : chance s 1 = 1 / (s + 1) := by
  induction s with
  | zero => simp [chance]
  | succ s ih =>
    rw [chance, ih]
    simp only [Nat.sub_self, chance_zero_right]
    push_cast
    field_simp
    ring

/-- The chance is at least the share of the group. -/
theorem div_le_chance (s t : ℕ) : (t : ℝ) / (s + t) ≤ chance s t := by
  induction s generalizing t with
  | zero =>
    rcases eq_or_ne t 0 with rfl | h
    · simp
    · simp [chance, h]
  | succ s ih =>
    cases t with
    | zero => simp
    | succ t =>
      have h₁ := ih (t + 1)
      have h₂ := ih t
      rw [chance, Nat.add_sub_cancel]
      push_cast at h₁ ⊢
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      rcases (show 0 ≤ (s : ℝ) + t by positivity).eq_or_lt with h | h
      · have hs : (s : ℝ) = 0 := by
          linarith [Nat.cast_nonneg (α := ℝ) s, Nat.cast_nonneg (α := ℝ) t]
        have ht : (t : ℝ) = 0 := by linarith
        rw [hs, ht] at h₁ ⊢
        have := (chance_mem_Icc s t).1
        norm_num at h₁ ⊢
        linarith
      · have h₃ : (t : ℝ) / (s + (t + 1)) ≤ t / (s + t) := by
          gcongr
          linarith
        have h₄ : ((s : ℝ) + 1) * ((t + 1) / (s + (t + 1))) + (t + 1) * (t / (s + (t + 1))) =
            t + 1 := by
          field_simp
          ring
        nlinarith [mul_le_mul_of_nonneg_left h₁ (show (0 : ℝ) ≤ s + 1 by positivity),
          mul_le_mul_of_nonneg_left (h₃.trans h₂) (show (0 : ℝ) ≤ t + 1 by positivity)]

/-- **A small group has a small chance.** For each `ε` between `0` and `1`, the chance is at most
`t / (ε * (s + 1) ^ (1 - ε))`. -/
theorem chance_le_rpow {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) (s t : ℕ) :
    chance s t ≤ t / (ε * ((s : ℝ) + 1) ^ (1 - ε)) := by
  induction s generalizing t with
  | zero =>
    rcases eq_or_ne t 0 with rfl | h
    · simp
    · have h₁ : (1 : ℝ) ≤ t := by exact_mod_cast Nat.one_le_iff_ne_zero.2 h
      simp only [chance, h, ite_false, Nat.cast_zero, zero_add, Real.one_rpow, mul_one]
      rw [le_div_iff₀ hε]
      linarith
  | succ s ih =>
    rcases eq_or_ne t 0 with rfl | h
    · simp
    have ht : (1 : ℝ) ≤ t := by exact_mod_cast Nat.one_le_iff_ne_zero.2 h
    have hs : (0 : ℝ) < s + 1 := by positivity
    have hs₂ : (0 : ℝ) < s + 1 + 1 := by positivity
    have hA : 0 < ((s : ℝ) + 1) ^ (1 - ε) := Real.rpow_pos_of_pos hs _
    have hB : 0 < ((s : ℝ) + 1 + 1) ^ (1 - ε) := Real.rpow_pos_of_pos hs₂ _
    push_cast
    rcases le_or_gt 1 (t / (ε * ((s : ℝ) + 1 + 1) ^ (1 - ε))) with h₁ | h₁
    · exact (chance_mem_Icc _ _).2.trans h₁
    -- Otherwise the group is small.
    have hsmall : (1 - ε) * (t - 1) ≤ ε * (s + 1) := by
      rw [div_lt_one (by positivity)] at h₁
      have h₂ : ((s : ℝ) + 1 + 1) ^ (1 - ε) ≤ s + 1 + 1 := by
        conv_rhs => rw [← Real.rpow_one ((s : ℝ) + 1 + 1)]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      have h₃ := mul_le_mul_of_nonneg_left h₂ hε.le
      nlinarith
    have hbern : ((s : ℝ) + 1 + 1) ^ (1 - ε) ≤
        ((s : ℝ) + 1) ^ (1 - ε) * (1 + (1 - ε) / (s + 1)) := by
      have h₂ := _root_.rpow_one_add_le_one_add_mul_self (s := 1 / ((s : ℝ) + 1)) (p := 1 - ε)
        (by linarith [show 0 < 1 / ((s : ℝ) + 1) by positivity]) (by linarith) (by linarith)
      rw [show (s : ℝ) + 1 + 1 = (s + 1) * (1 + 1 / (s + 1)) by field_simp,
        Real.mul_rpow hs.le (by positivity)]
      refine mul_le_mul_of_nonneg_left (h₂.trans_eq ?_) hA.le
      ring
    have hstep : (s + t : ℝ) * ((s : ℝ) + 1 + 1) ^ (1 - ε) ≤
        (s + 1 + t) * ((s : ℝ) + 1) ^ (1 - ε) := by
      have h₂ : (s + t : ℝ) * (1 + (1 - ε) / (s + 1)) ≤ s + 1 + t := by
        rw [show (s + t : ℝ) * (1 + (1 - ε) / (s + 1)) =
          s + t + (s + t) * (1 - ε) / (s + 1) by ring]
        have : (s + t : ℝ) * (1 - ε) / (s + 1) ≤ 1 := by
          rw [div_le_one hs]
          nlinarith
        linarith
      calc (s + t : ℝ) * ((s : ℝ) + 1 + 1) ^ (1 - ε)
          ≤ (s + t) * (((s : ℝ) + 1) ^ (1 - ε) * (1 + (1 - ε) / (s + 1))) := by gcongr
        _ = ((s + t : ℝ) * (1 + (1 - ε) / (s + 1))) * ((s : ℝ) + 1) ^ (1 - ε) := by ring
        _ ≤ _ := by gcongr
    have h₁' := ih t
    have h₂' := ih (t - 1)
    rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.2 h), Nat.cast_one] at h₂'
    rw [chance, div_le_div_iff₀ (by positivity) (by positivity)]
    have h₃ : (s + 1) * chance s t + t * chance s (t - 1) ≤
        t * (s + t) / (ε * ((s : ℝ) + 1) ^ (1 - ε)) := by
      calc _ ≤ (s + 1 : ℝ) * (t / (ε * ((s : ℝ) + 1) ^ (1 - ε))) +
            t * ((t - 1) / (ε * ((s : ℝ) + 1) ^ (1 - ε))) := by gcongr
        _ = _ := by ring
    calc _ ≤ t * (s + t) / (ε * ((s : ℝ) + 1) ^ (1 - ε)) * (ε * ((s : ℝ) + 1 + 1) ^ (1 - ε)) := by
          gcongr
      _ = t * ((s + t) * ((s : ℝ) + 1 + 1) ^ (1 - ε)) / ((s : ℝ) + 1) ^ (1 - ε) := by
        field_simp
      _ ≤ t * ((s + 1 + t) * ((s : ℝ) + 1) ^ (1 - ε)) / ((s : ℝ) + 1) ^ (1 - ε) := by gcongr
      _ = _ := by
        field_simp

/-- **Groups much smaller than `s / log s` have almost no chance.** For `s ≥ 2`, the chance is at
most `e * t * log (s + 1) / (s + 1)`. -/
theorem chance_le_log {s : ℕ} (hs : 2 ≤ s) (t : ℕ) :
    chance s t ≤ Real.exp 1 * t * Real.log (s + 1) / (s + 1) := by
  have hs' : (0 : ℝ) < s + 1 := by positivity
  have hlog : 1 ≤ Real.log (s + 1) := by
    rw [Real.le_log_iff_exp_le hs']
    have : (2 : ℝ) ≤ s := by exact_mod_cast hs
    linarith [Real.exp_one_lt_three]
  refine (chance_le_rpow (ε := 1 / Real.log (s + 1)) (by positivity)
    (by rw [div_le_one (by positivity)]; exact hlog) s t).trans_eq ?_
  have h : ((s : ℝ) + 1) ^ (1 / Real.log (s + 1)) = Real.exp 1 := by
    rw [Real.rpow_def_of_pos hs', mul_one_div_cancel (by positivity)]
  rw [Real.rpow_sub hs', Real.rpow_one, h]
  field_simp

/-! ### The game -/

variable {N : Type*} [DecidableEq N]

/-- The probability that a member of `B` is elected if the group uses the plan `σ`. There are `n`
more steps. The list has the earlier holders, `h` has the baton, and `R` is the set of the players
who did not have it. The plan sees the list of all holders and the set `R`. If the plan names a
player who is not in `R`, then the group loses.

Reference: Linial, *Game-Theoretic Aspects of Computing* (1994), Example 4.6. -/
@[expose] noncomputable def play (B : Finset N) (σ : List N → Finset N → N) :
    ℕ → List N → N → Finset N → ℝ
  | 0, _, h, _ => if h ∈ B then 1 else 0
  | n + 1, l, h, R =>
    if h ∈ B then
      if σ (h :: l) R ∈ R then play B σ n (h :: l) (σ (h :: l) R) (R.erase (σ (h :: l) R)) else 0
    else (∑ j ∈ R, play B σ n (h :: l) j (R.erase j)) / #R

/-- The group passes the baton to players outside of the group as long as possible. -/
@[expose] def PassesOut (B : Finset N) (σ : List N → Finset N → N) : Prop :=
  ∀ l R, R.Nonempty → σ l R ∈ R ∧ ((R \ B).Nonempty → σ l R ∉ B)

/-- The value of a holder in the group. -/
private noncomputable def inside (s t : ℕ) : ℝ := if s = 0 then 1 else chance (s - 1) t

private theorem inside_mono (s : ℕ) : Monotone (inside s) := by
  intro t t' h
  unfold inside
  split_ifs
  · exact le_rfl
  · exact chance_mono _ h

private theorem card_erase_out {B R : Finset N} {j : N} (hj : j ∈ R) (hB : j ∉ B) :
    #(R.erase j \ B) = #(R \ B) - 1 ∧ #(R.erase j ∩ B) = #(R ∩ B) := by
  constructor
  · rw [erase_sdiff_comm, card_erase_of_mem (mem_sdiff.2 ⟨hj, hB⟩)]
  · rw [erase_inter, erase_eq_of_notMem fun h => hB (mem_inter.1 h).2]

private theorem card_erase_in {B R : Finset N} {j : N} (hj : j ∈ R) (hB : j ∈ B) :
    #(R.erase j \ B) = #(R \ B) ∧ #(R.erase j ∩ B) = #(R ∩ B) - 1 := by
  constructor
  · rw [erase_sdiff_comm, erase_eq_of_notMem fun h => (mem_sdiff.1 h).2 hB]
  · rw [erase_inter, card_erase_of_mem (mem_inter.2 ⟨hj, hB⟩)]

/-- The average over the next holders, after a holder outside of the group. -/
private theorem average (B R : Finset N) (hR : R.Nonempty) :
    (∑ j ∈ R, if j ∈ B then inside #(R.erase j \ B) #(R.erase j ∩ B)
      else chance #(R.erase j \ B) #(R.erase j ∩ B)) / #R = chance #(R \ B) #(R ∩ B) := by
  have hcard : (#R : ℝ) = #(R \ B) + #(R ∩ B) := by
    exact_mod_cast (card_sdiff_add_card_inter R B).symm
  have h₁ : ∑ j ∈ R ∩ B, (if j ∈ B then inside #(R.erase j \ B) #(R.erase j ∩ B)
      else chance #(R.erase j \ B) #(R.erase j ∩ B)) =
        #(R ∩ B) * inside #(R \ B) (#(R ∩ B) - 1) := by
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_congr rfl fun j hj => ?_
    have hj' := mem_inter.1 hj
    rw [ite_eq_left hj'.2, (card_erase_in hj'.1 hj'.2).1, (card_erase_in hj'.1 hj'.2).2]
  have h₂ : ∑ j ∈ R \ B, (if j ∈ B then inside #(R.erase j \ B) #(R.erase j ∩ B)
      else chance #(R.erase j \ B) #(R.erase j ∩ B)) =
        #(R \ B) * chance (#(R \ B) - 1) #(R ∩ B) := by
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_congr rfl fun j hj => ?_
    have hj' := mem_sdiff.1 hj
    rw [ite_eq_right hj'.2, (card_erase_out hj'.1 hj'.2).1, (card_erase_out hj'.1 hj'.2).2]
  have h₃ : R ∩ B ∪ R \ B = R := by
    ext j
    by_cases hj : j ∈ B <;> simp
  rw [← h₃, sum_union (disjoint_left.2 fun j h h' => (mem_sdiff.1 h').2 (mem_inter.1 h).2)]
  rw [h₃, h₁, h₂, hcard]
  have hpos : 0 < #R := hR.card_pos
  have hsum := card_sdiff_add_card_inter R B
  rcases hs : #(R \ B) with _ | s
  · have ht : #(R ∩ B) ≠ 0 := by omega
    have ht' : (#(R ∩ B) : ℝ) ≠ 0 := by exact_mod_cast ht
    simp [chance, inside, ht, ht']
  · rw [chance, inside, ite_eq_right (Nat.succ_ne_zero s), Nat.add_sub_cancel]
    push_cast
    ring

/-- No plan is better than the recursion. -/
private theorem play_le (B : Finset N) (σ : List N → Finset N → N) (n : ℕ) (l : List N) (h : N)
    (R : Finset N) (hn : #R = n) : play B σ n l h R ≤
      if h ∈ B then inside #(R \ B) #(R ∩ B) else chance #(R \ B) #(R ∩ B) := by
  induction n generalizing l h R with
  | zero =>
    rw [card_eq_zero] at hn
    subst hn
    simp [play, inside]
  | succ n ih =>
    have hR : R.Nonempty := card_pos.1 (by omega)
    by_cases hB : h ∈ B
    · simp only [play, hB, ite_true]
      split_ifs with hσ
      · refine (ih _ _ _ (by rw [card_erase_of_mem hσ]; omega)).trans ?_
        split_ifs with hσB
        · rw [(card_erase_in hσ hσB).1, (card_erase_in hσ hσB).2]
          exact inside_mono _ (Nat.sub_le _ _)
        · rw [(card_erase_out hσ hσB).1, (card_erase_out hσ hσB).2, inside,
            ite_eq_right (card_pos.2 ⟨_, mem_sdiff.2 ⟨hσ, hσB⟩⟩).ne']
      · unfold inside
        split_ifs
        · exact zero_le_one
        · exact (chance_mem_Icc _ _).1
    · simp only [play, hB, ite_false]
      rw [← average B R hR]
      refine div_le_div_of_nonneg_right (sum_le_sum fun j hj => ?_) (Nat.cast_nonneg _)
      exact ih _ _ _ (by rw [card_erase_of_mem hj]; omega)

private theorem play_eq {B : Finset N} {σ : List N → Finset N → N} (hσ : PassesOut B σ) (n : ℕ)
    (l : List N) (h : N) (R : Finset N) (hn : #R = n) : play B σ n l h R =
      if h ∈ B then inside #(R \ B) #(R ∩ B) else chance #(R \ B) #(R ∩ B) := by
  induction n generalizing l h R with
  | zero =>
    rw [card_eq_zero] at hn
    subst hn
    simp [play, inside]
  | succ n ih =>
    have hR : R.Nonempty := card_pos.1 (by omega)
    by_cases hB : h ∈ B
    · obtain ⟨h₁, h₂⟩ := hσ (h :: l) R hR
      simp only [play, hB, h₁, ite_true]
      rw [ih _ _ _ (by rw [card_erase_of_mem h₁]; omega)]
      split_ifs with hσB
      · have h₃ : #(R \ B) = 0 := by
          by_contra h₃
          exact h₂ (card_pos.1 (Nat.pos_of_ne_zero h₃)) hσB
        rw [(card_erase_in h₁ hσB).1, h₃]
        simp [inside]
      · rw [(card_erase_out h₁ hσB).1, (card_erase_out h₁ hσB).2, inside,
          ite_eq_right (card_pos.2 ⟨_, mem_sdiff.2 ⟨h₁, hσB⟩⟩).ne']
    · simp only [play, hB, ite_false]
      rw [← average B R hR]
      refine congrArg (· / _) (sum_congr rfl fun j hj => ?_)
      exact ih _ _ _ (by rw [card_erase_of_mem hj]; omega)

/-- **The best plan** is to pass the baton to players outside of the group. If the first holder `h`
is not in the group, then the chance of the group is given by the recursion. -/
theorem play_eq_chance {B : Finset N} {σ : List N → Finset N → N} (hσ : PassesOut B σ) {h : N}
    (hh : h ∉ B) (R : Finset N) : play B σ #R [] h R = chance #(R \ B) #(R ∩ B) := by
  rw [play_eq hσ _ _ _ _ rfl, ite_eq_right hh]

/-- The number `chance` is the largest probability over all plans of the group.

Reference: Linial, *Game-Theoretic Aspects of Computing* (1994), Example 4.6. -/
theorem isGreatest_chance (B : Finset N) {h : N} (hh : h ∉ B) (R : Finset N) :
    IsGreatest (Set.range fun σ => play B σ #R [] h R) (chance #(R \ B) #(R ∩ B)) := by
  classical
  constructor
  · let σ : List N → Finset N → N := fun _ R =>
      if h₁ : (R \ B).Nonempty then h₁.choose else if h₂ : R.Nonempty then h₂.choose else h
    refine ⟨σ, play_eq_chance (fun l R hR => ?_) hh R⟩
    by_cases h₁ : (R \ B).Nonempty
    · have h₂ := mem_sdiff.1 h₁.choose_spec
      simp only [σ, h₁, dite_true]
      exact ⟨h₂.1, fun _ => h₂.2⟩
    · simp only [σ, h₁, hR, dite_true, dite_false]
      exact ⟨hR.choose_spec, False.elim⟩
  · rintro _ ⟨σ, rfl⟩
    refine (play_le B σ _ _ _ _ rfl).trans_eq ?_
    rw [ite_eq_right hh]

end

end GameTheoryLib.Coalitional.BatonGame
