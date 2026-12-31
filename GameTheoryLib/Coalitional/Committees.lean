module

public import GameTheoryLib.Coalitional.Tribes
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Committees of committees

A rule is fair to both answers if the opposite votes give the opposite answer (`IsNeutral`). With
simple majority, about `√n` of `n` voters are enough for a large influence. This file has a fair
rule for which a group needs more voters.

Take three committees that all use the same rule, and let the majority of the three committees
decide (`committees`). Repeat this `d` times, and start with a single voter. Then there are
`n = 3 ^ d` voters (`iteratedMajority`).

- `influence_committees`: if a group has the influences `x`, `y` and `z` in the three committees,
  then its influence is `(x + y + z - x * y * z) / 2`.
- `influence_iteratedMajority_le`: a group of `k` voters has at most the influence `k / 2 ^ d`.
- `exists_influence_iteratedMajority_eq_one`: some group of `2 ^ d` voters always decides.
- `card_voter_rpow`: the number `2 ^ d` is equal to `n ^ (log 2 / log 3)`, which is about
  `n ^ 0.63`.

Reference: Linial, *Game-Theoretic Aspects of Computing*, in *Handbook of Game Theory* 2 (1994),
ch. 38, §4.2, Theorem 4.5 and the example of the iterated majority of three, page 1380 (Ben-Or and
Linial 1989). The source gives the orders without proofs. The proofs are our own.
-/

namespace GameTheoryLib.Coalitional

public section

open Finset

section Neutral

variable {N : Type*} [Fintype N] [DecidableEq N]

/-- **A neutral rule**: if all voters change their votes, then the answer changes. The source calls
these rules symmetric.

Reference: Linial, *Game-Theoretic Aspects of Computing* (1994), §4.2, page 1379. -/
@[expose] def IsNeutral (W : Finset (Finset N)) : Prop := ∀ S, Sᶜ ∈ W ↔ S ∉ W

variable {W : Finset (Finset N)}

private theorem mem_reachable {S T : Finset N} : S ∈ reachable W T ↔ ∃ R ∈ W, R \ T = S \ T := by
  simp [reachable]

/-- With a neutral rule, yes and no have the same probability in a random vote. -/
theorem IsNeutral.card_eq (hW : IsNeutral W) : (#W : ℝ) / 2 ^ Fintype.card N = 1 / 2 := by
  have h₁ : #Wᶜ = #W := card_nbij' compl compl
    (fun S hS => by simpa [hW S] using hS) (fun S hS => by simpa [hW S] using hS)
    (fun S _ => compl_compl S) fun S _ => compl_compl S
  have h₂ := card_add_card_compl W
  rw [h₁, Fintype.card_finset] at h₂
  have h₃ : (#W : ℝ) + #W = 2 ^ Fintype.card N := by exact_mod_cast h₂
  rw [div_eq_iff (by positivity)]
  linarith

/-- With a neutral rule, a group has the same influence towards yes and towards no. So the influence
gives the probability that the group can reach yes. -/
theorem IsNeutral.influence_eq (hW : IsNeutral W) (T : Finset N) :
    influence W T = 2 * (#(reachable W T) / 2 ^ Fintype.card N) - 1 := by
  have key {S : Finset N} : Sᶜ ∈ reachable W T ↔ S ∈ reachable Wᶜ T := by
    have hd (R : Finset N) : R \ T = Sᶜ \ T ↔ Rᶜ \ T = S \ T := by
      simp only [Finset.ext_iff, mem_sdiff, mem_compl]
      refine forall_congr' fun k => ?_
      tauto
    simp only [mem_reachable]
    constructor
    · rintro ⟨R, hR, h⟩
      exact ⟨Rᶜ, by simpa [hW R] using hR, (hd R).1 h⟩
    · rintro ⟨R, hR, h⟩
      exact ⟨Rᶜ, (hW R).2 (mem_compl.1 hR), (hd _).2 (by rwa [compl_compl])⟩
  have h₁ : #(reachable Wᶜ T) = #(reachable W T) := card_nbij' compl compl
    (fun S hS => key.2 hS) (fun S hS => key.1 (by rwa [compl_compl]))
    (fun S _ => compl_compl S) fun S _ => compl_compl S
  have h₂ : (#Wᶜ : ℝ) / 2 ^ Fintype.card N = 1 / 2 := by
    have h₃ : (#W : ℝ) + #Wᶜ = 2 ^ Fintype.card N := by
      have := card_add_card_compl W
      rw [Fintype.card_finset] at this
      exact_mod_cast this
    have h₄ := hW.card_eq
    rw [div_eq_iff (by positivity)] at h₄ ⊢
    linarith
  rw [influence_eq_add, influenceToNo, influenceToYes, influenceToYes, sub_div, sub_div, h₁, h₂,
    hW.card_eq]
  ring

/-- **Three committees.** Each of three committees uses the rule `W`, and the answer is yes if at
least two committees say yes. The voter `(j, i)` is the member `i` of the committee `j`.

Reference: Linial, *Game-Theoretic Aspects of Computing* (1994), §4.2, page 1380. -/
@[expose] def committees (W : Finset (Finset N)) : Finset (Finset (Fin 3 × N)) :=
  {S | 2 ≤ #{j | blockVotes S j ∈ W}}

/-- Three committees with a neutral rule are neutral together. -/
theorem IsNeutral.committees (hW : IsNeutral W) : IsNeutral (committees W) := fun S => by
  have h₁ (j : Fin 3) : blockVotes Sᶜ j ∈ W ↔ blockVotes S j ∉ W := by
    rw [← hW]
    congr! 1
    ext i
    simp [mem_blockVotes]
  have h₂ := card_filter_add_card_filter_not (s := (univ : Finset (Fin 3)))
    fun j => blockVotes S j ∈ W
  rw [card_univ, Fintype.card_fin] at h₂
  simp only [Coalitional.committees, mem_filter, mem_univ, true_and, h₁]
  omega

/-- A group can reach yes if it can reach yes in two committees. -/
private theorem reachable_committees (W : Finset (Finset N)) (T : Finset (Fin 3 × N)) :
    reachable (committees W) T =
      ({S | 2 ≤ #{j | blockVotes S j ∈ reachable W (blockVotes T j)}} :
        Finset (Finset (Fin 3 × N))) := by
  ext S
  simp only [mem_reachable, committees, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨R, hR, h⟩
    refine hR.trans (card_le_card fun j hj => ?_)
    simp only [mem_filter, mem_univ, true_and] at hj ⊢
    refine ⟨_, hj, ?_⟩
    ext i
    have := Finset.ext_iff.1 h (j, i)
    simpa [mem_blockVotes] using this
  · intro h
    have hex (j : Fin 3) : ∃ R : Finset N, R \ blockVotes T j = blockVotes S j \ blockVotes T j ∧
        ((∃ R ∈ W, R \ blockVotes T j = blockVotes S j \ blockVotes T j) → R ∈ W) := by
      by_cases hj : ∃ R ∈ W, R \ blockVotes T j = blockVotes S j \ blockVotes T j
      · obtain ⟨R, hR, h'⟩ := hj
        exact ⟨R, h', fun _ => hR⟩
      · exact ⟨_, rfl, fun h' => absurd h' hj⟩
    choose R hR hRW using hex
    have hblock (j : Fin 3) :
        blockVotes ({p | p.2 ∈ R p.1} : Finset (Fin 3 × N)) j = R j := by
      ext i
      simp [mem_blockVotes]
    refine ⟨({p | p.2 ∈ R p.1} : Finset (Fin 3 × N)), ?_, ?_⟩
    · refine h.trans (card_le_card fun j hj => ?_)
      simp only [mem_filter, mem_univ, true_and, hblock] at hj ⊢
      exact hRW j hj
    · ext ⟨j, i⟩
      have := Finset.ext_iff.1 (hR j) i
      simpa [mem_blockVotes] using this

/-- The probability that at least two of three independent events happen. -/
private theorem card_two_le (F : Fin 3 → Finset (Finset N)) {r : Fin 3 → ℝ}
    (hr : ∀ j, r j = #(F j) / 2 ^ Fintype.card N) :
    (#({S | 2 ≤ #{j | blockVotes S j ∈ F j}} : Finset (Finset (Fin 3 × N))) : ℝ) /
      2 ^ Fintype.card (Fin 3 × N) =
        r 0 * r 1 + r 0 * r 2 + r 1 * r 2 - 2 * (r 0 * r 1 * r 2) := by
  have h₁ := card_forall_blockVotes (M := Fin 3) (B := N) F
  have h₂ := card_forall_blockVotes (M := Fin 3) (B := N) ![F 0, F 1, univ]
  have h₃ := card_forall_blockVotes (M := Fin 3) (B := N) ![F 0, univ, F 2]
  have h₄ := card_forall_blockVotes (M := Fin 3) (B := N) ![univ, F 1, F 2]
  simp only [Fin.prod_univ_three, Fin.forall_fin_succ, IsEmpty.forall_iff,
    Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_succ, mem_univ,
    and_true, true_and, Fin.isValue, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, card_univ,
    Fintype.card_finset] at h₁ h₂ h₃ h₄
  have hcount : #({S | 2 ≤ #{j | blockVotes S j ∈ F j}} : Finset (Finset (Fin 3 × N))) +
      2 * (#(F 0) * #(F 1) * #(F 2)) = #(F 0) * #(F 1) * 2 ^ Fintype.card N +
        #(F 0) * 2 ^ Fintype.card N * #(F 2) + 2 ^ Fintype.card N * #(F 1) * #(F 2) := by
    rw [← h₁, ← h₂, ← h₃, ← h₄]
    simp only [card_filter, mul_sum, ← sum_add_distrib, Fin.sum_univ_three]
    refine sum_congr rfl fun S _ => ?_
    by_cases ha : blockVotes S 0 ∈ F 0 <;> by_cases hb : blockVotes S 1 ∈ F 1 <;>
      by_cases hc : blockVotes S 2 ∈ F 2 <;> simp [ha, hb, hc]
  have h₅ : (2 : ℝ) ^ Fintype.card (Fin 3 × N) =
      2 ^ Fintype.card N * 2 ^ Fintype.card N * 2 ^ Fintype.card N := by
    rw [Fintype.card_prod, Fintype.card_fin, ← pow_add, ← pow_add]
    congr 1
    ring
  have h₆ := congrArg (fun n : ℕ => (n : ℝ)) hcount
  push_cast at h₆
  rw [hr, hr, hr, h₅]
  field_simp
  linarith

/-- **The influence in three committees.** Let a group have the influences `x`, `y` and `z` in three
committees with the same neutral rule. Then its influence on the majority of the committees is
`(x + y + z - x * y * z) / 2`. -/
theorem influence_committees (hW : IsNeutral W) (T : Finset (Fin 3 × N)) :
    influence (committees W) T =
      (∑ j, influence W (blockVotes T j) - ∏ j, influence W (blockVotes T j)) / 2 := by
  rw [hW.committees.influence_eq, reachable_committees,
    card_two_le (fun j => reachable W (blockVotes T j)) fun _ => rfl, Fin.sum_univ_three,
    Fin.prod_univ_three, hW.influence_eq, hW.influence_eq, hW.influence_eq]
  ring

end Neutral

/-! ### Repeated committees -/

/-- The voters after `d` levels of committees. A voter has a committee on each level. -/
@[expose] def Voter : ℕ → Type
  | 0 => Unit
  | d + 1 => Fin 3 × Voter d

/-- There are finitely many voters. -/
instance instFintypeVoter : ∀ d, Fintype (Voter d)
  | 0 => inferInstanceAs (Fintype Unit)
  | d + 1 => letI := instFintypeVoter d; inferInstanceAs (Fintype (Fin 3 × Voter d))

/-- One can decide if two voters are equal. -/
instance instDecidableEqVoter : ∀ d, DecidableEq (Voter d)
  | 0 => inferInstanceAs (DecidableEq Unit)
  | d + 1 => letI := instDecidableEqVoter d; inferInstanceAs (DecidableEq (Fin 3 × Voter d))

/-- There are `3 ^ d` voters. -/
theorem card_voter (d : ℕ) : Fintype.card (Voter d) = 3 ^ d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [pow_succ', ← ih]
    exact (Fintype.card_prod (Fin 3) (Voter d)).trans (by rw [Fintype.card_fin])

/-- **The iterated majority of three.** On the lowest level, a single voter decides. On each higher
level, the majority of three committees decides.

Reference: Linial, *Game-Theoretic Aspects of Computing* (1994), §4.2, page 1380. -/
@[expose] def iteratedMajority : ∀ d, Finset (Finset (Voter d))
  | 0 => {univ}
  | d + 1 => committees (iteratedMajority d)

/-- The iterated majority is neutral. -/
theorem isNeutral_iteratedMajority (d : ℕ) : IsNeutral (iteratedMajority d) := by
  induction d with
  | zero =>
    have h : ∀ S : Finset Unit, Sᶜ ∈ ({univ} : Finset (Finset Unit)) ↔
      S ∉ ({univ} : Finset (Finset Unit)) := by decide
    exact h
  | succ d ih => exact ih.committees

private theorem influence_zero (T : Finset (Voter 0)) : influence (iteratedMajority 0) T = #T := by
  have h : ∀ T : Finset Unit, #(reachable ({univ} : Finset (Finset Unit)) T) = 1 + #T := by decide
  rw [(isNeutral_iteratedMajority 0).influence_eq, card_voter, pow_zero, pow_one,
    show #(reachable (iteratedMajority 0) T) = 1 + #T from h T]
  push_cast
  ring

/-- **Small groups have a small influence.** After `d` levels, a group of `k` voters has at most the
influence `k / 2 ^ d`.

Reference: Linial, *Game-Theoretic Aspects of Computing* (1994), Theorem 4.5. -/
theorem influence_iteratedMajority_le (d : ℕ) (T : Finset (Voter d)) :
    influence (iteratedMajority d) T ≤ #T / 2 ^ d := by
  induction d with
  | zero => rw [influence_zero, pow_zero, div_one]
  | succ d ih =>
    have h₁ : #T = ∑ j : Fin 3, #(blockVotes (M := Fin 3) (B := Voter d) T j) := by
      have h := card_eq_sum_card_fiberwise (s := T) (t := (univ : Finset (Fin 3)))
        (f := fun p : Fin 3 × Voter d => p.1) fun _ _ => mem_univ _
      refine h.trans (sum_congr rfl fun j _ => ?_)
      refine card_nbij' (fun p : Fin 3 × Voter d => p.2) (fun i => (j, i)) ?_ ?_ ?_ ?_
      · rintro ⟨l, i⟩ hp
        obtain ⟨hp', rfl⟩ := mem_filter.1 hp
        exact mem_blockVotes.2 hp'
      · exact fun i hi => mem_filter.2 ⟨mem_blockVotes.1 hi, rfl⟩
      · rintro ⟨l, i⟩ hp
        obtain ⟨_, rfl⟩ := mem_filter.1 hp
        rfl
      · exact fun i _ => rfl
    have h₂ := influence_committees (isNeutral_iteratedMajority d) T
    have h₃ : 0 ≤ ∏ j, influence (iteratedMajority d) (blockVotes T j) :=
      prod_nonneg fun j _ => influence_nonneg _ _
    have h₄ := sum_le_sum fun j (_ : j ∈ (univ : Finset (Fin 3))) => ih (blockVotes T j)
    rw [← sum_div, ← Nat.cast_sum, ← h₁] at h₄
    calc influence (iteratedMajority (d + 1)) T
        = (∑ j, influence (iteratedMajority d) (blockVotes T j) -
            ∏ j, influence (iteratedMajority d) (blockVotes T j)) / 2 := h₂
      _ ≤ #T / 2 ^ d / 2 := by linarith
      _ = #T / 2 ^ (d + 1) := by rw [pow_succ, div_div]

/-- **Some larger groups always decide.** After `d` levels, there is a group of `2 ^ d` voters with
the influence one. So the bound in `influence_iteratedMajority_le` is exact for this group. -/
theorem exists_influence_iteratedMajority_eq_one (d : ℕ) :
    ∃ T : Finset (Voter d), #T = 2 ^ d ∧ influence (iteratedMajority d) T = 1 := by
  induction d with
  | zero => exact ⟨(univ : Finset (Voter 0)), rfl, by
    rw [influence_zero, card_univ, card_voter, pow_zero, Nat.cast_one]⟩
  | succ d ih =>
    obtain ⟨T, hT, h⟩ := ih
    let U : Finset (Fin 3 × Voter d) := {0, 1} ×ˢ T
    have h₀ : blockVotes U 0 = T := by ext i; simp [U, mem_blockVotes]
    have h₁ : blockVotes U 1 = T := by ext i; simp [U, mem_blockVotes]
    have h₂ : blockVotes U 2 = ∅ := by ext i; simp [U, mem_blockVotes]
    have h₃ : influence (iteratedMajority d) ∅ = 0 :=
      le_antisymm (by simpa using influence_iteratedMajority_le d ∅) (influence_nonneg _ _)
    refine ⟨U, ?_, ?_⟩
    · rw [pow_succ', ← hT]
      exact card_product _ _
    · refine (influence_committees (isNeutral_iteratedMajority d) U).trans ?_
      rw [Fin.sum_univ_three, Fin.prod_univ_three, h₀, h₁, h₂, h, h₃]
      norm_num

/-- In terms of the number `n` of voters, the size `2 ^ d` is `n ^ (log 2 / log 3)`.

Reference: Linial, *Game-Theoretic Aspects of Computing* (1994), Theorem 4.5. -/
theorem card_voter_rpow (d : ℕ) :
    (Fintype.card (Voter d) : ℝ) ^ (Real.log 2 / Real.log 3) = 2 ^ d := by
  have h₁ : Real.log 3 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [card_voter, Real.rpow_def_of_pos (by positivity)]
  push_cast
  rw [Real.log_pow, mul_assoc, mul_div_cancel₀ _ h₁, ← Real.log_pow, Real.exp_log (by positivity)]

end

end GameTheoryLib.Coalitional
