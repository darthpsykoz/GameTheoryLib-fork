module

public import GameTheoryLib.Examples.NormalForm.ChannelChoice
public import GameTheoryLib.Examples.NormalForm.RandomAccessCount

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Two channels

Some users share two channels, and a user is successful if nobody else chooses the same channel. We
find all mixed equilibria. There are two kinds of them.

- Some user always chooses the first channel, and some user always chooses the second one. The
  others can do what they want, since they are never successful.
- All users toss a coin.

For three users, the payoffs of all equilibria follow. Either one user gets nothing and the two
others share the payoff one, or each user gets one quarter.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), §9.3.2.1.
-/

namespace GameTheoryLib.Examples.ChannelChoice

open Finset Function StrategicGame Convexity

public section

variable {N : Type*} [Fintype N] [DecidableEq N] {μ : N → MixedStrategy Bool}

private theorem add_eq_one (p : MixedStrategy Bool) : p.weights true + p.weights false = 1 := by
  rw [← sum_weights p, Fintype.sum_bool]

private theorem free_eq_zero {i j : N} {c : Bool} (hj : (μ j).weights c = 1) (hji : j ≠ i) :
    free μ i c = 0 :=
  prod_eq_zero (mem_erase.2 ⟨hji, mem_univ j⟩) (by rw [hj, sub_self])

/-- If a user always chooses the channel `c` and the others use the other channel sometimes, then
some user always chooses the other channel. -/
private theorem exists_other [Nontrivial N]
    (h : ∀ i c, 0 < (μ i).weights c → ∀ d, free μ i d ≤ free μ i c) {i : N} {c : Bool}
    (hi : (μ i).weights c = 1) : ∃ j, (μ j).weights (!c) = 1 := by
  have hsum (j : N) : (μ j).weights c + (μ j).weights (!c) = 1 := by
    cases c
    · rw [add_comm]; exact add_eq_one (μ j)
    · exact add_eq_one (μ j)
  by_contra! hno
  have hpos (j : N) : 0 < 1 - (μ j).weights (!c) :=
    sub_pos.2 ((weights_le_one (μ j) _).lt_of_ne (hno j))
  obtain ⟨j, hj⟩ := exists_ne i
  have h₁ := h j c (by linarith [hpos j, hsum j]) (!c)
  rw [free_eq_zero hi hj.symm] at h₁
  exact absurd (prod_pos fun k _ => hpos k) (not_lt.2 h₁)

/-- **All equilibria for two channels.** Let there be at least two users. Either some user always
chooses the first channel and some user always chooses the second one, or all users toss a coin.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), §9.3.2.1,
for three users. -/
theorem isNashEquilibrium_two_iff [Nontrivial N] :
    (channelGame N Bool).mixedExtension.IsNashEquilibrium μ ↔
      ((∃ i, (μ i).weights true = 1) ∧ ∃ i, (μ i).weights false = 1) ∨
        ∀ i, (μ i).weights true = 1 / 2 := by
  have hcoin : (∀ i, (μ i).weights true = 1 / 2) ↔
      ∀ i c, (μ i).weights c = 1 / Fintype.card Bool := by
    refine forall_congr' fun i => ?_
    rw [Bool.forall_bool, Fintype.card_bool, Nat.cast_ofNat]
    have := add_eq_one (μ i)
    exact ⟨fun h => ⟨by linarith, h⟩, fun h => h.2⟩
  constructor
  · intro h
    have hf := isNashEquilibrium_iff_free.1 h
    by_cases hone : ∃ i c, (μ i).weights c = 1
    · obtain ⟨i, c, hi⟩ := hone
      obtain ⟨j, hj⟩ := exists_other hf hi
      cases c
      · exact .inl ⟨⟨j, hj⟩, i, hi⟩
      · exact .inl ⟨⟨i, hi⟩, j, hj⟩
    · push Not at hone
      refine .inr (hcoin.2 ((isNashEquilibrium_iff_uniform fun i c => ?_).1 h))
      have h₁ := add_eq_one (μ i)
      have h₂ := (weights_le_one (μ i) (!c)).lt_of_ne (hone i _)
      cases c
      · simp only [Bool.not_false] at h₂
        linarith
      · simp only [Bool.not_true] at h₂
        linarith
  · rintro (⟨⟨i, hi⟩, j, hj⟩ | h)
    · refine isNashEquilibrium_iff_free.2 fun k c hc d => ?_
      by_cases hcd : d = c
      · rw [hcd]
      -- Some other user always chooses the channel `d`.
      obtain ⟨l, hl⟩ : ∃ l, (μ l).weights d = 1 := by
        cases d
        exacts [⟨j, hj⟩, ⟨i, hi⟩]
      have hlk : l ≠ k := by
        rintro rfl
        have h₁ := add_eq_one (μ l)
        cases c <;> cases d <;> first | exact hcd rfl | linarith
      rw [free_eq_zero hl hlk]
      exact free_nonneg k c
    · refine (isNashEquilibrium_iff_uniform fun i c => ?_).2 (hcoin.1 h)
      rw [hcoin.1 h]
      norm_num

/-! ### Three users -/

private theorem payoff_three (μ : Fin 3 → MixedStrategy Bool) {x : Fin 3 → ℝ}
    (hx : ∀ i, (μ i).weights true = x i) :
    (channelGame (Fin 3) Bool).expectedPayoff μ 0 =
        x 0 * ((1 - x 1) * (1 - x 2)) + (1 - x 0) * (x 1 * x 2) ∧
      (channelGame (Fin 3) Bool).expectedPayoff μ 1 =
        x 1 * ((1 - x 0) * (1 - x 2)) + (1 - x 1) * (x 0 * x 2) ∧
      (channelGame (Fin 3) Bool).expectedPayoff μ 2 =
        x 2 * ((1 - x 0) * (1 - x 1)) + (1 - x 2) * (x 0 * x 1) := by
  have hf (i : Fin 3) : (μ i).weights false = 1 - x i := by rw [← add_eq_one (μ i), ← hx i]; ring
  have h₀ : (univ : Finset (Fin 3)).erase 0 = {1, 2} := by decide
  have h₁ : (univ : Finset (Fin 3)).erase 1 = {0, 2} := by decide
  have h₂ : (univ : Finset (Fin 3)).erase 2 = {0, 1} := by decide
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [expectedPayoff_eq, free, h₀, h₁, h₂, hf, hx]

/-- **The payoffs of all equilibria for three users.** One user gets nothing and the others share
the payoff one, or each user gets one quarter.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), equation
(9.36). -/
theorem exists_isNashEquilibrium_payoff_iff {v : Fin 3 → ℝ} :
    (∃ μ : Fin 3 → MixedStrategy Bool,
      (channelGame (Fin 3) Bool).mixedExtension.IsNashEquilibrium μ ∧
        ∀ i, (channelGame (Fin 3) Bool).expectedPayoff μ i = v i) ↔
      ((∀ i, 0 ≤ v i) ∧ ∑ i, v i = 1 ∧ ∃ i, v i = 0) ∨ ∀ i, v i = 1 / 4 := by
  constructor
  · rintro ⟨μ, hμ, hv⟩
    obtain ⟨h₀, h₁, h₂⟩ := payoff_three μ (x := fun i => (μ i).weights true) fun _ => rfl
    rw [hv] at h₀ h₁ h₂
    have hnn (i : Fin 3) : (0 : ℝ) ≤ (μ i).weights true := (μ i).nonneg true
    have hle (i : Fin 3) := weights_le_one (μ i) true
    rcases isNashEquilibrium_two_iff.1 hμ with ⟨⟨i, hi⟩, j, hj⟩ | h
    · have hj : (μ j).weights true = 0 := by linarith [add_eq_one (μ j)]
      have hthree : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
      have key : 0 ≤ v 0 ∧ 0 ≤ v 1 ∧ 0 ≤ v 2 ∧ v 0 + v 1 + v 2 = 1 ∧
          (v 0 = 0 ∨ v 1 = 0 ∨ v 2 = 0) := by
        have g₀ := hnn 0
        have g₁ := hnn 1
        have g₂ := hnn 2
        have l₀ := hle 0
        have l₁ := hle 1
        have l₂ := hle 2
        rcases hthree i with rfl | rfl | rfl <;> rcases hthree j with rfl | rfl | rfl <;>
          first
          | linarith
          | (rw [hi, hj] at h₀ h₁ h₂
             refine ⟨by linarith, by linarith, by linarith, by linarith, ?_⟩
             first
             | exact .inl (by linarith)
             | exact .inr (.inl (by linarith))
             | exact .inr (.inr (by linarith)))
      obtain ⟨k₀, k₁, k₂, ksum, kzero⟩ := key
      refine .inl ⟨fun i => ?_, by rw [Fin.sum_univ_three, ksum], ?_⟩
      · rcases hthree i with rfl | rfl | rfl <;> assumption
      · exact kzero.elim (⟨_, ·⟩) (·.elim (⟨_, ·⟩) (⟨_, ·⟩))
    · refine .inr fun i => ?_
      simp only [h] at h₀ h₁ h₂
      fin_cases i
      exacts [h₀.trans (by norm_num), h₁.trans (by norm_num), h₂.trans (by norm_num)]
  · -- These probabilities give the payoffs.
    have key (x : Fin 3 → ℝ) (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1)
        (h : ((∃ i, x i = 1) ∧ ∃ i, x i = 0) ∨ ∀ i, x i = 1 / 2)
        (h₀ : x 0 * ((1 - x 1) * (1 - x 2)) + (1 - x 0) * (x 1 * x 2) = v 0)
        (h₁ : x 1 * ((1 - x 0) * (1 - x 2)) + (1 - x 1) * (x 0 * x 2) = v 1)
        (h₂ : x 2 * ((1 - x 0) * (1 - x 1)) + (1 - x 2) * (x 0 * x 1) = v 2) :
        ∃ μ : Fin 3 → MixedStrategy Bool,
          (channelGame (Fin 3) Bool).mixedExtension.IsNashEquilibrium μ ∧
            ∀ i, (channelGame (Fin 3) Bool).expectedPayoff μ i = v i := by
      have hw (i : Fin 3) : (RandomAccess.coin (x i) (hx i)).weights true = x i := by
        simp [RandomAccess.coin]
      have hw' (i : Fin 3) (hi : x i = 0) :
          (RandomAccess.coin (x i) (hx i)).weights false = 1 := by
        simp [RandomAccess.coin, hi]
      refine ⟨fun i => RandomAccess.coin (x i) (hx i), isNashEquilibrium_two_iff.2 ?_, ?_⟩
      · refine h.imp (fun ⟨⟨i, hi⟩, j, hj⟩ => ⟨⟨i, (hw i).trans hi⟩, j, hw' j hj⟩)
          fun h i => (hw i).trans (h i)
      · obtain ⟨g₀, g₁, g₂⟩ := payoff_three _ hw
        intro i
        fin_cases i
        exacts [g₀.trans h₀, g₁.trans h₁, g₂.trans h₂]
    rintro (⟨hv, hsum, i, hi⟩ | h)
    · rw [Fin.sum_univ_three] at hsum
      have hv₀ := hv 0
      have hv₁ := hv 1
      have hv₂ := hv 2
      have hle₁ : v 1 ≤ 1 := by linarith
      have hle₂ : v 2 ≤ 1 := by linarith
      fin_cases i
      · have hi : v 0 = 0 := hi
        refine key ![v 2, 1, 0] ?_ (.inl ⟨⟨1, rfl⟩, 2, rfl⟩) ?_ ?_ ?_
        · intro k
          fin_cases k
          exacts [⟨hv₂, hle₂⟩, ⟨zero_le_one, le_rfl⟩, ⟨le_rfl, zero_le_one⟩]
        all_goals
          simp only [Matrix.cons_val]
          linarith
      · have hi : v 1 = 0 := hi
        refine key ![1, v 2, 0] ?_ (.inl ⟨⟨0, rfl⟩, 2, rfl⟩) ?_ ?_ ?_
        · intro k
          fin_cases k
          exacts [⟨zero_le_one, le_rfl⟩, ⟨hv₂, hle₂⟩, ⟨le_rfl, zero_le_one⟩]
        all_goals
          simp only [Matrix.cons_val]
          linarith
      · have hi : v 2 = 0 := hi
        refine key ![1, 0, v 1] ?_ (.inl ⟨⟨0, rfl⟩, 1, rfl⟩) ?_ ?_ ?_
        · intro k
          fin_cases k
          exacts [⟨zero_le_one, le_rfl⟩, ⟨le_rfl, zero_le_one⟩, ⟨hv₁, hle₁⟩]
        all_goals
          simp only [Matrix.cons_val]
          linarith
    · refine key (fun _ => 1 / 2) (fun _ => by constructor <;> norm_num) (.inr fun _ => rfl) ?_ ?_
        ?_ <;> rw [h] <;> norm_num

end

end GameTheoryLib.Examples.ChannelChoice
