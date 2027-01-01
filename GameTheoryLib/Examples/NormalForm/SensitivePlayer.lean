module

public import GameTheoryLib.NormalForm.LargeGames

import GameTheoryLib.MathlibExtras.StdSimplex
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# A few sensitive players

There are two actions, `true` and `false`. All players but one or two prefer `false`, whatever the
others do. The payoffs of the last one or two players are continuous in the share of the players
who use `true`. But they become more and more sensitive as the number of players grows: one player
more or less at `true` makes a big difference.

* In the game `one`, the sensitive player wants to use `true` if nobody uses it. But if only this
  player uses `true`, then `false` is better. Here we compare the payoffs for the same distribution
  (`not_exists_one`).
* In the game `two`, one sensitive player wants that exactly one player uses `true`, and the
  other one does not want this. Here each player knows that a move changes the distribution
  (`not_exists_two`).

So for each number of players, at each pure profile somebody can gain at least `1`. But
the sensitive players are only a small part of all players, and the other ones always have the same
payoffs. So both sequences of games are *tight*, even with finite sets in place of compact sets
(`isTight_one`, `isTight_two`).

Hence tight sequences of games need not have pure almost-equilibria that are good for *all* players.
Corollary 10 in the source claims this. By `exists_forall_card_exists_gain_le`, there are profiles
that are good for all players except a small part.

Reference: Khan & Sun, *Non-Cooperative Games with Many Players*, in: *Handbook of Game Theory* 3
(2002), ch. 46, Corollary 10.
-/

namespace GameTheoryLib.Examples.SensitivePlayer

open Convexity Finset MathlibExtras StrategicGame

public section

/-- A player who prefers `false`, whatever the others do. -/
@[expose] def calm (a : Bool) (_ : StdSimplex ℝ Bool) : ℝ := if a then 0 else 1

/-- One player has the payoff `0` for `false`. The payoff for `true` is `1` if nobody uses `true`,
and `-1` if somebody does. In between, it is linear. -/
@[expose] noncomputable def one (n : ℕ) (i : Fin (n + 1)) :
    Bool → StdSimplex ℝ Bool → ℝ :=
  if i = 0 then fun a q => if a then max (-1) (1 - 2 * ((n + 1 : ℕ) * q.weights true)) else 0
  else calm

/-- The value is `-1` at `1`, and it is `1` at `0` and from `2` on. -/
@[expose] noncomputable def parity (c : ℝ) : ℝ := min 1 (2 * |c - 1| - 1)

/-- Two players only care about the number of players who use `true`. The first one does not want
that it is one, and the second one wants it. -/
@[expose] noncomputable def two (n : ℕ) (i : Fin (n + 2)) :
    Bool → StdSimplex ℝ Bool → ℝ :=
  if i = 0 then fun _ q => parity ((n + 2 : ℕ) * q.weights true)
  else if i = 1 then fun _ q => -parity ((n + 2 : ℕ) * q.weights true)
  else calm

/-- A sequence of games is **tight** if, for each `η > 0`, there is one finite set of payoff
functions such that in each game the share of the players with other payoff functions is at most
`η`. Finite sets are compact, so this is stronger than tightness in the source. -/
@[expose] def IsTight {k : ℕ} (u : ∀ n, Fin (n + k) → Bool → StdSimplex ℝ Bool → ℝ) : Prop :=
  ∀ η > (0 : ℝ), ∃ V : Set (Bool → StdSimplex ℝ Bool → ℝ), V.Finite ∧
    ∀ n, ({i | u n i ∉ V}.ncard : ℝ) ≤ η * (n + k : ℕ)

/-- If all players but `k` are calm, then the sequence is tight. -/
private theorem isTight_of_ncard_le {k : ℕ} {u : ∀ n, Fin (n + k) → Bool → StdSimplex ℝ Bool → ℝ}
    (h : ∀ n, {i | u n i ≠ calm}.ncard ≤ k) : IsTight u := by
  intro η hη
  obtain ⟨m, hm⟩ := exists_nat_ge (k / η)
  let V := {calm} ∪ ⋃ n ∈ Set.Iio m, Set.range (u n)
  refine ⟨V, (Set.finite_singleton _).union
    ((Set.finite_Iio m).biUnion fun n _ => Set.finite_range _), fun n => ?_⟩
  by_cases hn : n < m
  · have : {i | u n i ∉ V} = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.2 fun i hi => hi (Or.inr ?_)
      exact Set.mem_biUnion (Set.mem_Iio.2 hn) ⟨i, rfl⟩
    rw [this, Set.ncard_empty, Nat.cast_zero]
    exact mul_nonneg hη.le (Nat.cast_nonneg _)
  · have h₁ : {i | u n i ∉ V}.ncard ≤ k :=
      (Set.ncard_le_ncard (show {i | u n i ∉ V} ⊆ {i | u n i ≠ calm} from
        fun i hi hc => hi (Or.inl hc)) (Set.toFinite _)).trans (h n)
    have h₂ : (k : ℝ) ≤ η * m := by rwa [div_le_iff₀' hη] at hm
    have h₃ : (m : ℝ) ≤ (n + k : ℕ) := by exact_mod_cast (not_lt.1 hn).trans (Nat.le_add_right n k)
    calc _ ≤ (k : ℝ) := by exact_mod_cast h₁
      _ ≤ η * m := h₂
      _ ≤ _ := by gcongr

/-- The games with one sensitive player are tight. -/
theorem isTight_one : IsTight (k := 1) one := by
  refine isTight_of_ncard_le fun n => (Set.ncard_le_ncard (t := {0}) (fun i hi => ?_)
    (Set.toFinite _)).trans_eq (Set.ncard_singleton _)
  by_contra h
  exact hi (ite_eq_right h)

/-- The games with two sensitive players are tight. -/
theorem isTight_two : IsTight (k := 2) two := by
  refine isTight_of_ncard_le fun n => (Set.ncard_le_ncard (t := {0, 1}) (fun i hi => ?_)
    (Set.toFinite _)).trans (Set.ncard_insert_le _ _ |>.trans (by simp))
  by_contra h
  rw [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at h
  exact hi ((ite_eq_right h.1).trans (ite_eq_right h.2))

private theorem continuous_calm (a : Bool) : Continuous (calm a) := continuous_const

/-- The payoffs are continuous in the distribution. -/
theorem continuous_one (n : ℕ) (i : Fin (n + 1)) (a : Bool) : Continuous (one n i a) := by
  unfold one
  split_ifs
  · cases a
    · exact continuous_const
    · exact continuous_const.max (continuous_const.sub (continuous_const.mul
        (continuous_const.mul (StdSimplex.continuous_weights_apply ℝ true))))
  · exact continuous_calm a

/-- The payoffs are continuous in the distribution. -/
theorem continuous_two (n : ℕ) (i : Fin (n + 2)) (a : Bool) : Continuous (two n i a) := by
  have h : Continuous fun q : StdSimplex ℝ Bool => parity ((n + 2 : ℕ) * q.weights true) :=
    continuous_const.min ((continuous_const.mul (continuous_abs.comp ((continuous_const.mul
      (StdSimplex.continuous_weights_apply ℝ true)).sub continuous_const))).sub continuous_const)
  unfold two
  split_ifs
  · exact h
  · exact h.neg
  · exact continuous_calm a

private theorem card_mul_weights {m : ℕ} [NeZero m] (σ : Fin m → Bool) :
    (m : ℝ) * (empiricalLaw σ).weights true = #{i | σ i = true} := by
  rw [weights_empiricalLaw, Fintype.card_fin, mul_div_cancel₀]
  exact_mod_cast NeZero.ne m

/-- **No almost-equilibrium with one sensitive player.** For each number of players and each pure
profile, some player gains at least `1` with another action, for the same distribution. -/
theorem not_exists_one (n : ℕ) {ε : ℝ} (hε : ε < 1) :
    ¬ ∃ σ : Fin (n + 1) → Bool, ∀ i a,
      one n i a (empiricalLaw σ) ≤ one n i (σ i) (empiricalLaw σ) + ε := by
  rintro ⟨σ, h⟩
  have hcalm (i : Fin (n + 1)) (hi : i ≠ 0) : σ i = false := by
    by_contra hσ
    have := h i false
    rw [Bool.not_eq_false] at hσ
    simp only [one, ite_eq_right hi, hσ, calm, ite_true, Bool.false_eq_true, ite_false] at this
    linarith
  cases h₀ : σ 0
  · have h₁ := h 0 true
    have h₂ : ({i | σ i = true} : Finset (Fin (n + 1))) = ∅ := by
      ext i
      by_cases hi : i = 0
      · simp [hi, h₀]
      · simp [hcalm i hi]
    simp only [one, ite_true, h₀, card_mul_weights, h₂, card_empty, Bool.false_eq_true,
      ite_false] at h₁
    norm_num at h₁
    linarith
  · have h₁ := h 0 false
    have h₂ : ({i | σ i = true} : Finset (Fin (n + 1))) = {0} := by
      ext i
      by_cases hi : i = 0
      · simp [hi, h₀]
      · simp [hcalm i hi, hi]
    simp only [one, ite_true, h₀, card_mul_weights, h₂, card_singleton, Bool.false_eq_true,
      ite_false] at h₁
    norm_num at h₁
    linarith

/-- **No almost-equilibrium with two sensitive players.** For each number of players, and for
`ε < 1`, the game has no `ε`-equilibrium in pure actions. -/
theorem not_exists_two (n : ℕ) {ε : ℝ} (hε : ε < 1) :
    ¬ ∃ σ, (distributionGame (fun _ a => a) (two n)).IsApproxNashEquilibrium ε σ := by
  rintro ⟨σ : Fin (n + 2) → Bool, h⟩
  replace h (i : Fin (n + 2)) (a : Bool) : two n i (Function.update σ i a i)
      (empiricalLaw (Function.update σ i a)) ≤ two n i (σ i) (empiricalLaw σ) + ε := h i a
  have h01 : (1 : Fin (n + 2)) ≠ 0 := by simp
  have hcalm (i : Fin (n + 2)) (hi : i ≠ 0) (hi' : i ≠ 1) : σ i = false := by
    by_contra hσ
    have := h i false
    rw [Bool.not_eq_false] at hσ
    simp only [two, ite_eq_right hi, ite_eq_right hi', hσ, calm, ite_true, Bool.false_eq_true,
      ite_false, Function.update_self] at this
    linarith
  -- The number of players at `true` only depends on the two sensitive players.
  have hcard (τ : Fin (n + 2) → Bool) (hτ : ∀ i, i ≠ 0 → i ≠ 1 → τ i = false) :
      #{i | τ i = true} = (if τ 0 then 1 else 0) + if τ 1 then 1 else 0 := by
    rw [card_filter, Fin.sum_univ_succ, Fin.sum_univ_succ, sum_eq_zero, add_zero]
    · rfl
    · intro i _
      rw [hτ _ (Fin.succ_ne_zero _) (by simp [Fin.ext_iff])]
      rfl
  have h₀ := h 0 (!σ 0)
  have h₁ := h 1 (!σ 1)
  simp only [two, ite_true, ite_eq_right h01, card_mul_weights] at h₀ h₁
  rw [hcard σ hcalm, hcard _ fun i hi hi' => by rw [Function.update_of_ne hi, hcalm i hi hi'],
    Function.update_self, Function.update_of_ne h01] at h₀
  rw [hcard σ hcalm, hcard _ fun i hi hi' => by rw [Function.update_of_ne hi', hcalm i hi hi'],
    Function.update_self, Function.update_of_ne h01.symm] at h₁
  have p₀ : parity 0 = 1 := by norm_num [parity]
  have p₁ : parity 1 = -1 := by norm_num [parity]
  have p₂ : parity 2 = 1 := by norm_num [parity]
  generalize σ 0 = a at h₀ h₁
  generalize σ 1 = b at h₀ h₁
  cases a <;> cases b <;> norm_num [p₀, p₁, p₂] at h₀ h₁ <;> linarith

end

end GameTheoryLib.Examples.SensitivePlayer
