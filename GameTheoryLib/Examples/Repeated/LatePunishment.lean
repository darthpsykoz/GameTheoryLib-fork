module

public import GameTheoryLib.Examples.NormalForm.PotentialPrisonersDilemma
public import GameTheoryLib.Repeated.LongRun.FolkTheorem

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Punishments that come too late

Player `false` can take a prize in each round, unless player `true` guards it. Guarding costs
nothing. Suppose that player `true` starts to guard only a long time after the first theft, and that
this delay grows with the round of the theft. In the limit, a theft has no value. So never taking
the prize is a long-run equilibrium. But for each number of rounds, there is a good moment for a
theft, so this is not a uniform equilibrium.

In the prisoners' dilemma, cooperation is a uniform equilibrium. With a known number of rounds,
nobody would cooperate.
-/

namespace GameTheoryLib.Examples.LatePunishment

@[expose] public section

open Filter StrategicGame Topology

/-- Player `false` gets one if they take the prize and player `true` does not guard it. -/
def game : StrategicGame Bool ℝ where
  strategy _ := Bool
  payoff a i := if i then 0 else if a false then (if a true then 0 else 1) else 0

private theorem payoff_of_not_take {a : game.Profile} (h : a false = false) :
    game.payoff a false = 0 := by
  simp [game, h]

/-- Player `false` never takes the prize. If it is taken in round `k`, then player `true` guards it
after round `(k + 1) ^ 2`. -/
noncomputable def late : game.ForeverProfile
  | false => fun _ _ => false
  | true => fun t h => by
      classical exact decide (∃ k : Fin t, h k false = true ∧ ((k : ℕ) + 1) ^ 2 < t)

variable {T : ℕ}

/-- The payoffs of player `false` after a deviation. -/
private theorem payoff_deviate (τ : (game.finitelyRepeated T).strategy false) (t : ℕ) :
    (game.payoff (game.play (deviate (G := game.finitelyRepeated T) late false τ) t) false = 1 ∧
      game.play (deviate (G := game.finitelyRepeated T) late false τ) t false = true ∧
      ∀ k < t, game.play (deviate (G := game.finitelyRepeated T) late false τ) k false = true →
        t ≤ (k + 1) ^ 2) ∨
    (game.payoff (game.play (deviate (G := game.finitelyRepeated T) late false τ) t) false = 0 ∧
      (game.play (deviate (G := game.finitelyRepeated T) late false τ) t false = true →
        ∃ k < t, game.play (deviate (G := game.finitelyRepeated T) late false τ) k false = true ∧
          (k + 1) ^ 2 < t)) := by
  classical
  set y := game.play (deviate (G := game.finitelyRepeated T) late false τ) with hy
  have h₁ : y t true = decide (∃ k : Fin t, y k false = true ∧ ((k : ℕ) + 1) ^ 2 < t) :=
    (congrFun (FinitelyRepeated.play_deviate (S := game) (T := T) late false τ t) true).trans
      ((deviate_of_ne _ _ (by decide)).trans (by simp only [late]; congr))
  change (game.payoff (y t) false = 1 ∧ _) ∨ (game.payoff (y t) false = 0 ∧ _)
  by_cases h₂ : y t false = true
  · by_cases h₃ : ∃ k : Fin t, y k false = true ∧ ((k : ℕ) + 1) ^ 2 < t
    · refine .inr ⟨?_, fun _ => ?_⟩
      · have h₄ : y t true = true := h₁.trans (decide_eq_true h₃)
        simp [game, h₂, h₄]
      · obtain ⟨k, hk⟩ := h₃
        exact ⟨k, k.2, hk⟩
    · refine .inl ⟨?_, h₂, fun k hk h => ?_⟩
      · have h₄ : y t true = false := h₁.trans (decide_eq_false h₃)
        simp [game, h₂, h₄]
      · by_contra hlt
        exact h₃ ⟨⟨k, hk⟩, h, not_le.1 hlt⟩
  · exact .inr ⟨by simp [game, h₂], fun h => absurd h h₂⟩

/-- **Never taking the prize is a long-run equilibrium.** Both players get nothing on average.

The idea is from Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Example 13.20. -/
theorem isLongRunEquilibrium_late : game.IsLongRunEquilibrium late fun _ => 0 := by
  have hzero (i : Bool) (T : ℕ) : (game.finitelyRepeated T).payoff late i = 0 := by
    refine (FinitelyRepeated.payoff_eq (S := game) (T := T) late i).trans ?_
    rw [Finset.sum_eq_zero fun t _ => ?_, zero_div]
    cases i
    · exact payoff_of_not_take
        (congrFun (FinitelyRepeated.play_eq (S := game) (T := T) late t) false)
    · rfl
  intro i
  refine ⟨tendsto_const_nhds.congr fun T => (hzero i T).symm, fun τ ε hε => ?_⟩
  cases i
  · -- From some round on, player `false` gets nothing.
    obtain ⟨K, hK⟩ : ∃ K : ℕ, ∀ T t, K ≤ t → game.payoff
        (game.play (deviate (G := game.finitelyRepeated T) late false τ) t) false = 0 := by
      by_cases h : ∃ k,
          game.play (deviate (G := game.finitelyRepeated 0) late false τ) k false = true
      · obtain ⟨k, hk⟩ := h
        refine ⟨(k + 1) ^ 2 + 1, fun T t ht => ?_⟩
        rcases payoff_deviate (T := T) τ t with ⟨-, -, h⟩ | ⟨h, -⟩
        · have := h k (by nlinarith) hk
          omega
        · exact h
      · push Not at h
        refine ⟨0, fun T t _ => ?_⟩
        rcases payoff_deviate (T := T) τ t with ⟨-, h', -⟩ | ⟨h', -⟩
        · exact absurd h' (h t)
        · exact h'
    have hlim : Tendsto (fun T : ℕ => (K : ℝ) / T) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    filter_upwards [hlim.eventually (gt_mem_nhds hε)] with T hT
    refine (FinitelyRepeated.payoff_eq (S := game) _ false).trans_le ?_
    rw [zero_add]
    refine le_trans (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg T)) hT.le
    calc ∑ t ∈ Finset.range T, game.payoff
          (game.play (deviate (G := game.finitelyRepeated T) late false τ) t) false
        ≤ ∑ t ∈ Finset.range T, if t < K then (1 : ℝ) else 0 := by
          refine Finset.sum_le_sum fun t _ => ?_
          split_ifs with h
          · rcases payoff_deviate (T := T) τ t with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
            exact zero_le_one
          · exact (hK T t (not_lt.1 h)).le
      _ ≤ K := by
          rw [Finset.sum_boole]
          refine Nat.cast_le.2 ((Finset.card_le_card (t := Finset.range K) fun t ht => ?_).trans_eq
            (Finset.card_range K))
          exact Finset.mem_range.2 (Finset.mem_filter.1 ht).2
  · refine .of_forall fun T => ?_
    refine (FinitelyRepeated.payoff_eq (S := game) _ true).trans_le ?_
    have h : ∑ t ∈ Finset.range T, game.payoff
        (game.play (deviate (G := game.finitelyRepeated T) late true τ) t) true = 0 :=
      Finset.sum_eq_zero fun t _ => rfl
    refine (congrArg (· / (T : ℝ)) h).trans_le ?_
    simpa using hε.le

/-- **It is not a uniform equilibrium.** In a game with `2 * k` rounds, player `false` can take the
prize in each round of the second half. -/
theorem not_isUniformEquilibrium_late (v : Bool → ℝ) : ¬ game.IsUniformEquilibrium late v := by
  intro h
  have hv : v false = 0 :=
    tendsto_nhds_unique (h false).1 (isLongRunEquilibrium_late false).1
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.1 ((h false).2 (1 / 4) (by norm_num))
  let k := T₀ + 1
  let τ : (game.finitelyRepeated (2 * k)).strategy false := fun t _ => decide (k ≤ t)
  have h₁ := hT₀ (2 * k) (by omega) τ
  have hτ (t : ℕ) : game.play (deviate (G := game.finitelyRepeated (2 * k)) late false τ) t false =
      decide (k ≤ t) :=
    (congrFun (FinitelyRepeated.play_deviate (S := game) (T := 2 * k) late false τ t) false).trans
      (deviate_self (G := game) _ _ _)
  have h₂ : ∑ t ∈ Finset.range (2 * k), (if k ≤ t then (1 : ℝ) else 0) ≤
      ∑ t ∈ Finset.range (2 * k), game.payoff
        (game.play (deviate (G := game.finitelyRepeated (2 * k)) late false τ) t) false := by
    refine Finset.sum_le_sum fun t ht => ?_
    rw [Finset.mem_range] at ht
    rcases payoff_deviate τ t with ⟨h, -⟩ | ⟨h, h'⟩
    · rw [h]
      split_ifs <;> norm_num
    · rw [h]
      split_ifs with hkt
      · obtain ⟨l, -, hl, hlt⟩ := h' ((hτ t).trans (decide_eq_true hkt))
        have hkl : k ≤ l := of_decide_eq_true ((hτ l).symm.trans hl)
        nlinarith
      · exact le_rfl
  have h₃ : ∑ t ∈ Finset.range (2 * k), (if k ≤ t then (1 : ℝ) else 0) = k := by
    rw [two_mul, Finset.sum_range_add, Finset.sum_eq_zero fun t ht => ?_]
    · simp
    · exact ite_eq_right (not_le.2 (Finset.mem_range.1 ht))
  have h₄ := (FinitelyRepeated.payoff_eq (S := game)
    (deviate (G := game.finitelyRepeated (2 * k)) late false τ) false).symm.trans_le h₁
  have hk : (0 : ℝ) < k := Nat.cast_pos.2 (Nat.succ_pos T₀)
  rw [hv, div_le_iff₀ (by positivity)] at h₄
  rw [h₃] at h₂
  push_cast at h₄
  linarith

/-- In the prisoners' dilemma without a known end, full cooperation is possible in a uniform
equilibrium.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Example 13.1. -/
theorem prisonersDilemma_cooperation {t r p s : ℝ} (hs : s < p) (hp : p < r) :
    ∃ σ, (PotentialPrisonersDilemma.game t r p s).IsUniformEquilibrium σ fun _ => r := by
  let : Finite (PotentialPrisonersDilemma.game t r p s).Profile :=
    inferInstanceAs (Finite (Bool → Bool))
  have hb := (PotentialPrisonersDilemma.game t r p s).boundedPayoff_of_finite
  refine exists_isUniformEquilibrium hb (subset_convexHull ℝ _ ⟨fun _ => false, ?_⟩) fun i => ?_
  · funext i
    cases i <;> simp [PotentialPrisonersDilemma.game, PotentialPrisonersDilemma.pairPayoff]
  · refine (pureMinmax_le (hb i) (fun _ => true) (b := p) fun b => ?_).trans hp.le
    change Bool at b
    cases i <;> cases b <;>
      simp [PotentialPrisonersDilemma.game, PotentialPrisonersDilemma.pairPayoff, hs.le]

end

end GameTheoryLib.Examples.LatePunishment
