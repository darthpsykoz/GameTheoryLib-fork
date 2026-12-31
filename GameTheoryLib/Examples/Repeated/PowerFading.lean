module

public import GameTheoryLib.Examples.Repeated.PowerForgiveness
public import GameTheoryLib.Repeated.Discounted.ChangingStakes

import GameTheoryLib.Examples.ExtensiveForm.PowerHierarchyOutage
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Power control with changing channels

This continues `PowerCooperation`. Now the channel gains can change from round to round. A user with
a good channel wins more in this round. So the users play the same game again and again, but the
stakes change.

To see this, describe the action of a user by its *received* power, which is the channel gain times
the power. Each user knows its own gain, so it can choose this number. Then the payoff is the gain
times the payoff for the gain `1` (`efficiency_div_gains`).

As before, the users agree on the ratio `γ`. If the total power at the receiver is ever different
from the agreement, then they use the ratio `β` of the equilibrium of one round for all time. The
temptation is largest if the own channel is very good now and very bad later.

- `forall_isSubgamePerfectWith_grimPlan_iff`: the exact condition for this plan to be a
  subgame-perfect equilibrium for all channels with gains between `m i` and `M i`.
- `isSubgamePerfectWith_grimPlan_of_le`: the condition of the book is sufficient.
- `strong_channels`: an example with numbers. The gains can change by the factor `10`, but not by
  the factor `15`. The condition of the book is false here already for the factor `2`
  (`book_bound_lt`).

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), §7.6.2.
-/

namespace GameTheoryLib.Examples.PowerControl

public section

open Finset Function RepeatedGame
open scoped NNReal

variable {N : Type*} [Fintype N] [DecidableEq N] {s : ℝ≥0} {R : N → ℝ} {f : ℝ → ℝ} {β : ℝ≥0}
  {γ δ : ℝ} {m M : N → ℝ}

/-- Let `a j` be the received power of each user `j`. Then user `i` has the payoff for the gains
`1`, times its own gain.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), equation
(7.31). -/
theorem efficiency_div_gains {h : N → ℝ≥0} (hh : ∀ i, 0 < h i) (a : N → ℝ≥0) (i : N) :
    efficiency h s R f (fun j => a j / h j) i =
      h i * efficiency (fun _ => 1) s R f a i := by
  have hc (j : N) : h j * (a j / h j) = a j := mul_div_cancel₀ _ (hh j).ne'
  have hI : interference h s (fun j => a j / h j) i = interference (fun _ => 1) s a i := by
    simp only [interference, hc, one_mul]
  have hr : (h i : ℝ) * ((a i / h i : ℝ≥0) : ℝ) = a i := by exact_mod_cast hc i
  rw [efficiency, efficiency, hI, hr, NNReal.coe_div, NNReal.coe_one, one_mul,
    div_div_eq_mul_div]
  ring

/-- The payoff in the repeated game if the gains in round `t` are `h t`. The path `x` has the
received powers of all users. The payoff is the one of a repeated game with the stakes `h`. -/
theorem discountedAverage_efficiency {h : ℕ → N → ℝ≥0} (hh : ∀ t i, 0 < h t i) (h₀ : 0 ≤ δ)
    (h₁ : δ < 1) (x : ℕ → N → ℝ≥0) (i : N) :
    MathlibExtras.discountedAverage δ
        (fun t => efficiency (h t) s R f (fun j => x t j / h t j) i) =
      (repeatedPowerGame (fun _ => 1) s R f h₀ h₁).stakesPayoff (fun t i => h t i) x i := by
  simp only [efficiency_div_gains (hh _)]
  rfl

private theorem isGrim_grimPlan (h₀ : 0 ≤ δ) (h₁ : δ < 1) :
    (grimPlan (fun _ : N => 1) s R f h₀ h₁ β γ).IsGrim (equalPowers (fun _ => 1) s γ)
      (equalPowers (fun _ => 1) s β) where
  output_true := rfl
  output_false := rfl
  step_self := (Bool.true_and _).trans (decide_eq_true rfl)
  step_update i x hx := (Bool.true_and _).trans
    (decide_eq_false (mt (signal_update_eq_iff (s := s) (fun _ => one_pos) _ i x).1 hx))
  step_false _ := rfl

/-- The best payoff of one round against the agreement. -/
private theorem deviation_le [Nonempty N] (hs : 0 < s) (hR : ∀ i, 0 < R i) (hf : IsPeak f β)
    (hγ : IsTarget f ((Fintype.card N : ℝ) - 1) γ) (i : N) :
    (∀ a, efficiency (fun _ => 1) s R f (update (equalPowers (fun _ => 1) s γ) i a) i ≤
      R i / s * (f β / β * (1 - ((Fintype.card N : ℝ) - 1) * γ))) ∧
    ∃ a, efficiency (fun _ => 1) s R f (update (equalPowers (fun _ => 1) s γ) i a) i =
      R i / s * (f β / β * (1 - ((Fintype.card N : ℝ) - 1) * γ)) := by
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have hd : 0 < 1 - ((Fintype.card N : ℝ) - 1) * γ := by linarith [hγ.mul_lt_one]
  have hβ := hf.pos
  have he (a : ℝ≥0) := efficiency_update_equalPowers (R := R) (f := f) (h := fun _ : N => 1)
    (fun _ => one_pos) hs hγ.pos.le hγ.mul_lt_one i a
  simp only [NNReal.coe_one, mul_one, one_mul] at he
  constructor
  · intro a
    obtain ⟨z, hz, -, h⟩ := he a
    rw [h]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ hd.le)
      (div_pos (hR i) hs').le
    rcases le_or_gt z β with hle | hlt
    · exact hf.strictMonoOn.monotoneOn ⟨hz, hle⟩ ⟨hβ.le, le_rfl⟩ hle
    · exact (hf.lt_of_gt _ hlt).le
  · refine ⟨Real.toNNReal (β * s / (1 - ((Fintype.card N : ℝ) - 1) * γ)), ?_⟩
    obtain ⟨z, -, hz, h⟩ := he (Real.toNNReal (β * s / (1 - ((Fintype.card N : ℝ) - 1) * γ)))
    rw [Real.coe_toNNReal _ (by positivity), div_mul_cancel₀ _ hd.ne',
      mul_div_cancel_right₀ _ hs'.ne'] at hz
    rw [h, hz]

/-- **When is the agreement stable for all channels?** Let the gain of user `i` stay between `m i`
and `M i`. The grim plan is a subgame-perfect equilibrium for all such channels if and only if, for
each user, the gain of a deviation with the best channel is not worth the loss with the worst
channel. The strategies are plans for the received powers. The users may know the whole future of
the channels.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), Theorem 186,
which has a stronger condition. -/
theorem forall_isSubgamePerfectWith_grimPlan_iff [Nonempty N] (hs : 0 < s) (hR : ∀ i, 0 < R i)
    (hf : IsPeak f β) (hf0 : ∀ x, 0 ≤ f x) (hβ1 : ((Fintype.card N : ℝ) - 1) * β < 1)
    (hγ : IsTarget f ((Fintype.card N : ℝ) - 1) γ) (h₀ : 0 ≤ δ) (h₁ : δ < 1)
    (hm : ∀ i, 0 ≤ m i) (hmM : ∀ i, m i ≤ M i) :
    (∀ h : ℕ → N → ℝ, (∀ t i, m i ≤ h t i ∧ h t i ≤ M i) →
        (repeatedPowerGame (fun _ => 1) s R f h₀ h₁).IsSubgamePerfectWith h
          ((grimPlan (fun _ => 1) s R f h₀ h₁ β γ).profile true)) ↔
      ∀ i, (1 - δ) * (M i * (f β / β * (1 - ((Fintype.card N : ℝ) - 1) * γ) -
          loadedEfficiency f ((Fintype.card N : ℝ) - 1) γ)) ≤
        δ * (m i * (loadedEfficiency f ((Fintype.card N : ℝ) - 1) γ -
          loadedEfficiency f ((Fintype.card N : ℝ) - 1) β)) := by
  have hone (i : N) : (0 : ℝ≥0) < (fun _ : N => 1) i := one_pos
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have hβ := hf.pos
  have hNash : (game (fun _ => 1) s R f).IsNashEquilibrium (equalPowers (fun _ => 1) s β) :=
    (isNashEquilibrium_iff hone hs hR hf hβ1 _).2 fun i => by
      rw [mul_equalPowers hone hβ.le hβ1 i, mul_comm (s : ℝ)]
  have vt (i : N) : (game (fun _ => 1) s R f).payoff (equalPowers (fun _ => 1) s γ) i =
      R i / s * loadedEfficiency f ((Fintype.card N : ℝ) - 1) γ := by
    have := efficiency_equalPowers (R := R) (f := f) hone hs hγ.pos.le hγ.mul_lt_one i
    rw [NNReal.coe_one, mul_one] at this
    exact this
  have vf (i : N) : (game (fun _ => 1) s R f).payoff (equalPowers (fun _ => 1) s β) i =
      R i / s * loadedEfficiency f ((Fintype.card N : ℝ) - 1) β := by
    have := efficiency_equalPowers (R := R) (f := f) hone hs hβ.le hβ1 i
    rw [NNReal.coe_one, mul_one] at this
    exact this
  have hle : loadedEfficiency f ((Fintype.card N : ℝ) - 1) β ≤
      loadedEfficiency f ((Fintype.card N : ℝ) - 1) γ := by
    rcases eq_or_ne (β : ℝ) γ with h | h
    · rw [h]
    · exact (hγ.lt_of_ne β hβ.le hβ1 h).le
  have hc (i : N) : 0 < R i / s := div_pos (hR i) hs'
  rw [forall_isSubgamePerfectWith_iff (isGrim_grimPlan h₀ h₁)
    (boundedPayoff_game hone hs hR hf hf0) hNash (fun i => ?_) hm hmM]
  · refine forall_congr' fun i => ?_
    obtain ⟨hdev, x, hx⟩ := deviation_le hs hR hf hγ i
    change (∀ a : ℝ≥0, (1 - δ) * (M i *
      (efficiency (fun _ => 1) s R f (update (equalPowers (fun _ => 1) s γ) i a) i -
        (game (fun _ => 1) s R f).payoff (equalPowers (fun _ => 1) s γ) i)) ≤
      δ * (m i * ((game (fun _ => 1) s R f).payoff (equalPowers (fun _ => 1) s γ) i -
        (game (fun _ => 1) s R f).payoff (equalPowers (fun _ => 1) s β) i))) ↔ _
    rw [vt, vf]
    constructor
    · intro h
      have := h x
      rw [hx] at this
      refine le_of_mul_le_mul_left ?_ (hc i)
      linear_combination this
    · intro h a
      have h₂ := mul_le_mul_of_nonneg_left h (hc i).le
      have h₃ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hdev a)
        ((hm i).trans (hmM i))) (sub_nonneg.2 h₁.le)
      linarith
  · change (game (fun _ => 1) s R f).payoff (equalPowers (fun _ => 1) s β) i ≤
      (game (fun _ => 1) s R f).payoff (equalPowers (fun _ => 1) s γ) i
    rw [vt, vf]
    exact mul_le_mul_of_nonneg_left hle (hc i).le

/-- **The condition of the book.** Let `D` be the loss of a round with punishment. If the
probability to stop is at most the bound (7.32) of the book for each user, then the grim plan is a
subgame-perfect equilibrium for all channels with gains between `m i` and `M i`.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011),
Theorem 186. -/
theorem isSubgamePerfectWith_grimPlan_of_le [Nontrivial N] (hs : 0 < s) (hR : ∀ i, 0 < R i)
    (hf : IsPeak f β) (hf0 : ∀ x, 0 ≤ f x) (hβ1 : ((Fintype.card N : ℝ) - 1) * β < 1)
    (hγ : IsTarget f ((Fintype.card N : ℝ) - 1) γ) (h₀ : 0 ≤ δ) (h₁ : δ < 1)
    (hm : ∀ i, 0 < m i) (hmM : ∀ i, m i ≤ M i) {D : ℝ}
    (hD : D = loadedEfficiency f ((Fintype.card N : ℝ) - 1) γ -
      loadedEfficiency f ((Fintype.card N : ℝ) - 1) β)
    (hδ : ∀ i, 1 - δ ≤ D / (D + M i / m i * (((Fintype.card N : ℝ) - 1) * f β - D)))
    {h : ℕ → N → ℝ} (hh : ∀ t i, m i ≤ h t i ∧ h t i ≤ M i) :
    (repeatedPowerGame (fun _ => 1) s R f h₀ h₁).IsSubgamePerfectWith h
      ((grimPlan (fun _ => 1) s R f h₀ h₁ β γ).profile true) := by
  refine (forall_isSubgamePerfectWith_grimPlan_iff hs hR hf hf0 hβ1 hγ h₀ h₁
    (fun i => (hm i).le) hmM).2 (fun i => ?_) h hh
  have hβ := hf.pos
  have hγ0 := hγ.pos
  have hK : (0 : ℝ) < (Fintype.card N : ℝ) - 1 := by
    have : (1 : ℝ) < Fintype.card N := by exact_mod_cast Fintype.one_lt_card
    linarith
  have hfβ : 0 < f β / β := by simpa [loadedEfficiency] using hf.isTarget.value_pos
  have hv (x : ℝ) : loadedEfficiency f ((Fintype.card N : ℝ) - 1) x =
      f x / x * (1 - ((Fintype.card N : ℝ) - 1) * x) := by
    rw [loadedEfficiency]
    ring
  have hle : f γ / γ ≤ f β / β := by
    rcases le_or_gt γ β with h | h
    · exact hf.strictMonoOn.monotoneOn ⟨hγ0.le, h⟩ ⟨hβ.le, le_rfl⟩ h
    · exact (hf.lt_of_gt _ h).le
  have hd : 0 < 1 - ((Fintype.card N : ℝ) - 1) * γ := by linarith [hγ.mul_lt_one]
  -- The gain of a deviation is at most the number of the book.
  have hgain : f β / β * (1 - ((Fintype.card N : ℝ) - 1) * γ) -
      loadedEfficiency f ((Fintype.card N : ℝ) - 1) γ ≤ ((Fintype.card N : ℝ) - 1) * f β - D := by
    have h₂ : f β / β * (1 - ((Fintype.card N : ℝ) - 1) * γ) -
        loadedEfficiency f ((Fintype.card N : ℝ) - 1) β =
          ((Fintype.card N : ℝ) - 1) * f β - ((Fintype.card N : ℝ) - 1) * γ * (f β / β) := by
      rw [hv]
      field_simp
      ring
    have h₃ : 0 < ((Fintype.card N : ℝ) - 1) * γ * (f β / β) := by positivity
    linarith
  have hgain₀ : 0 ≤ f β / β * (1 - ((Fintype.card N : ℝ) - 1) * γ) -
      loadedEfficiency f ((Fintype.card N : ℝ) - 1) γ := by
    rw [hv, ← sub_mul]
    exact mul_nonneg (sub_nonneg.2 hle) hd.le
  have hD₀ : 0 ≤ D := by
    rw [hD, sub_nonneg]
    rcases eq_or_ne (β : ℝ) γ with h | h
    · rw [h]
    · exact (hγ.lt_of_ne β hβ.le hβ1 h).le
  rw [← hD]
  generalize f β / β * (1 - ((Fintype.card N : ℝ) - 1) * γ) -
    loadedEfficiency f ((Fintype.card N : ℝ) - 1) γ = g at *
  generalize ((Fintype.card N : ℝ) - 1) * f β - D = b at *
  have hmi := hm i
  have hMi := hmi.trans_le (hmM i)
  have hpos : 0 < D + M i / m i * b := by
    by_contra! hneg
    have h₄ := (hδ i).trans (div_nonpos_of_nonneg_of_nonpos hD₀ hneg)
    linarith
  have h₂ := (le_div_iff₀ hpos).1 (hδ i)
  have h₃ : (1 - δ) * (M i * b) ≤ δ * (m i * D) := by
    have h₄ : m i * ((1 - δ) * (D + M i / m i * b)) = (1 - δ) * (m i * D + M i * b) := by
      field_simp
    have h₅ := mul_le_mul_of_nonneg_left h₂ hmi.le
    rw [h₄] at h₅
    linarith
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hgain hMi.le)
    (sub_nonneg.2 h₁.le)).trans h₃

private theorem exp_quarter_lt : Real.exp (-(1 / 4)) < (0.781 : ℝ) := by
  have h2 : Real.exp (1 / 4) = Real.exp (1 / 64) ^ 16 := by
    rw [← Real.exp_nat_mul]
    norm_num
  have h3 : (1.281 : ℝ) < Real.exp (1 / 4) := by
    rw [h2]
    exact lt_of_lt_of_le (by norm_num) (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 65 / 64)
      (by linarith [Real.add_one_le_exp (1 / 64)]) 16)
  have h4 : Real.exp (-(1 / 4)) * Real.exp (1 / 4) = 1 := by
    rw [← Real.exp_add]
    norm_num
  nlinarith [Real.exp_pos (-(1 / 4))]

/-- In the example with numbers, let the gains change by the factor `2`. Then the bound (7.32) of
the book for the probability to stop is less than `1 / 10`. -/
theorem book_bound_lt {D : ℝ}
    (hD : D = loadedEfficiency quarterRate 1 (1 / 5) - loadedEfficiency quarterRate 1 (1 / 4)) :
    D / (D + 2 / 1 * (1 * quarterRate (1 / 4) - D)) < 1 / 10 := by
  have e1 : quarterRate (1 / 4) = Real.exp (-1) := by norm_num [quarterRate]
  have e2 : quarterRate (1 / 5) = Real.exp (-1) * Real.exp (-(1 / 4)) := by
    rw [← Real.exp_add]
    norm_num [quarterRate]
  have hpos := Real.exp_pos (-1)
  have hup := mul_lt_mul_of_pos_left exp_quarter_lt hpos
  have h : D = Real.exp (-1) * (4 * Real.exp (-(1 / 4)) - 3) := by
    rw [hD, loadedEfficiency, loadedEfficiency, e1, e2]
    ring
  rw [e1, div_lt_iff₀] <;> linarith

/-- **Numbers.** There are two users with the success rate `exp (-1 / (4 * x))`, and the game stops
after each round with the probability `1 / 10`. If all gains are between `1` and `10`, then the
users keep the agreement for all channels. If the gains can be between `1` and `15`, then there
are channels for which a user gains by a change. -/
theorem strong_channels (h₀ : (0 : ℝ) ≤ 9 / 10) (h₁ : (9 / 10 : ℝ) < 1) :
    (∀ h : ℕ → Fin 2 → ℝ, (∀ t i, 1 ≤ h t i ∧ h t i ≤ 10) →
      (repeatedPowerGame (fun _ => 1) 1 (fun _ => 1) quarterRate h₀ h₁).IsSubgamePerfectWith h
        ((grimPlan (fun _ => 1) 1 (fun _ => 1) quarterRate h₀ h₁ (1 / 4) (1 / 5)).profile true)) ∧
    ¬ ∀ h : ℕ → Fin 2 → ℝ, (∀ t i, 1 ≤ h t i ∧ h t i ≤ 15) →
      (repeatedPowerGame (fun _ => 1) 1 (fun _ => 1) quarterRate h₀ h₁).IsSubgamePerfectWith h
        ((grimPlan (fun _ => 1) 1 (fun _ => 1) quarterRate h₀ h₁ (1 / 4) (1 / 5)).profile
          true) := by
  have hf : IsPeak quarterRate ((1 / 4 : ℝ≥0) : ℝ) := by
    rw [show ((1 / 4 : ℝ≥0) : ℝ) = 1 / 4 by norm_num]
    exact isPeak_exp (c := 1 / 4) (by norm_num)
  have hγ : IsTarget quarterRate ((Fintype.card (Fin 2) : ℝ) - 1) (1 / 5) := by
    have := isTarget_exp (c := 1 / 4) (b := 1) (by norm_num) (by norm_num)
    norm_num at this
    convert this using 1
    · ext x
      norm_num [quarterRate]
    · norm_num
  have e1 : quarterRate (1 / 4) = Real.exp (-1) := by norm_num [quarterRate]
  have e2 : quarterRate (1 / 5) = Real.exp (-1) * Real.exp (-(1 / 4)) := by
    rw [← Real.exp_add]
    norm_num [quarterRate]
  have hpos := Real.exp_pos (-1)
  have hlow : (0.777 : ℝ) < Real.exp (-(1 / 4)) := by
    have h2 : Real.exp (-(1 / 4)) = Real.exp (-(1 / 64)) ^ 16 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [h2]
    exact lt_of_lt_of_le (by norm_num) (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 63 / 64)
      (by linarith [Real.add_one_le_exp (-(1 / 64))]) 16)
  have hup := exp_quarter_lt
  have key {c : ℝ} (hc : 1 ≤ c) := forall_isSubgamePerfectWith_grimPlan_iff (N := Fin 2) (s := 1)
    (R := fun _ => 1) (m := fun _ => 1) (M := fun _ => c) one_pos (fun _ => one_pos) hf
    (fun x => (Real.exp_pos _).le) (by norm_num) hγ h₀ h₁ (fun _ => zero_le_one) fun _ => hc
  have hβ : ((1 / 4 : ℝ≥0) : ℝ) = 1 / 4 := by norm_num
  simp only [hβ, loadedEfficiency, Fintype.card_fin, e1, e2] at key
  constructor
  · refine (key (c := 10) (by norm_num)).2 fun _ => ?_
    norm_num
    nlinarith
  · rw [key (c := 15) (by norm_num)]
    intro h
    have := h 0
    norm_num at this
    nlinarith

end

end GameTheoryLib.Examples.PowerControl
