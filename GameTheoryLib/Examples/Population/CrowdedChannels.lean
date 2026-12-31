module

public import GameTheoryLib.Population.CrowdedPlaces
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Crowded channels

Many users share some channels. A user of the channel `j` gets the rate `f j y` if the load of the
channel is `y`, and needs at least the rate `U`. With a lower rate, a user leaves with the
probability `(U - f j y) / (A * f j y)` and chooses a channel by chance.

First, let the users of a channel share a total rate `g j`, so `f j y = g j / y`. If `A` is large
enough, then all users have the rate `U` in the end.

But for each `A > 0`, there is a rate that falls so quickly with the load that too many users leave.
With two channels, the users can then go back and forth forever, although each channel has room for
half of them. So Proposition 175 of Lasaulce and Tembine (2011) needs one more assumption.
-/

namespace GameTheoryLib.Examples.CrowdedChannels

@[expose] public section

open CrowdedPlaces Filter Topology

/-- The number of users who leave a channel with the load `y`.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), §6.8,
Algorithm 2. -/
noncomputable def leaving {R : Type*} (f : R → ℝ → ℝ) (U A : ℝ) (j : R) (y : ℝ) : ℝ :=
  if f j y < U then y * ((U - f j y) / (A * f j y)) else 0

section Sharing

variable {R : Type*} {g : R → ℝ} {U A T : ℝ}

/-- **Fair sharing.** If the total rates are `g j`, then `g j / U` users have enough on the channel
`j`. The users are cautious if no load is higher than `A` times this limit. -/
theorem isCautious (hg : ∀ j, 0 < g j) (hU : 0 < U) (hA : 0 < A) (hT : ∀ j, T ≤ A * (g j / U)) :
    IsCautious (fun j => g j / U) T (1 / A) (leaving (fun j y => g j / y) U A) := by
  have key (j : R) (y : ℝ) (h₁ : g j / U ≤ y) :
      leaving (fun j y => g j / y) U A j y = y / (A * (g j / U)) * (y - g j / U) := by
    have hj := hg j
    have hy : 0 < y := (by positivity : 0 < g j / U).trans_le h₁
    rw [leaving]
    split_ifs with h
    · field_simp
    · have : g j / U = y := h₁.antisymm ((le_div_iff₀ hU).2 (by
        have := (le_div_iff₀ hy).1 (not_lt.1 h)
        linarith))
      rw [this]
      ring
  refine ⟨fun j y hy₀ hy => ?_, fun j y h₁ h₂ => ?_, fun j y h₁ h₂ => ?_⟩
  · rcases hy₀.eq_or_lt with rfl | hy₀
    · simp [leaving]
    · rw [leaving, ite_eq_right]
      rw [not_lt, le_div_iff₀ hy₀]
      have := (le_div_iff₀ hU).1 hy
      linarith
  · have hM : 0 < g j / U := div_pos (hg j) hU
    rw [key j y h₁]
    refine mul_le_mul_of_nonneg_right ?_ (sub_nonneg.2 h₁)
    rw [div_le_div_iff₀ hA (by positivity)]
    nlinarith
  · have hM : 0 < g j / U := div_pos (hg j) hU
    rw [key j y h₁]
    refine mul_le_of_le_one_left (sub_nonneg.2 h₁) ?_
    rw [div_le_one (by positivity)]
    exact h₂.trans (hT j)

/-- **All users have enough in the end**, if the channels have room for them. -/
theorem exists_tendsto [Fintype R] (hg : ∀ j, 0 < g j) (hU : 0 < U) (hA : 1 ≤ A)
    (hT : ∀ j, T ≤ A * (g j / U)) (hroom : T ≤ ∑ j, g j / U) {x : R → ℝ} (hx : ∀ j, 0 ≤ x j)
    (hxT : ∑ j, x j = T) : ∃ y : R → ℝ,
      Tendsto (fun t => (step (leaving (fun j y => g j / y) U A))^[t] x) atTop (𝓝 y) ∧
        (∀ j, 0 ≤ y j ∧ y j ≤ g j / U) ∧ ∑ j, y j = T := by
  have hA₀ : 0 < A := zero_lt_one.trans_le hA
  exact exists_tendsto_iterate (isCautious hg hU hA₀ hT) (one_div_pos.2 hA₀)
    ((div_le_one hA₀).2 hA) (fun j => (div_pos (hg j) hU).le) hx hxT hroom

end Sharing

section Cycle

variable {A : ℝ}

/-- A rate that falls quickly with the load. Half of the users have exactly the rate `1`. -/
noncomputable def steepRate (A y : ℝ) : ℝ := (1 + A / 2) ^ (7 - 14 * y)

/-- The rate is positive. -/
theorem steepRate_pos (hA : 0 < A) (y : ℝ) : 0 < steepRate A y :=
  Real.rpow_pos_of_pos (by positivity) _

/-- The rate falls with the load. -/
theorem strictAnti_steepRate (hA : 0 < A) : StrictAnti (steepRate A) := fun x y h =>
  Real.rpow_lt_rpow_of_exponent_lt (by linarith) (by linarith)

/-- A channel has room for half of the users. -/
theorem one_le_steepRate_iff (hA : 0 < A) {y : ℝ} : 1 ≤ steepRate A y ↔ y ≤ 1 / 2 := by
  have h : steepRate A (1 / 2) = 1 := by norm_num [steepRate]
  conv_lhs => rw [← h]
  exact (strictAnti_steepRate hA).le_iff_ge

/-- The loads `4 / 7` and `3 / 7`. The first one is on the channel `b`. -/
noncomputable def loads (b : Bool) : Bool → ℝ := fun j => if j = b then 4 / 7 else 3 / 7

/-- In one step, the two channels change their roles. -/
theorem step_loads (hA : 0 < A) (b : Bool) :
    step (leaving (fun _ => steepRate A) 1 A) (loads b) = loads !b := by
  have h₁ : steepRate A (4 / 7) = (1 + A / 2)⁻¹ := by
    rw [steepRate, ← Real.rpow_neg_one]
    norm_num
  have h₂ : leaving (fun _ : Bool => steepRate A) 1 A b (4 / 7) = 2 / 7 := by
    have h : steepRate A (4 / 7) < 1 := by
      rw [← not_le, one_le_steepRate_iff hA]
      norm_num
    rw [leaving, ite_eq_left h, h₁]
    field_simp
    ring
  have h₃ : leaving (fun _ : Bool => steepRate A) 1 A (!b) (3 / 7) = 0 := by
    rw [leaving, ite_eq_right]
    rw [not_lt, one_le_steepRate_iff hA]
    norm_num
  have hw (j : Bool) : leaving (fun _ : Bool => steepRate A) 1 A j (loads b j) =
      if j = b then 2 / 7 else 0 := by
    rcases eq_or_ne j b with rfl | hj
    · rw [loads, ite_eq_left rfl, h₂, ite_eq_left rfl]
    · obtain rfl : j = !b := Bool.eq_not.2 hj
      rw [loads, ite_eq_right hj, h₃, ite_eq_right hj]
  funext j
  simp only [step, hw, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Fintype.card_bool]
  rcases eq_or_ne j b with rfl | hj
  · norm_num [loads]
  · obtain rfl : j = !b := Bool.eq_not.2 hj
    norm_num [loads]

/-- **The users go back and forth forever.** At each time, `1 / 14` of the users are over the
limit. -/
theorem excess_iterate (hA : 0 < A) (t : ℕ) :
    excess (fun _ => 1 / 2) ((step (leaving (fun _ => steepRate A) 1 A))^[t] (loads true)) =
      1 / 14 := by
  have h (t : ℕ) : ∃ b, (step (leaving (fun _ => steepRate A) 1 A))^[t] (loads true) = loads b := by
    induction t with
    | zero => exact ⟨true, rfl⟩
    | succ t ih =>
      obtain ⟨b, hb⟩ := ih
      exact ⟨!b, by rw [Function.iterate_succ_apply', hb, step_loads hA]⟩
  obtain ⟨b, hb⟩ := h t
  rw [hb, excess, Fintype.sum_bool]
  cases b <;> norm_num [loads]

end Cycle

end

end GameTheoryLib.Examples.CrowdedChannels
