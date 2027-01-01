module

public import GameTheoryLib.Coalitional.Bargaining.Directional
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Waiting for a job offer

Two partners bargain about their business. The first one may get a job offer tomorrow. Without an
agreement, the payoffs are then `(1, 0)` with the offer and `(0, 0)` without it. Both cases are
equally likely. Do the partners agree today, or does one of them want to wait for the answer?

* With equal gains, nobody wants to wait (`isDisagreementConcave_equalGains`).
* With the Nash solution, the first partner wants to wait. An agreement today gives `1`, and waiting
  gives `9 / 8` on average (`nash_wait`, `not_isDisagreementConcave_nash`).
-/

namespace GameTheoryLib.Examples.JobOffer

open Bargaining Set

public section

/-- The payoffs that the partners can reach together. -/
@[expose] def business : Set (Fin 2 → ℝ) := {x | x 0 + 2 * x 1 ≤ 3 ∧ 2 * x 0 + x 1 ≤ 3}

private theorem mem_interior {x : Fin 2 → ℝ} (h₁ : x 0 + 2 * x 1 < 3) (h₂ : 2 * x 0 + x 1 < 3) :
    x ∈ interior business := by
  refine _root_.mem_interior.2 ⟨{x | x 0 + 2 * x 1 < 3 ∧ 2 * x 0 + x 1 < 3},
    fun y hy => ⟨hy.1.le, hy.2.le⟩, ?_, h₁, h₂⟩
  have h₁ : IsOpen {x : Fin 2 → ℝ | x 0 + 2 * x 1 < 3} :=
    isOpen_lt (by fun_prop) continuous_const
  have h₂ : IsOpen {x : Fin 2 → ℝ | 2 * x 0 + x 1 < 3} :=
    isOpen_lt (by fun_prop) continuous_const
  exact h₁.inter h₂

theorem isFeasibleSet_business : IsFeasibleSet business where
  isClosed := by
    have h₁ : IsClosed {x : Fin 2 → ℝ | x 0 + 2 * x 1 ≤ 3} :=
      isClosed_le (by fun_prop) continuous_const
    have h₂ : IsClosed {x : Fin 2 → ℝ | 2 * x 0 + x 1 ≤ 3} :=
      isClosed_le (by fun_prop) continuous_const
    exact h₁.inter h₂
  convex := by
    rintro x ⟨hx₁, hx₂⟩ y ⟨hy₁, hy₂⟩ a b ha hb hab
    constructor <;> simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;> nlinarith
  nonempty := ⟨0, by simp [business]⟩
  ne_univ h := by
    have : (fun _ => 2 : Fin 2 → ℝ) ∈ business := h ▸ mem_univ _
    have := this.1
    norm_num at this
  mem_interior := by
    rintro x ⟨hx₁, hx₂⟩ y hle hne
    have h₀ := hle 0
    have h₁ := hle 1
    have : y 0 < x 0 ∨ y 1 < x 1 := by
      by_contra! h
      exact hne (funext fun i => by
        fin_cases i
        · exact h₀.antisymm h.1
        · exact h₁.antisymm h.2)
    exact mem_interior (by rcases this with h | h <;> linarith)
      (by rcases this with h | h <;> linarith)

/-- **Equal gains.** Nobody wants to wait. -/
theorem isDisagreementConcave_equalGains :
    IsDisagreementConcave business (directional business 1) :=
  isFeasibleSet_business.isDisagreementConcave_directional zero_le_one one_ne_zero

/-- The solution `f` maximizes the product of the gains. -/
@[expose] def IsNashRule (f : (Fin 2 → ℝ) → Fin 2 → ℝ) : Prop :=
  ∀ d ∈ interior business, f d ∈ business ∧ d ≤ f d ∧
    ∀ y ∈ business, d ≤ y → (y 0 - d 0) * (y 1 - d 1) ≤ (f d 0 - d 0) * (f d 1 - d 1)

variable {f : (Fin 2 → ℝ) → Fin 2 → ℝ}

/-- The Nash solution without the job offer, with the offer, and with the expected disagreement
point. -/
theorem nash_values (hf : IsNashRule f) :
    f 0 = ![1, 1] ∧ f ![1, 0] = ![5 / 4, 1 / 2] ∧ f ![1 / 2, 0] = ![1, 1] := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨⟨h₁, h₂⟩, hle, h⟩ := hf 0 (mem_interior (by simp) (by simp))
    have h := h ![1, 1] (by constructor <;> norm_num)
      (fun i => by fin_cases i <;> simp)
    simp at h
    have a₀ : 0 ≤ f 0 0 := hle 0
    have a₁ : 0 ≤ f 0 1 := hle 1
    have h₃ : f 0 0 = f 0 1 := by
      refine sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 ((sq_nonneg _).antisymm' ?_))
      nlinarith
    have h₄ : f 0 0 = 1 := by nlinarith
    funext i
    fin_cases i
    · exact h₄
    · exact h₃ ▸ h₄
  · obtain ⟨⟨h₁, h₂⟩, hle, h⟩ := hf ![1, 0] (mem_interior (by simp) (by norm_num))
    have h := h ![5 / 4, 1 / 2] (by constructor <;> norm_num)
      (fun i => by fin_cases i <;> norm_num)
    have a₀ : 1 ≤ f ![1, 0] 0 := hle 0
    have a₁ : 0 ≤ f ![1, 0] 1 := hle 1
    norm_num at h
    have h₃ : f ![1, 0] 1 = 2 * (f ![1, 0] 0 - 1) := by
      nlinarith [sq_nonneg (f ![1, 0] 1 - 2 * (f ![1, 0] 0 - 1))]
    have h₄ : f ![1, 0] 0 = 5 / 4 := by nlinarith
    funext i
    fin_cases i
    · exact h₄
    · exact h₃.trans (by rw [h₄]; norm_num)
  · obtain ⟨⟨h₁, h₂⟩, hle, h⟩ := hf ![1 / 2, 0] (mem_interior (by norm_num) (by norm_num))
    have h := h ![1, 1] (by constructor <;> norm_num)
      (fun i => by fin_cases i <;> norm_num)
    have a₀ : 1 / 2 ≤ f ![1 / 2, 0] 0 := hle 0
    have a₁ : 0 ≤ f ![1 / 2, 0] 1 := hle 1
    norm_num at h h₁ h₂ a₀ a₁ ⊢
    generalize f ![1 / 2, 0] = g at *
    have h₃ : g 1 = 2 * (g 0 - 1 / 2) := by
      nlinarith [sq_nonneg (g 1 - 2 * (g 0 - 1 / 2))]
    have h₄ : g 0 = 1 := by nlinarith
    funext i
    fin_cases i
    · exact h₄
    · exact h₃.trans (by rw [h₄]; norm_num)

/-- **The first partner wants to wait.** With the Nash solution, waiting is better on average. -/
theorem nash_wait (hf : IsNashRule f) :
    f ![1 / 2, 0] 0 < 1 / 2 * f 0 0 + 1 / 2 * f ![1, 0] 0 := by
  obtain ⟨h₁, h₂, h₃⟩ := nash_values hf
  rw [h₁, h₂, h₃]
  norm_num

/-- The Nash solution is not concave in the disagreement point. -/
theorem not_isDisagreementConcave_nash (hf : IsNashRule f) :
    ¬ IsDisagreementConcave business f := by
  intro h
  have h := (h 0).2 (mem_interior (x := 0) (by simp) (by simp))
    (mem_interior (x := ![1, 0]) (by simp) (by norm_num))
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  have heq : (1 / 2 : ℝ) • (0 : Fin 2 → ℝ) + (1 / 2 : ℝ) • ![1, 0] = ![1 / 2, 0] := by
    funext i
    fin_cases i <;> simp
  simp only [heq, smul_eq_mul] at h
  exact (nash_wait hf).not_ge h

end

end GameTheoryLib.Examples.JobOffer
