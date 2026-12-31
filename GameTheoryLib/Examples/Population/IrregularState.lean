module

public import GameTheoryLib.Population.Essential

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A stable state that a small change destroys

Two agents meet at random and use one of three actions. The action `0` always earns `0`. The state
where all agents use it resists all mutants (`resistsMutants_single`). But the other two actions are
also best replies to it, so the state is not regular (`not_isRegular`).

Now let the action `2` earn a little more against the action `0`, by a number `ε > 0`. Then *no*
state resists all mutants (`not_resistsMutants`), for each `ε`. So the word "regular" is necessary
in `PopulationGame.ResistsMutants.eventually_exists_resistsMutants`.

Reference: Hammerstein & Selten, *Game Theory and Evolutionary Biology*, Handbook of Game Theory 2
(1994), ch. 28, §3.4, says that there are examples in the literature. This one is our own.
-/

namespace GameTheoryLib.Examples.IrregularState

public section

open Convexity MathlibExtras PopulationGame

/-- The payoffs of the row against the column. The number `ε` is the change. -/
@[expose] def payoff (ε : ℝ) : Fin 3 → Fin 3 → ℝ :=
  ![![0, 0, 0], ![0, -1, 1], ![ε, -4, -1]]

variable {ε : ℝ} {x : StdSimplex ℝ (Fin 3)}

private theorem payoff_eq (ε : ℝ) (x : StdSimplex ℝ (Fin 3)) :
    (matching (payoff ε)).payoff x 0 = 0 ∧
      (matching (payoff ε)).payoff x 1 = x.weights 2 - x.weights 1 ∧
      (matching (payoff ε)).payoff x 2 = ε * x.weights 0 - 4 * x.weights 1 - x.weights 2 := by
  simp only [matching, iConvexComb_eq_univ_sum, Fin.sum_univ_three]
  refine ⟨?_, ?_, ?_⟩ <;> simp [payoff] <;> ring

private theorem groupPayoff_eq (y : StdSimplex ℝ (Fin 3)) :
    (matching (payoff ε)).groupPayoff y x = y.weights 1 * (x.weights 2 - x.weights 1) +
      y.weights 2 * (ε * x.weights 0 - 4 * x.weights 1 - x.weights 2) := by
  obtain ⟨h₀, h₁, h₂⟩ := payoff_eq ε x
  rw [groupPayoff_eq_sum, Fin.sum_univ_three, h₀, h₁, h₂]
  ring

/-- Without the change, the state where all use the action `0` resists all mutants. -/
theorem resistsMutants_single : (matching (payoff 0)).ResistsMutants (.single 0) := by
  refine resistsMutants_matching_iff.2 ⟨fun y => ?_, fun y hy _ => ?_⟩
  · rw [groupPayoff_eq, groupPayoff_eq]
    simp
  · rw [groupPayoff_eq, groupPayoff_eq]
    have h₁ := y.weights_nonneg 1
    have h₂ := y.weights_nonneg 2
    have hs := y.total_of_fintype
    rw [Fin.sum_univ_three] at hs
    have hpos : 0 < y.weights 1 + y.weights 2 := by
      by_contra! h
      refine hy (StdSimplex.weights_inj.1 (Finsupp.ext fun a => ?_))
      have e₁ : y.weights 1 = 0 := by linarith
      have e₂ : y.weights 2 = 0 := by linarith
      have e₀ : y.weights 0 = 1 := by linarith
      fin_cases a <;> simp [e₀, e₁, e₂]
    simp
    nlinarith [mul_nonneg h₁ h₂, mul_pos hpos hpos]

/-- This state does not use all best replies, so it is not regular. -/
theorem not_isRegular : ¬IsRegular (payoff 0) (.single 0) := by
  intro h
  refine h 1 ?_ (by simp)
  rw [(payoff_eq 0 _).2.1, groupPayoff_eq]
  simp

/-- **A small change destroys the state.** For each `ε > 0`, no state resists all mutants. -/
theorem not_resistsMutants (hε : 0 < ε) (x : StdSimplex ℝ (Fin 3)) :
    ¬(matching (payoff ε)).ResistsMutants x := by
  intro h
  have hN := (resistsMutants_matching_iff.1 h).1
  have hle := isNashEquilibrium_iff_forall_payoff_le.1 hN
  obtain ⟨p₀, p₁, p₂⟩ := payoff_eq ε x
  have l₀ := hle 0
  have l₁ := hle 1
  have l₂ := hle 2
  have e₀ := fun h => hN.payoff_eq (a := 0) (Finsupp.mem_support_iff.2 h)
  have e₁ := fun h => hN.payoff_eq (a := 1) (Finsupp.mem_support_iff.2 h)
  have e₂ := fun h => hN.payoff_eq (a := 2) (Finsupp.mem_support_iff.2 h)
  rw [p₀] at l₀ e₀
  rw [p₁] at l₁ e₁
  rw [p₂] at l₂ e₂
  set V := (matching (payoff ε)).groupPayoff x x
  have n₀ := x.weights_nonneg 0
  have n₁ := x.weights_nonneg 1
  have n₂ := x.weights_nonneg 2
  have hs := x.total_of_fintype
  rw [Fin.sum_univ_three] at hs
  -- The actions `1` and `2` are in use.
  have u₁ : x.weights 1 ≠ 0 := by
    intro h₁
    by_cases h₂ : x.weights 2 = 0
    · have h₀ : x.weights 0 = 1 := by linarith
      have := e₀ (by rw [h₀]; exact one_ne_zero)
      rw [h₀, h₁, h₂] at l₂
      linarith
    · have := e₂ h₂
      by_cases h₀ : x.weights 0 = 0
      · rw [h₀, h₁] at this
        have := n₂.lt_of_ne' h₂
        linarith
      · have := e₀ h₀
        have := n₂.lt_of_ne' h₂
        linarith
  have q₁ := e₁ u₁
  have u₂ : x.weights 2 ≠ 0 := by
    intro h₂
    have := n₁.lt_of_ne' u₁
    linarith
  -- A move from the action `2` to the action `1` earns a positive payoff against itself.
  have h₁ := h.sum_mul_lt_zero (z := ![0, 1, -1]) (fun a ha => by
    fin_cases a
    · rfl
    · exact absurd ha u₁
    · exact absurd ha u₂) (by simp [Fin.sum_univ_three]) (fun h => by simpa using congrFun h 1)
  simp only [Fin.sum_univ_three, payoff] at h₁
  norm_num at h₁

/-- So the stable state is lost for arbitrarily small changes of the payoffs. -/
theorem not_eventually_exists_resistsMutants :
    ¬∀ᶠ v in nhds (payoff 0), ∃ x, (matching v).ResistsMutants x := by
  intro h
  have hcont : Continuous payoff := by
    have h₁ : payoff = fun ε a b => payoff 0 a b + ε * if a = 2 ∧ b = 0 then 1 else 0 := by
      funext ε a b
      fin_cases a <;> fin_cases b <;> simp [payoff]
    rw [h₁]
    fun_prop
  obtain ⟨ε, ⟨x, hx⟩, hε⟩ := (((hcont.tendsto 0).mono_left nhdsWithin_le_nhds).eventually h |>.and
    (self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)))).exists
  exact not_resistsMutants hε x hx

end

end GameTheoryLib.Examples.IrregularState
