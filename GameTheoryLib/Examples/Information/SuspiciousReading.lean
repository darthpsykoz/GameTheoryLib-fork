module

public import GameTheoryLib.Information.Statistics.Inspection

import GameTheoryLib.MathlibExtras.StdSimplex
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# A suspicious reading

A meter shows a normal or a suspicious reading. The reading is suspicious with probability one
quarter if the operator acts legally, and with probability three quarters otherwise. In the unique
equilibrium the inspector ignores every second suspicious reading, and the operator cheats with
probability one seventh.
-/

namespace GameTheoryLib.Examples.SuspiciousReading

public section

open Convexity MathlibExtras Set

/-- The law of the reading for legal behavior. The suspicious reading is `1`. -/
@[expose]
noncomputable def legal : StdSimplex ℝ (Fin 2) where
  weights := Finsupp.equivFunOnFinite.symm ![3 / 4, 1 / 4]
  nonneg i := by fin_cases i <;> norm_num
  total := by
    rw [Finsupp.sum_fintype _ _ fun _ => rfl, Fin.sum_univ_two]
    norm_num

/-- The law of the reading for the only violation. -/
@[expose]
noncomputable def illegal : Experiment Unit (Fin 2) := fun _ =>
  { weights := Finsupp.equivFunOnFinite.symm ![1 / 4, 3 / 4]
    nonneg := fun i => by fin_cases i <;> norm_num
    total := by
      rw [Finsupp.sum_fintype _ _ fun _ => rfl, Fin.sum_univ_two]
      norm_num }

/-- The payoffs of the game. -/
@[expose]
noncomputable def payoffs : InspectionPayoffs where
  a := 1 / 2
  b := 2
  e := 1 / 4
  h := 1
  a_lt_one := by norm_num
  e_pos := by norm_num
  h_pos := by norm_num
  h_lt_b := by norm_num

/-- There is one equilibrium. The inspector raises an alarm for every second suspicious reading, and
for no normal reading. The operator cheats with probability one seventh. -/
theorem isEquilibrium_iff_eq (φ : SignalTest (Fin 2)) (q : Icc (0 : ℝ) 1) (r : StdSimplex ℝ Unit) :
    payoffs.IsEquilibrium legal illegal φ q r ↔
      (φ 0 : ℝ) = 0 ∧ (φ 1 : ℝ) = 1 / 2 ∧ (q : ℝ) = 1 / 7 := by
  have hmix (r : StdSimplex ℝ Unit) : r.iConvexComb illegal = illegal () :=
    iConvexComb_const r (illegal ())
  rw [InspectionPayoffs.isEquilibrium_iff ⟨(), fun y _ => by
    fin_cases y <;> norm_num [legal]⟩]
  simp only [hmix, le_refl, implies_true, true_and, alarmProbability, Fin.sum_univ_two,
    IsLikelihoodRatioTest, Fin.forall_fin_two]
  simp only [payoffs, legal, illegal, Finsupp.equivFunOnFinite_symm_apply_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  have h₀ := (φ 0).2
  have h₁ := (φ 1).2
  have e (t : Icc (0 : ℝ) 1) : (t = 0 ↔ (t : ℝ) = 0) ∧ (t = 1 ↔ (t : ℝ) = 1) :=
    ⟨Subtype.ext_iff, Subtype.ext_iff⟩
  simp only [e]
  constructor
  · rintro ⟨⟨hq₀, hq₁⟩, ⟨⟨h₂, h₃⟩, h₄, h₅⟩, h₆⟩
    set k := (1 - (q : ℝ)) * (1 / 4) / (q * (1 - 1 / 2))
    have hk : k = 3 := by
      rcases lt_trichotomy k 3 with hk | hk | hk
      · linarith [h₄ (by linarith), h₀.1, h₀.2]
      · exact hk
      · linarith [h₅ (by linarith), h₀.1, h₀.2]
    have h₇ := h₃ (by rw [hk]; norm_num)
    refine ⟨h₇, by linarith, ?_⟩
    rw [div_eq_iff (by positivity)] at hk
    linarith
  · rintro ⟨h₂, h₃, h₄⟩
    rw [h₂, h₃, h₄]
    norm_num

end

end GameTheoryLib.Examples.SuspiciousReading
