module

public import GameTheoryLib.Information.Statistics.Redundancy
public import Mathlib.Geometry.Convex.ConvexSpace.Barycenter

import GameTheoryLib.MathlibExtras.StdSimplex
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A code for two sources

One source sends the letter `0` and the other one the letter `2`. With probability `a`, both of them
send the letter `1` instead. If it is not known which source is used, the best code is made for the
equal mixture. It is longer than the entropy by `(1 - a) * log 2`. This is the capacity of a channel
that erases a bit with probability `a`.

Reference: Cover & Thomas, *Elements of Information Theory* (2nd ed., 2006), Example 13.1.1, which
measures in bits.
-/

namespace GameTheoryLib.Examples.TwoSources

public section

open Convexity MathlibExtras Real

variable {a : ℝ}

/-- The laws of the letters under the two sources. -/
@[expose]
noncomputable def source (h₀ : 0 < a) (h₁ : a < 1) : Experiment (Fin 2) (Fin 3) := fun i =>
  { weights := Finsupp.equivFunOnFinite.symm (![![1 - a, a, 0], ![0, a, 1 - a]] i)
    nonneg := fun y => by
      have := sub_pos.mpr h₁
      fin_cases i <;> fin_cases y <;> simp [h₀.le, h₁.le]
    total := by
      rw [Finsupp.sum_fintype _ _ fun _ => rfl]
      fin_cases i <;> simp [Fin.sum_univ_three] }

/-- Both sources are equally likely. -/
@[expose]
noncomputable def prior : StdSimplex ℝ (Fin 2) := .barycenter

variable (h₀ : 0 < a) (h₁ : a < 1)

private theorem mix_weights (y : Fin 3) : (prior.iConvexComb (source h₀ h₁)).weights y =
    ![(1 - a) / 2, a, (1 - a) / 2] y := by
  rw [weights_iConvexComb_apply, iConvexComb_eq_univ_sum, Fin.sum_univ_two]
  fin_cases y <;> simp [prior, StdSimplex.weights_barycenter_apply, source] <;> ring

private theorem relEntropy_source (i : Fin 2) :
    relEntropy (source h₀ h₁ i) (prior.iConvexComb (source h₀ h₁)) = (1 - a) * log 2 := by
  have h := (sub_pos.mpr h₁).ne'
  have h₂ : (1 - a) / ((1 - a) / 2) = 2 := by rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ h]
  rw [relEntropy, Fin.sum_univ_three]
  simp only [mix_weights]
  fin_cases i <;> simp [source, h₂, h₀.ne']

/-- The letters carry `(1 - a) * log 2` nats of information about the source. -/
theorem informationGain_prior : informationGain (source h₀ h₁) prior = (1 - a) * log 2 := by
  simp only [informationGain, relEntropy_source, iConvexComb_const]

/-- No other prior gives more information, so this is the capacity. -/
theorem informationGain_le_prior (r : StdSimplex ℝ (Fin 2)) :
    informationGain (source h₀ h₁) r ≤ informationGain (source h₀ h₁) prior := by
  refine forall_informationGain_le_iff.mpr (fun i => ⟨fun y _ => ?_, ?_⟩) r
  · have := sub_pos.mpr h₁
    rw [mix_weights]
    fin_cases y <;> simp [h₀, h₁]
  · rw [relEntropy_source, informationGain_prior]

/-- The best guarantee of a code is `(1 - a) * log 2` nats more than the entropy. -/
theorem isGLB_redundancy_source :
    IsGLB {c | ∃ l, IsCodeLength l ∧ ∀ i, redundancy (source h₀ h₁ i) l ≤ c} ((1 - a) * log 2) := by
  have h : ⨆ r, informationGain (source h₀ h₁) r = (1 - a) * log 2 := by
    rw [← informationGain_prior h₀ h₁]
    exact le_antisymm (ciSup_le (informationGain_le_prior h₀ h₁))
      (le_ciSup ⟨_, Set.forall_mem_range.mpr (informationGain_le_prior h₀ h₁)⟩ prior)
  rw [← h]
  exact isGLB_redundancy

end

end GameTheoryLib.Examples.TwoSources
