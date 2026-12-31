module

public import GameTheoryLib.Examples.NormalForm.PotentialPrisonersDilemma
public import GameTheoryLib.Repeated.LongRun.ExactEquilibrium

import Mathlib.Tactic.NormNum

/-!
# One plan for the repeated prisoners' dilemma

Two prisoners want one plan that is an equilibrium for all patient players. Then they can cooperate
all the time. If they want one plan that is an equilibrium for every large number of rounds, then
they stop cooperating at some point, and in the long run they get what they get without cooperation.
-/

namespace GameTheoryLib.Examples.OnePlan

@[expose] public section

open Filter PotentialPrisonersDilemma StrategicGame Topology

variable {t r p s : ℝ}

/-- One plan is an equilibrium for all patient players, and its payoffs are almost those of full
cooperation. -/
theorem patient_cooperation (hs : s < p) (hp : p < r) :
    ∃ σ : (game t r p s).ForeverProfile,
      (∀ᶠ δ in 𝓝[<] (1 : ℝ), ∀ (h₀ : 0 ≤ δ) (h₁ : δ < 1),
        ((game t r p s).repeated δ h₀ h₁).IsNashEquilibrium σ) ∧
      ∀ i, Tendsto (fun δ => ((game t r p s).repeated 0 le_rfl zero_lt_one).payoffAt δ σ i)
        (𝓝[<] 1) (𝓝 r) := by
  let : Finite (game t r p s).Profile := inferInstanceAs (Finite (Bool → Bool))
  have hb := (game t r p s).boundedPayoff_of_finite
  refine exists_forall_patient_isNashEquilibrium hb (v := fun _ => r)
    (subset_convexHull ℝ _ ⟨fun _ => false, ?_⟩) fun i => lt_of_le_of_lt ?_ hp
  · funext i
    cases i <;> simp [game, pairPayoff]
  · refine pureMinmax_le (hb i) (fun _ => true) fun b => ?_
    change Bool at b
    cases i <;> cases b <;> simp [game, pairPayoff, hs.le]

/-- If one plan is an equilibrium for every large number of rounds, then both prisoners defect in
every round from some round on. -/
theorem long_defection (hr : r < t) (hs : s < p) {σ : (game t r p s).ForeverProfile}
    (hσ : ∀ᶠ T in atTop, ((game t r p s).finitelyRepeated T).IsNashEquilibrium σ) :
    ∀ᶠ k in atTop, (game t r p s).play (T := 0) σ k = fun _ => true :=
  (eventually_isNashEquilibrium_play hσ).mono fun _ h => (isNashEquilibrium_iff hr hs _).1 h

/-- The payoffs of such a plan are those of mutual defection. -/
theorem long_payoff_iff (hr : r < t) (hs : s < p) {v : Bool → ℝ} :
    (∃ σ : (game t r p s).ForeverProfile,
      (∀ᶠ T in atTop, ((game t r p s).finitelyRepeated T).IsNashEquilibrium σ) ∧
        ∀ i, Tendsto (fun T => ((game t r p s).finitelyRepeated T).payoff σ i) atTop (𝓝 (v i))) ↔
      v = fun _ => p := by
  let : Finite (game t r p s).Profile := inferInstanceAs (Finite (Bool → Bool))
  have hpay : (game t r p s).payoff (fun _ => true) = fun _ => p := by
    funext i
    cases i <;> simp [game, pairPayoff]
  have hset : (game t r p s).payoff '' {a | (game t r p s).IsNashEquilibrium a} =
      {fun _ => p} := by
    refine Set.Subset.antisymm ?_ (Set.singleton_subset_iff.2
      ⟨_, (isNashEquilibrium_iff hr hs _).2 rfl, hpay⟩)
    rintro _ ⟨a, ha, rfl⟩
    obtain rfl := (isNashEquilibrium_iff hr hs a).1 ha
    exact hpay
  rw [exists_forall_long_isNashEquilibrium_iff, hset, convexHull_singleton,
    Set.mem_singleton_iff]

end

end GameTheoryLib.Examples.OnePlan
