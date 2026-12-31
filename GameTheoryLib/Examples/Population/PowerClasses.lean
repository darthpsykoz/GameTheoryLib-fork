module

public import GameTheoryLib.Examples.Population.BaseStations
public import GameTheoryLib.Population.Classes

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Base stations and users with different powers

Many users choose one of several base stations. There are finitely many classes of users, and each
user of the class `θ` has the power `P θ`. Let `Q` be the total power of all users, and let `w θ`
be the share of the class in this power. Each station treats the other users as noise. If the users
at the station `s` have the share `z` of the total power, then a user with the power `P θ` has the
rate `log (1 + P θ / (σ s + Q * z))`. Here `σ s` is the noise.

A state is an equilibrium if and only if the shares of the total power fill water over the noise of
the stations. So all equilibria have the same power at each station, and each class has the same
rate in all of them. But it is open which users go to which station: with two equal stations and two
equal classes, there is an equilibrium for each split of the first class.
-/

namespace GameTheoryLib.Examples.PowerClasses

@[expose] public section

open Convexity MathlibExtras ClassGame

variable {Θ B : Type*} {σ : B → ℝ} {P : Θ → ℝ} {Q : ℝ} {w : StdSimplex ℝ Θ}
  {x y : Θ → StdSimplex ℝ B}

/-- The rate of a user of the class `θ` at the station `s`, if the users there have the share `z` of
the total power `Q`. -/
noncomputable def rate (σ : B → ℝ) (P : Θ → ℝ) (Q : ℝ) (θ : Θ) (s : B) (z : ℝ) : ℝ :=
  Real.log (1 + P θ / (σ s + Q * z))

private theorem rate_le_rate_iff (hσ : ∀ s, 0 < σ s) (hQ : 0 < Q) (hP : ∀ θ, 0 < P θ) (θ : Θ)
    {s t : B} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    rate σ P Q θ s a ≤ rate σ P Q θ t b ↔ σ t + Q * b ≤ σ s + Q * a := by
  have h₁ : 0 < σ s + Q * a := by have := hσ s; positivity
  have h₂ : 0 < σ t + Q * b := by have := hσ t; positivity
  have hp := hP θ
  rw [rate, rate, Real.log_le_log_iff (by positivity) (by positivity), add_le_add_iff_left,
    div_le_div_iff_of_pos_left hp h₁ h₂]

private theorem baseRate_eq (s : B) (z : ℝ) :
    BaseStations.rate σ 1 Q s z = rate σ (fun _ : Unit => Q) Q () s z := by
  rw [BaseStations.rate, rate, one_mul, mul_comm z Q]

/-- The equilibria are the states whose total powers are an equilibrium for users with one power. -/
private theorem isNashEquilibrium_iff_base [Finite Θ] (hσ : ∀ s, 0 < σ s) (hQ : 0 < Q)
    (hP : ∀ θ, 0 < P θ) (hw : ∀ θ, 0 < w.weights θ) :
    (loadGame w (rate σ P Q)).IsNashEquilibrium x ↔
      (PopulationGame.loadGame (BaseStations.rate σ 1 Q)).IsNashEquilibrium (w.iConvexComb x) :=
  isNashEquilibrium_loadGame_iff hw fun θ a b s hs t ht => by
    rw [baseRate_eq, baseRate_eq, rate_le_rate_iff hσ hQ hP θ hs.1 ht.1,
      rate_le_rate_iff hσ hQ (fun _ => hQ) () hs.1 ht.1]

/-- **At an equilibrium, the powers fill water** over the noise of the stations. -/
theorem isNashEquilibrium_iff_waterFill [Finite Θ] [Finite B] (hσ : ∀ s, 0 < σ s) (hQ : 0 < Q)
    (hP : ∀ θ, 0 < P θ) (hw : ∀ θ, 0 < w.weights θ) :
    (loadGame w (rate σ P Q)).IsNashEquilibrium x ↔
      ∃ ν, ∀ s, (w.iConvexComb x).weights s = waterFill (fun s => σ s / Q) ν s := by
  rw [isNashEquilibrium_iff_base hσ hQ hP hw,
    BaseStations.isNashEquilibrium_iff_waterFill hσ one_pos hQ]
  simp only [one_mul]

/-- **The powers at the stations are unique.** There is exactly one distribution `z` of the total
power such that the equilibria are the states with this distribution. -/
theorem existsUnique_isNashEquilibrium_iff [Finite Θ] [Finite B] [Nonempty B] (hσ : ∀ s, 0 < σ s)
    (hQ : 0 < Q) (hP : ∀ θ, 0 < P θ) (hw : ∀ θ, 0 < w.weights θ) :
    ∃! z : StdSimplex ℝ B, ∀ x : Θ → StdSimplex ℝ B,
      (loadGame w (rate σ P Q)).IsNashEquilibrium x ↔ w.iConvexComb x = z := by
  obtain ⟨z, hz, huniq⟩ := BaseStations.existsUnique_isNashEquilibrium (σ := σ) hσ one_pos hQ
  refine ⟨z, fun x => ?_, fun z' hz' => ?_⟩
  · rw [isNashEquilibrium_iff_base hσ hQ hP hw]
    exact ⟨huniq _, fun h => h ▸ hz⟩
  · have h := (hz' fun _ => z').2 (iConvexComb_const w z')
    rw [isNashEquilibrium_iff_base hσ hQ hP hw, iConvexComb_const] at h
    exact huniq _ h

/-- Each class has the same average rate in all equilibria. -/
theorem iConvexComb_rate_eq [Finite Θ] [Finite B] [Nonempty B] (hσ : ∀ s, 0 < σ s) (hQ : 0 < Q)
    (hP : ∀ θ, 0 < P θ) (hw : ∀ θ, 0 < w.weights θ)
    (hx : (loadGame w (rate σ P Q)).IsNashEquilibrium x)
    (hy : (loadGame w (rate σ P Q)).IsNashEquilibrium y) (θ : Θ) :
    (x θ).iConvexComb ((loadGame w (rate σ P Q)).payoff x θ) =
      (y θ).iConvexComb ((loadGame w (rate σ P Q)).payoff y θ) := by
  obtain ⟨z, hz, -⟩ := existsUnique_isNashEquilibrium_iff (w := w) hσ hQ hP hw
  have h : (loadGame w (rate σ P Q)).payoff x = (loadGame w (rate σ P Q)).payoff y := by
    funext ψ b
    simp only [loadGame, (hz x).1 hx, (hz y).1 hy]
  exact le_antisymm (h ▸ hy θ (x θ)) (h ▸ hx θ (y θ))

/-! ### Two equal stations -/

/-- **The split of the classes is open.** Let two stations have the same noise, and let two classes
have the same total power. A state is an equilibrium if and only if the share of the first class at
the first station is the share of the second class at the second station. -/
theorem isNashEquilibrium_equal_iff {σ₀ : ℝ} (hσ₀ : 0 < σ₀) (hQ : 0 < Q) {P : Bool → ℝ}
    (hP : ∀ θ, 0 < P θ) {x : Bool → StdSimplex ℝ Bool} :
    (loadGame .barycenter (rate (fun _ => σ₀) P Q)).IsNashEquilibrium x ↔
      (x true).weights true = (x false).weights false := by
  have hw (θ : Bool) : (StdSimplex.barycenter : StdSimplex ℝ Bool).weights θ = 1 / 2 := by
    simp [StdSimplex.weights_barycenter_apply]
  have hsum (s : Bool) : ((StdSimplex.barycenter : StdSimplex ℝ Bool).iConvexComb x).weights s =
      1 / 2 * (x true).weights s + 1 / 2 * (x false).weights s := by
    rw [weights_iConvexComb_apply, iConvexComb_eq_univ_sum, Fintype.sum_bool, hw, hw]
  have h₁ := (x true).total_of_fintype
  have h₂ := (x false).total_of_fintype
  rw [Fintype.sum_bool] at h₁ h₂
  rw [isNashEquilibrium_iff_waterFill (fun _ => hσ₀) hQ hP fun θ => by rw [hw]; norm_num]
  simp only [hsum]
  constructor
  · rintro ⟨ν, h⟩
    have h₃ := (h true).trans (h false).symm
    linarith
  · refine fun h => ⟨σ₀ / Q + 1 / 2, fun s => ?_⟩
    rw [waterFill, add_sub_cancel_left, max_eq_left (by norm_num)]
    cases s <;> linarith

end

end GameTheoryLib.Examples.PowerClasses
