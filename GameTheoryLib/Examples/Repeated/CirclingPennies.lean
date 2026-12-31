module

public import GameTheoryLib.NormalForm.ReplicatorAverages
public import GameTheoryLib.Population.PlayersLogit
public import GameTheoryLib.Population.TargetProjection
public import GameTheoryLib.Repeated.Learning.SmallSteps

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cross learning in matching pennies

Two players show a side of a coin. Player `0` wins if the sides are equal, and player `1` wins if
they are different. The winner gets `3 / 4` and the other player gets `1 / 4`.

The replicator dynamics do not converge, except if they start at the equilibrium
(`not_tendsto`). Cross learning with the step `l` follows these dynamics for a time `T / l`. But in
the end, it always settles at a pure profile (`exists_far_le`), and this is never an equilibrium.
So the replicator dynamics do not tell us how the learning rule ends.

But the averages of the strategies over time converge to the equilibrium
(`tendsto_averageStrategy`).

Fictitious play in continuous time does better: each path converges to the equilibrium
(`tendsto_fictitiousPlay`). At the time `t`, no player can gain more than `1 / (2 * t)`
(`isApproxNashEquilibrium_fictitiousPlay`).

The same holds for players who make mistakes. In the logit dynamics, each path converges to the
equilibrium for all levels of the noise (`tendsto_logit`).

The target projection dynamics are like the replicator dynamics. For each step size, there is a path
that goes around the equilibrium in a circle (`exists_isTargetPath_forall_not_tendsto`).

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), §6.4.2. The
text says that cross learning does not converge in general, since the replicator dynamics may not
converge.
-/

namespace GameTheoryLib.Examples.CirclingPennies

@[expose] public section

open Convexity Filter MathlibExtras Reinforcement StrategicGame
open scoped Topology

/-- The winner gets `3 / 4`, and the other player gets `1 / 4`. -/
noncomputable def payoff (a : Fin 2 → Bool) (i : Fin 2) : ℝ :=
  if (a 0 = a 1) = (i = 0) then 3 / 4 else 1 / 4

/-- Matching pennies with positive payoffs. -/
noncomputable def game : StrategicGame (Fin 2) ℝ where
  strategy _ := Bool
  payoff := payoff

instance (i : Fin 2) : Fintype (game.strategy i) := inferInstanceAs (Fintype Bool)

instance (i : Fin 2) : Nonempty (game.strategy i) := inferInstanceAs (Nonempty Bool)

private theorem sum_eq (a : Fin 2 → Bool) : ∑ i, payoff a i = 1 := by
  rw [Fin.sum_univ_two, payoff, payoff]
  by_cases h : a 0 = a 1 <;> simp [h] <;> norm_num

/-- The sum of the payoffs is one. -/
theorem sum_payoff (a : game.Profile) : ∑ i, game.payoff a i = 1 := sum_eq a

private theorem mem_Ioo (a : Fin 2 → Bool) (i : Fin 2) : payoff a i ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [payoff]
  split_ifs <;> constructor <;> norm_num

/-- All payoffs are between zero and one. -/
theorem payoff_mem (a : game.Profile) (i : Fin 2) : game.payoff a i ∈ Set.Ioo (0 : ℝ) 1 :=
  mem_Ioo a i

/-- No pure profile is an equilibrium. -/
theorem not_isNashEquilibrium (a : game.Profile) : ¬game.IsNashEquilibrium a := by
  intro h
  have key (a : Fin 2 → Bool) : ∃ i, payoff a i < payoff (Function.update a i (!(a i))) i := by
    by_cases h : a 0 = a 1
    · refine ⟨1, ?_⟩
      rw [payoff, payoff]
      cases h₀ : a 0 <;> cases h₁ : a 1 <;> simp_all <;> norm_num
    · refine ⟨0, ?_⟩
      rw [payoff, payoff]
      cases h₀ : a 0 <;> cases h₁ : a 1 <;> simp_all <;> norm_num
  obtain ⟨i, hi⟩ := key a
  exact absurd (h i (!(a i))) (not_le.2 hi)

private theorem payoff_update_zero (a : Fin 2 → Bool) (c : Bool) :
    payoff (Function.update a 0 c) 0 =
      1 / 2 * (StdSimplex.single (R := ℝ) (a 1)).weights c + 1 / 4 := by
  rw [payoff]
  cases c <;> cases h : a 1 <;> simp [h] <;> norm_num

private theorem payoff_update_one (a : Fin 2 → Bool) (c : Bool) :
    payoff (Function.update a 1 c) 1 =
      1 / 2 * (StdSimplex.single (R := ℝ) (a 0)).weights (!c) + 1 / 4 := by
  rw [payoff]
  cases c <;> cases h : a 0 <;> simp [h] <;> norm_num

private theorem average_eq (x : Fin 2 → MixedStrategy Bool) (j : Fin 2) (c : Bool) :
    ((independentProduct x).iConvexComb fun a =>
      1 / 2 * (StdSimplex.single (R := ℝ) (a j)).weights c + 1 / 4) =
        1 / 2 * (x j).weights c + 1 / 4 := by
  have h := iConvexComb_independentProduct_mul x j
    (fun b => (StdSimplex.single (R := ℝ) b).weights c) (fun _ => 1) (by simp)
  rw [iConvexComb_const, mul_one, iConvexComb_weights_single] at h
  simp only [mul_one] at h
  rw [iConvexComb_add_const, iConvexComb_const_mul, h]

/-- The payoff of player `0` from the side `c`. -/
theorem expectedPayoff_zero (x : game.mixedExtension.Profile) (c : Bool) :
    game.expectedPayoff (deviate (G := game.mixedExtension) x 0 (StdSimplex.single c)) 0 =
      1 / 2 * (x 1).weights c + 1 / 4 := by
  refine (game.iConvexComb_independentProduct_deviate x 0 c).symm.trans ?_
  exact (iConvexComb_congr fun a _ => payoff_update_zero a c).trans (average_eq x 1 c)

/-- The payoff of player `1` from the side `c`. -/
theorem expectedPayoff_one (x : game.mixedExtension.Profile) (c : Bool) :
    game.expectedPayoff (deviate (G := game.mixedExtension) x 1 (StdSimplex.single c)) 1 =
      1 / 2 * (x 0).weights (!c) + 1 / 4 := by
  refine (game.iConvexComb_independentProduct_deviate x 1 c).symm.trans ?_
  exact (iConvexComb_congr fun a _ => payoff_update_one a c).trans (average_eq x 0 (!c))

/-- Both players use both sides with the same probability. -/
noncomputable def center : game.mixedExtension.Profile :=
  fun _ => (StdSimplex.barycenter : StdSimplex ℝ Bool)

/-- At the center, each side has the probability `1 / 2`. -/
theorem center_weights (i : Fin 2) (c : game.strategy i) : (center i).weights c = 1 / 2 := by
  have h (c : Bool) : (StdSimplex.barycenter : StdSimplex ℝ Bool).weights c = 1 / 2 := by
    rw [StdSimplex.weights_barycenter_apply]
    norm_num
  exact h c

/-- The center is an equilibrium. -/
theorem isNashEquilibrium_center : game.mixedExtension.IsNashEquilibrium center := by
  have h₀ (c : Bool) := (expectedPayoff_zero center c).trans
    (congrArg (fun w : ℝ => 1 / 2 * w + 1 / 4) (center_weights 1 c))
  have h₁ (c : Bool) := (expectedPayoff_one center c).trans
    (congrArg (fun w : ℝ => 1 / 2 * w + 1 / 4) (center_weights 0 (!c)))
  refine isNashEquilibrium_mixedExtension_of_const_pure fun i a b => ?_
  fin_cases i
  · exact (h₀ a).trans (h₀ b).symm
  · exact (h₁ a).trans (h₁ b).symm

private theorem weights_eq_half (p : MixedStrategy Bool)
    (h : 1 / 2 * p.weights true + 1 / 4 = 1 / 2 * p.weights false + 1 / 4) (c : Bool) :
    p.weights c = 1 / 2 := by
  have hsum : p.weights true + p.weights false = 1 := by
    rw [← Fintype.sum_bool, StdSimplex.total_of_fintype]
  cases c <;> linarith

/-- The center is the only equilibrium. -/
theorem eq_center {z : game.mixedExtension.Profile} (hz : game.mixedExtension.IsNashEquilibrium z) :
    z = center := by
  have h (i : Fin 2) (c : game.strategy i) := expectedPayoff_single_eq (by simp) sum_payoff
    isNashEquilibrium_center (fun i c => by rw [center_weights]; norm_num) hz i c
  have e₁ := (expectedPayoff_zero z true).symm.trans
    (((h 0 true).trans (h 0 false).symm).trans (expectedPayoff_zero z false))
  have e₂ := (expectedPayoff_one z true).symm.trans
    (((h 1 true).trans (h 1 false).symm).trans (expectedPayoff_one z false))
  rw [Bool.not_true, Bool.not_false] at e₂
  refine funext fun i => StdSimplex.weights_inj.1 (Finsupp.ext fun c => ?_)
  rw [center_weights]
  fin_cases i
  · exact weights_eq_half (z 0) e₂.symm c
  · exact weights_eq_half (z 1) e₁ c

/-- **The replicator dynamics do not converge.** If a path uses both sides at the start and does not
start at the center, then it does not converge. -/
theorem not_tendsto {y : ℝ → game.mixedExtension.Profile} (hy : IsReplicatorPath game y)
    (h₀ : ∀ i c, 0 < (y 0 i).weights c) (hne : y 0 ≠ center) (z : game.mixedExtension.Profile) :
    ¬Tendsto y atTop (𝓝 z) := by
  intro hz
  have h₁ := hy.isNashEquilibrium_of_tendsto h₀ hz
  have h₂ := hy.eq_of_tendsto (by simp) sum_payoff isNashEquilibrium_center
    (fun i c => by rw [center_weights]; norm_num) h₀ hz le_rfl
  subst h₂
  exact hne (eq_center h₁)

/-- **The averages converge.** If a path uses both sides at the start, then the average strategies
over time converge to the equilibrium, although the path does not converge. -/
theorem tendsto_averageStrategy {y : ℝ → game.mixedExtension.Profile} (hy : IsReplicatorPath game y)
    (h₀ : ∀ i c, 0 < (y 0 i).weights c) : Tendsto (averageStrategy y) atTop (𝓝 center) :=
  hy.tendsto_averageStrategy (by simp) sum_payoff h₀ fun _ => eq_center

private theorem payoff_le (a : Fin 2 → Bool) (i : Fin 2) : payoff a i ≤ 3 / 4 := by
  rw [payoff]
  split_ifs <;> norm_num

/-- **Fictitious play in continuous time.** At the time `t`, no player can gain more than
`1 / (2 * t)`. This holds for each start. -/
theorem isApproxNashEquilibrium_fictitiousPlay {x : ℝ → game.mixedExtension.Profile}
    (hx : game.toClassGame.IsFictitiousPlayPath x) {t : ℝ} (ht : 1 ≤ t) :
    game.mixedExtension.IsApproxNashEquilibrium (1 / (2 * t)) (x t) := by
  intro i q
  have h := isApproxNashEquilibrium_of_isFictitiousPlayPath (by simp) sum_payoff hx ht i q
  have h₁ : game.toClassGame.gain (fun _ => 1) (x 1) ≤ 1 / 2 := by
    refine (gain_toClassGame_le sum_payoff payoff_le (x 1)).trans_eq ?_
    rw [Fin.sum_univ_two]
    norm_num
  rw [← div_div]
  exact h.trans (by gcongr)

/-- **Fictitious play converges.** Each path of fictitious play in continuous time converges to the
equilibrium, for each start. -/
theorem tendsto_fictitiousPlay {x : ℝ → game.mixedExtension.Profile}
    (hx : game.toClassGame.IsFictitiousPlayPath x) : Tendsto x atTop (𝓝 center) :=
  tendsto_of_isFictitiousPlayPath (by simp) sum_payoff hx fun _ => eq_center

/-- The center is a logit equilibrium for each noise, because both sides give the same payoff. -/
theorem isLogitEquilibrium_center (η : Fin 2 → ℝ) : game.IsLogitEquilibrium η center := by
  have h₀ (c : Bool) := (expectedPayoff_zero center c).trans
    (congrArg (fun w : ℝ => 1 / 2 * w + 1 / 4) (center_weights 1 c))
  have h₁ (c : Bool) := (expectedPayoff_one center c).trans
    (congrArg (fun w : ℝ => 1 / 2 * w + 1 / 4) (center_weights 0 (!c)))
  have key (i : Fin 2) (r : ℝ) (u : game.strategy i → ℝ) (hu : u = fun _ => r) :
      center i = gibbs (η i) u := by
    refine StdSimplex.weights_inj.1 (Finsupp.ext fun c => ?_)
    have hcard : Fintype.card (game.strategy i) = 2 := Fintype.card_bool
    rw [center_weights, gibbs_weights_eq, hu, Finset.sum_const, Finset.card_univ, hcard, two_nsmul]
    have := Real.exp_pos (r / η i)
    rw [div_eq_div_iff (by norm_num) (by positivity)]
    ring
  intro i
  fin_cases i
  · exact key 0 _ _ (funext h₀)
  · exact key 1 _ _ (funext h₁)

/-- **Mistakes do not matter here.** Each path of the logit dynamics converges to the equilibrium,
for each start and all positive levels of the noise. -/
theorem tendsto_logit {η : Fin 2 → ℝ} (hη : ∀ i, 0 < η i) {y : ℝ → game.mixedExtension.Profile}
    (hy : game.toClassGame.IsLogitPath η y) : Tendsto y atTop (𝓝 center) := by
  obtain ⟨μ, hμ, h⟩ := exists_forall_tendsto_logitEquilibrium (by simp) sum_payoff hη
  exact (hμ center).1 (isLogitEquilibrium_center η) ▸ h y hy

private noncomputable def law (s : ℝ) (hs : |s| ≤ 1 / 2) : MixedStrategy Bool :=
  .duple true false (s := 1 / 2 + s) (t := 1 / 2 - s) (by linarith [(abs_le.1 hs).1])
    (by linarith [(abs_le.1 hs).2]) (by ring)

private theorem law_true (s : ℝ) (hs : |s| ≤ 1 / 2) : (law s hs).weights true = 1 / 2 + s := by
  simp [law, StdSimplex.duple]

private theorem law_false (s : ℝ) (hs : |s| ≤ 1 / 2) : (law s hs).weights false = 1 / 2 - s := by
  simp [law, StdSimplex.duple]

private theorem targetState_eq {ς : Fin 2 → ℝ} {x : game.mixedExtension.Profile} {i : Fin 2}
    {p : MixedStrategy Bool} {u : Bool → ℝ} {c : ℝ}
    (hu : ∀ b : Bool, game.toClassGame.payoff x i b = u b)
    (h : ∀ b : Bool, (x i).weights b + ς i * u b - p.weights b = c) :
    game.toClassGame.targetState ς x i = p := by
  refine (ClassGame.targetState_eq_iff (G := game.toClassGame) i p).2 fun q => le_of_eq ?_
  change ∑ b : Bool, ((x i).weights b + ς i * game.toClassGame.payoff x i b - p.weights b) *
    ((id q : StdSimplex ℝ Bool).weights b - p.weights b) = 0
  have hq : ∑ b : Bool, (id q : StdSimplex ℝ Bool).weights b = 1 := StdSimplex.total_of_fintype _
  simp only [hu, h]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, hq, StdSimplex.total_of_fintype, sub_self, mul_zero]

/-- **The target projection dynamics can go around in a circle.** For each step size `ς > 0`, there
is a path of these dynamics that does not converge. -/
theorem exists_isTargetPath_forall_not_tendsto {ς : ℝ} (hς : 0 < ς) :
    ∃ y : ℝ → game.mixedExtension.Profile, game.toClassGame.IsTargetPath (fun _ => ς) y ∧
      ∀ z, ¬Tendsto y atTop (𝓝 z) := by
  let r : ℝ := 1 / (2 + ς)
  have hr : 0 < r := by positivity
  have hrς : r * (1 + ς / 2) = 1 / 2 := by
    simp only [r]
    field_simp
  have hs (t : ℝ) : |r * Real.sin (ς / 2 * t)| ≤ r := by
    rw [abs_mul, abs_of_pos hr]
    exact mul_le_of_le_one_right hr.le (Real.abs_sin_le_one _)
  have hc (t : ℝ) : |r * Real.cos (ς / 2 * t)| ≤ r := by
    rw [abs_mul, abs_of_pos hr]
    exact mul_le_of_le_one_right hr.le (Real.abs_cos_le_one _)
  have hr₁ : r ≤ 1 / 2 := by nlinarith
  have hb {a b : ℝ} (ha : |a| ≤ r) (hb : |b| ≤ r) : |a + ς / 2 * b| ≤ 1 / 2 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos (half_pos hς)]
    nlinarith
  let y (t : ℝ) : Fin 2 → MixedStrategy Bool
    | 0 => law (r * Real.sin (ς / 2 * t)) ((hs t).trans hr₁)
    | 1 => law (r * Real.cos (ς / 2 * t)) ((hc t).trans hr₁)
  have hlin (t : ℝ) : HasDerivAt (fun s => ς / 2 * s) (ς / 2) t := by
    simpa using (hasDerivAt_id t).const_mul (ς / 2)
  have hsin (t : ℝ) := ((hlin t).sin).const_mul r
  have hcos (t : ℝ) := ((hlin t).cos).const_mul r
  refine ⟨y, fun t _ i => ?_, fun z hz => ?_⟩
  · fin_cases i
    · have h₁ : game.toClassGame.targetState (fun _ => ς) (y t) 0 = law _ (hb (hs t) (hc t)) :=
        targetState_eq (c := ς / 2) (fun b => expectedPayoff_zero (y t) b) fun b => by
          cases b
          · change (law _ _).weights false + ς * (1 / 2 * (law _ _).weights false + 1 / 4) -
              (law _ _).weights false = _
            rw [law_false, law_false, law_false]
            ring
          · change (law _ _).weights true + ς * (1 / 2 * (law _ _).weights true + 1 / 4) -
              (law _ _).weights true = _
            rw [law_true, law_true, law_true]
            ring
      intro a
      refine HasDerivAt.hasDerivWithinAt ?_
      change HasDerivAt _ ((game.toClassGame.targetState (fun _ => ς) (y t) 0).weights a - _) t
      rw [h₁]
      cases a
      · refine ((hsin t).const_sub (1 / 2)).congr_of_eventuallyEq
          (.of_forall fun s => law_false _ _) |>.congr_deriv ?_
        change _ = (law _ _).weights false - (law _ _).weights false
        rw [law_false, law_false]
        ring
      · refine ((hsin t).const_add (1 / 2)).congr_of_eventuallyEq
          (.of_forall fun s => law_true _ _) |>.congr_deriv ?_
        change _ = (law _ _).weights true - (law _ _).weights true
        rw [law_true, law_true]
        ring
    · have hs' : |-(r * Real.sin (ς / 2 * t))| ≤ r := (abs_neg _).trans_le (hs t)
      have h₁ : game.toClassGame.targetState (fun _ => ς) (y t) 1 = law _ (hb (hc t) hs') :=
        targetState_eq (c := ς / 2) (fun b => expectedPayoff_one (y t) b) fun b => by
          cases b
          · change (law _ _).weights false + ς * (1 / 2 * (law _ _).weights true + 1 / 4) -
              (law _ _).weights false = _
            rw [law_false, law_true, law_false]
            ring
          · change (law _ _).weights true + ς * (1 / 2 * (law _ _).weights false + 1 / 4) -
              (law _ _).weights true = _
            rw [law_true, law_false, law_true]
            ring
      intro a
      refine HasDerivAt.hasDerivWithinAt ?_
      change HasDerivAt _ ((game.toClassGame.targetState (fun _ => ς) (y t) 1).weights a - _) t
      rw [h₁]
      cases a
      · refine ((hcos t).const_sub (1 / 2)).congr_of_eventuallyEq
          (.of_forall fun s => law_false _ _) |>.congr_deriv ?_
        change _ = (law _ _).weights false - (law _ _).weights false
        rw [law_false, law_false]
        ring
      · refine ((hcos t).const_add (1 / 2)).congr_of_eventuallyEq
          (.of_forall fun s => law_true _ _) |>.congr_deriv ?_
        change _ = (law _ _).weights true - (law _ _).weights true
        rw [law_true, law_true]
        ring
  · have h₁ : Tendsto (fun t => 1 / 2 + r * Real.cos (ς / 2 * t)) atTop
        (𝓝 ((id (z 1) : StdSimplex ℝ Bool).weights true)) := by
      refine Tendsto.congr (fun t => law_true _ ((hc t).trans hr₁)) ?_
      exact ((StdSimplex.continuous_weights_apply ℝ (M := Bool) true).tendsto (z 1)).comp
        (((continuous_apply (1 : Fin 2)).tendsto z).comp hz)
    have hn : Tendsto (fun n : ℕ => (n : ℝ) * (2 * Real.pi) / (ς / 2)) atTop atTop :=
      ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const Real.two_pi_pos).atTop_div_const
        (half_pos hς)
    have h₂ := h₁.comp hn
    have h₃ := h₁.comp (tendsto_atTop_add_const_right atTop (Real.pi / (ς / 2)) hn)
    have e₁ (n : ℕ) : Real.cos (ς / 2 * ((n : ℝ) * (2 * Real.pi) / (ς / 2))) = 1 := by
      rw [mul_div_cancel₀ _ (half_pos hς).ne', Real.cos_nat_mul_two_pi]
    have e₂ (n : ℕ) : Real.cos (ς / 2 * ((n : ℝ) * (2 * Real.pi) / (ς / 2) + Real.pi / (ς / 2))) =
        -1 := by
      rw [← add_div, mul_div_cancel₀ _ (half_pos hς).ne', Real.cos_add_pi, Real.cos_nat_mul_two_pi]
    simp only [Function.comp_def, e₁] at h₂
    simp only [Function.comp_def, e₂] at h₃
    linarith [tendsto_nhds_unique h₂ tendsto_const_nhds, tendsto_nhds_unique h₃ tendsto_const_nhds]

/-- **Cross learning settles** for each step `l`, although no pure profile is an equilibrium. -/
theorem exists_far_le {l : ℝ} (hl : l ∈ Set.Ioc (0 : ℝ) 1) :
    ∃ C q : ℝ, 0 < q ∧ q < 1 ∧ ∀ (x : ∀ i, MixedStrategy (game.strategy i)) (t : ℕ), ∀ δ > 0,
      δ ≤ 1 → eventWeight (crossLaw game l x t) {y | ∀ a, ¬Close δ a y} ≤ C * q ^ t / √δ := by
  obtain ⟨C, q, hq₀, hq₁, h⟩ := Reinforcement.exists_far_le (τ := id)
    (ρ := fun a i => l * game.payoff a i) (fun a => ⟨a, rfl, .refl⟩) fun a i =>
      ⟨mul_pos hl.1 (payoff_mem a i).1,
        (mul_le_of_le_one_left (payoff_mem a i).1.le hl.2).trans_lt (payoff_mem a i).2⟩
  exact ⟨C, q, hq₀, hq₁, fun x t δ hδ hδ₁ => by simpa [crossLaw] using h x t δ hδ hδ₁⟩

end

end GameTheoryLib.Examples.CirclingPennies
