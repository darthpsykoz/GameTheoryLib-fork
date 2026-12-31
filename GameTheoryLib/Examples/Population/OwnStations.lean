module

public import GameTheoryLib.Examples.Population.BaseStations
public import GameTheoryLib.Population.BestResponse
public import GameTheoryLib.Population.ClassRevision
public import GameTheoryLib.Population.ClassStability

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Base stations and users in different places

There are `K` users in finitely many places, and each user chooses a base station. The user controls
the own power, so that the signal arrives at the station with the power `P`. If the gain from the
place `θ` to the station `s` is `g θ s`, then the user needs the power `P / g θ s`. The user pays
the price `α` for each unit of power. So the payoff is the rate at the station minus the costs of
the power. The rate depends on the number of users at the station, as in
`GameTheoryLib.Examples.BaseStations`.

There is an equilibrium, and all equilibria have the same loads of the stations. If all stations are
in use from each place at the start, then under the replicator dynamics, the loads converge to these
loads.

Now let there be as many places as stations, with the same number of users in each place. All
stations have the same noise, and each place has the best gain to its own station. Then all users
learn to use their own station. Without a price for the power, this is wrong, because there are many
equilibria, see `GameTheoryLib.Examples.PowerClasses`.

The replicator dynamics need some users at their own station at the start. If all users of each
place are together at one station, then they can stay there forever
(`exists_isReplicatorPath_stay`). This does not happen if the users compare the payoffs of all
stations. Then they learn to use their own station from each start
(`exists_forall_tendsto_own`). The same is true if they always change to a best station
(`exists_forall_tendsto_own_bestResponse`).

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), §3.5.3.2 for
several classes and §8.3.2 for the choice of a base station. The example is our own.
-/

namespace GameTheoryLib.Examples.OwnStations

@[expose] public section

open Convexity ClassGame Filter MathlibExtras Set
open scoped Topology

variable {Θ B : Type*} {σ : B → ℝ} {K P α : ℝ} {g : Θ → B → ℝ} {w : StdSimplex ℝ Θ}

/-- The payoff of a user is the rate at the station minus the costs of the own power. -/
noncomputable def game (σ : B → ℝ) (K P α : ℝ) (g : Θ → B → ℝ) (w : StdSimplex ℝ Θ) :
    ClassGame Θ fun _ => B :=
  loadGame w fun θ s z => BaseStations.rate σ K P s z + -(α * (P / g θ s))

private theorem abs_rate_sub_le (hσ : ∀ s, 0 < σ s) (hK : 0 < K) (hP : 0 < P) (s : B) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) : |BaseStations.rate σ K P s a - BaseStations.rate σ K P s b| ≤
      K * P ^ 2 / σ s ^ 2 * |a - b| := by
  wlog hab : a ≤ b generalizing a b
  · rw [abs_sub_comm, abs_sub_comm a]
    exact this hb ha (le_of_not_ge hab)
  have hs := hσ s
  have h₁ : 0 < σ s + K * a * P := by positivity
  have h₂ : 0 < σ s + K * b * P := by positivity
  have h₃ : σ s + K * a * P ≤ σ s + K * b * P := by gcongr
  have h₄ : P / (σ s + K * b * P) ≤ P / (σ s + K * a * P) := by gcongr
  have h₅ : 0 < P / (σ s + K * b * P) := by positivity
  have h₆ : 0 < P / (σ s + K * a * P) := by positivity
  have h₇ : BaseStations.rate σ K P s b ≤ BaseStations.rate σ K P s a :=
    Real.log_le_log (by linarith) (by linarith)
  rw [abs_of_nonneg (sub_nonneg.2 h₇), abs_of_nonpos (sub_nonpos.2 hab), BaseStations.rate,
    BaseStations.rate, ← Real.log_div (by positivity) (by positivity)]
  refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
  calc (1 + P / (σ s + K * a * P)) / (1 + P / (σ s + K * b * P)) - 1
      = (P / (σ s + K * a * P) - P / (σ s + K * b * P)) / (1 + P / (σ s + K * b * P)) := by
        rw [div_sub_one (by positivity)]
        ring
    _ ≤ P / (σ s + K * a * P) - P / (σ s + K * b * P) :=
        div_le_self (sub_nonneg.2 h₄) (by linarith)
    _ = K * P ^ 2 * (b - a) / ((σ s + K * a * P) * (σ s + K * b * P)) := by
        field_simp
        ring
    _ ≤ K * P ^ 2 * (b - a) / σ s ^ 2 := by
        rw [pow_two (σ s)]
        have : 0 ≤ b - a := sub_nonneg.2 hab
        have h₈ : σ s ≤ σ s + K * a * P := le_add_of_nonneg_right (by positivity)
        have h₉ : σ s ≤ σ s + K * b * P := le_add_of_nonneg_right (by positivity)
        gcongr
    _ = _ := by ring

private theorem exists_lipschitz [Finite B] (hσ : ∀ s, 0 < σ s) (hK : 0 < K) (hP : 0 < P) :
    ∃ C, ∀ s, ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1,
      |BaseStations.rate σ K P s a - BaseStations.rate σ K P s b| ≤ C * |a - b| := by
  have := Fintype.ofFinite B
  refine ⟨∑ s, K * P ^ 2 / σ s ^ 2, fun s a ha b hb => ?_⟩
  refine (abs_rate_sub_le hσ hK hP s ha.1 hb.1).trans
    (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
  exact Finset.single_le_sum (f := fun s => K * P ^ 2 / σ s ^ 2)
    (fun s _ => by have := hσ s; positivity) (Finset.mem_univ s)

private theorem continuousOn_rate (hσ : ∀ s, 0 < σ s) (hK : 0 < K) (hP : 0 < P) (s : B) :
    ContinuousOn (BaseStations.rate σ K P s) (Icc 0 1) := by
  refine (LipschitzOnWith.of_dist_le_mul (K := (K * P ^ 2 / σ s ^ 2).toNNReal)
    fun a ha b hb => ?_).continuousOn
  exact (abs_rate_sub_le hσ hK hP s ha.1 hb.1).trans
    (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _) (abs_nonneg _))

/-- The replicator dynamics have a path from each start. -/
theorem exists_isReplicatorPath [Finite Θ] [Finite B] (hσ : ∀ s, 0 < σ s) (hK : 0 < K) (hP : 0 < P)
    (x : Θ → StdSimplex ℝ B) : ∃ y, (game σ K P α g w).IsReplicatorPath y ∧ y 0 = x := by
  obtain ⟨C, hC⟩ := exists_lipschitz (B := B) hσ hK hP
  exact exists_isReplicatorPath_loadGame (fun θ s a ha b hb => by
    rw [add_sub_add_right_eq_sub]
    exact hC s a ha b hb) x

/-- **The loads converge to the loads of the equilibria.** There is an equilibrium, and all
equilibria have the same loads `z` of the stations. If all stations are in use from each place at
the start, then the loads converge to `z`. -/
theorem exists_forall_tendsto [Finite Θ] [Finite B] [Nonempty B] (hσ : ∀ s, 0 < σ s) (hK : 0 < K)
    (hP : 0 < P) (hw : ∀ θ, 0 < w.weights θ) :
    ∃ z, (∃ x, (game σ K P α g w).IsNashEquilibrium x) ∧
      (∀ x, (game σ K P α g w).IsNashEquilibrium x → w.iConvexComb x = z) ∧
      ∀ y, (game σ K P α g w).IsReplicatorPath y → (∀ θ s, 0 < (y 0 θ).weights s) →
        Tendsto (fun t => w.iConvexComb (y t)) atTop (𝓝 z) := by
  have hcont := fun s => continuousOn_rate (B := B) hσ hK hP s
  have hanti := BaseStations.strictAntiOn_rate (B := B) hσ hK hP
  obtain ⟨p, hp⟩ : ∃ p, (game σ K P α g w).IsNashEquilibrium p :=
    exists_isNashEquilibrium
      (continuous_payoff_loadGame fun θ s => (hcont s).add continuousOn_const)
  exact ⟨w.iConvexComb p, ⟨p, hp⟩,
    fun x hx => iConvexComb_eq_of_isNashEquilibrium hanti hx hp,
    fun y hy h₀ => hy.tendsto_loads hanti hcont hw hp fun θ s _ => h₀ θ s⟩

section Own

variable {σ₀ : ℝ} {g : B → B → ℝ}

/-- If the same number of users is in each place and all users are at their own station, then every
other station is worse. -/
theorem isStrictEquilibrium_own [Finite B] (hP : 0 < P) (hα : 0 < α) (hg : ∀ θ s, 0 < g θ s)
    (hown : ∀ θ s, s ≠ θ → g θ s < g θ θ) {w : StdSimplex ℝ B}
    (hw : ∀ θ ψ, w.weights θ = w.weights ψ) :
    (game (fun _ => σ₀) K P α g w).IsStrictEquilibrium fun θ => θ := by
  have hload (s : B) :
      (w.iConvexComb fun θ => (StdSimplex.single θ : StdSimplex ℝ B)).weights s = w.weights s := by
    classical
    have := Fintype.ofFinite B
    rw [weights_iConvexComb_apply, iConvexComb_eq_univ_sum, Finset.sum_eq_single s]
    · simp
    · intro θ _ hθ
      rw [StdSimplex.weights_single, Finsupp.single_eq_of_ne hθ.symm, mul_zero]
    · exact fun h => absurd (Finset.mem_univ s) h
  intro θ s hs
  simp only [game, loadGame, hload, hw s θ]
  have h₁ : α * (P / g θ θ) < α * (P / g θ s) :=
    mul_lt_mul_of_pos_left (div_lt_div_of_pos_left hP (hg θ s) (hown θ s hs)) hα
  rw [BaseStations.rate, BaseStations.rate]
  linarith

/-- **All users learn to use their own station.** Let all stations have the same noise, let the same
number of users be in each place, and let the gain from each place be best to the own station. Then
each path of the replicator dynamics on which some users of each place are at their own station at
the start converges to the state where all users are at their own station. -/
theorem tendsto_own [Finite B] (hσ₀ : 0 < σ₀) (hK : 0 < K) (hP : 0 < P) (hα : 0 < α)
    (hg : ∀ θ s, 0 < g θ s) (hown : ∀ θ s, s ≠ θ → g θ s < g θ θ) {w : StdSimplex ℝ B}
    (hw : ∀ θ ψ, w.weights θ = w.weights ψ) {y : ℝ → B → StdSimplex ℝ B}
    (hy : (game (fun _ => σ₀) K P α g w).IsReplicatorPath y)
    (h₀ : ∀ θ, 0 < (y 0 θ).weights θ) :
    Tendsto y atTop (𝓝 fun θ => .single θ) := by
  have hw₀ (θ : B) : 0 < w.weights θ := by
    obtain ⟨ψ, hψ⟩ := w.support_weights_nonempty
    rw [hw θ ψ]
    exact (w.weights_nonneg ψ).lt_of_ne (Finsupp.mem_support_iff.1 hψ).symm
  have hσ (s : B) : 0 < (fun _ => σ₀ : B → ℝ) s := hσ₀
  have := Fintype.ofFinite B
  refine (IsStrictEquilibrium.isGloballyEvolutionarilyStable
    (isStrictEquilibrium_own hP hα hg hown hw)
    (fun s => (BaseStations.strictAntiOn_rate hσ hK hP s).antitoneOn) hw₀).tendsto
    (continuous_payoff_loadGame fun θ s => (continuousOn_rate hσ hK hP s).add continuousOn_const)
    (fun θ => (hw₀ θ).le) hy fun θ s hs => ?_
  obtain rfl : s = θ := by
    by_contra h
    rw [StdSimplex.weights_single, Finsupp.single_eq_of_ne h] at hs
    exact lt_irrefl _ hs
  exact h₀ s

omit α σ₀ g in
/-- **Imitation can fail.** Let all users of the place `θ` be at the station `a θ` at the start.
Then there is a path of the replicator dynamics on which nobody ever moves. -/
theorem exists_isReplicatorPath_stay {σ : B → ℝ} {α : ℝ} {g : B → B → ℝ} {w : StdSimplex ℝ B}
    (a : B → B) :
    ∃ y, (game σ K P α g w).IsReplicatorPath y ∧ ∀ t, y t = fun θ => .single (a θ) :=
  ⟨_, isReplicatorPath_const_single a, fun _ => rfl⟩

/-- **Comparing users learn to use their own station from each start.** Let all stations have the
same noise, let the same number of users be in each place, and let the gain from each place be best
to the own station. The users compare the payoffs of two stations and change to the better one. The
rate is the difference to the power `γ θ ≥ 1` for the place `θ`. Then a path starts at each state,
and all paths converge to the state where all users are at their own station. -/
theorem exists_forall_tendsto_own [Fintype B] (hσ₀ : 0 < σ₀) (hK : 0 < K) (hP : 0 < P)
    (hα : 0 < α) (hg : ∀ θ s, 0 < g θ s) (hown : ∀ θ s, s ≠ θ → g θ s < g θ θ)
    {w : StdSimplex ℝ B} (hw : ∀ θ ψ, w.weights θ = w.weights ψ) {γ : B → ℝ} (hγ : ∀ θ, 1 ≤ γ θ)
    (x : B → StdSimplex ℝ B) :
    let ρ := perClass (fun θ H => H.comparisonRule (γ θ)) (game (fun _ => σ₀) K P α g w)
    (∃ y, ClassGame.IsRevisionPath ρ y ∧ y 0 = x) ∧
      ∀ y, ClassGame.IsRevisionPath ρ y → Tendsto y atTop (𝓝 fun θ => .single θ) := by
  intro ρ
  have hw₀ (θ : B) : 0 < w.weights θ := by
    obtain ⟨ψ, hψ⟩ := w.support_weights_nonempty
    rw [hw θ ψ]
    exact (w.weights_nonneg ψ).lt_of_ne (Finsupp.mem_support_iff.1 hψ).symm
  have hσ (s : B) : 0 < (fun _ => σ₀ : B → ℝ) s := hσ₀
  have hγ₀ (θ : B) : 0 < γ θ := one_pos.trans_le (hγ θ)
  obtain ⟨C, hC⟩ := exists_lipschitz (B := B) hσ hK hP
  have hlip := isLipschitzOnStates_payoff_loadGame (w := w)
    (c := fun θ s z => BaseStations.rate (fun _ => σ₀) K P s z + -(α * (P / g θ s)))
    fun θ s a ha b hb => by
      rw [add_sub_add_right_eq_sub]
      exact hC s a ha b hb
  refine ⟨exists_isRevisionPath (fun θ => isLipschitzOnStates_comparisonRule hlip (hγ θ) θ)
    (fun x θ b a => Real.rpow_nonneg (le_max_left _ _) _) x, fun y hy => ?_⟩
  refine hy.tendsto_of_loadGame (φ := id) (fun s => continuousOn_rate hσ hK hP s) hw₀
    (continuous_drift fun θ => continuous_comparisonRule (fun θ s => (hlip θ s).continuous)
      (hγ₀ θ).le θ)
    (hasPositiveCorrelation_perClass fun θ _ =>
      PopulationGame.hasPositiveCorrelation_comparisonRule (hγ₀ θ))
    (hasNashStationarity_comparisonRule hγ₀) continuous_id fun z hz => ?_
  exact ((isStrictEquilibrium_own hP hα hg hown hw).isGloballyEvolutionarilyStable
    (fun s => (BaseStations.strictAntiOn_rate hσ hK hP s).antitoneOn) hw₀).eq_of_isNashEquilibrium
      hw₀ hz

/-- **Best responses lead to the own station from each start.** Let all stations have the same
noise, let the same number of users be in each place, and let the gain from each place be best to
the own station. Then a path of the best response dynamics starts at each state, and all paths
converge to the state where all users are at their own station. -/
theorem exists_forall_tendsto_own_bestResponse [Finite B] (hσ₀ : 0 < σ₀) (hK : 0 < K) (hP : 0 < P)
    (hα : 0 < α) (hg : ∀ θ s, 0 < g θ s) (hown : ∀ θ s, s ≠ θ → g θ s < g θ θ)
    {w : StdSimplex ℝ B} (hw : ∀ θ ψ, w.weights θ = w.weights ψ) (x : B → StdSimplex ℝ B) :
    (∃ y, (game (fun _ => σ₀) K P α g w).IsBestResponsePath y ∧ y 0 = x) ∧
      ∀ y, (game (fun _ => σ₀) K P α g w).IsBestResponsePath y →
        Tendsto y atTop (𝓝 fun θ => .single θ) := by
  have := Fintype.ofFinite B
  have hw₀ (θ : B) : 0 < w.weights θ := by
    obtain ⟨ψ, hψ⟩ := w.support_weights_nonempty
    rw [hw θ ψ]
    exact (w.weights_nonneg ψ).lt_of_ne (Finsupp.mem_support_iff.1 hψ).symm
  have hσ (s : B) : 0 < (fun _ => σ₀ : B → ℝ) s := hσ₀
  obtain ⟨C, hC⟩ := exists_lipschitz (B := B) hσ hK hP
  refine ⟨exists_isBestResponsePath_loadGame (fun θ s a ha b hb => by
    rw [add_sub_add_right_eq_sub]
    exact hC s a ha b hb) x, fun y hy => ?_⟩
  exact hy.tendsto_of_loadGame (φ := id) (fun s => continuousOn_rate hσ hK hP s) hw₀ continuous_id
    fun z hz => ((isStrictEquilibrium_own hP hα hg hown hw).isGloballyEvolutionarilyStable
      (fun s => (BaseStations.strictAntiOn_rate hσ hK hP s).antitoneOn)
        hw₀).eq_of_isNashEquilibrium hw₀ hz

end Own

end

end GameTheoryLib.Examples.OwnStations
