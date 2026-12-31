module

public import GameTheoryLib.Repeated.LongRun.Defs

import GameTheoryLib.MathlibExtras.AbelAverage
import GameTheoryLib.Repeated.Discounted.MixedBlock
import GameTheoryLib.Repeated.Finite.FolkTheorem
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One plan for all patient players or for all long games

A uniform equilibrium is only almost an equilibrium of the discounted games and of the games with a
fixed number of rounds. Is there one plan that is exactly an equilibrium of all these games?

For patient players there is, with almost no loss. Each feasible payoff vector that gives everybody
more than the minmax value is the limit of the payoffs of such a plan. The loss from a punishment
lasts forever, so it is larger than any gain if the discount factor is close to one.

For a fixed number of rounds, this is different. There are no punishments after the last round. If a
plan is made for all long games, then each late round is the last one of some game. So from some
round on, an equilibrium of the stage game is played in every round, and the payoffs are mixtures of
such equilibria.
-/

namespace GameTheoryLib

public section

open Filter StrategicGame Topology

variable {N : Type*} [DecidableEq N] {S : StrategicGame N ℝ} {v : N → ℝ}

namespace StrategicGame

/-- If the sums follow a line, then the averages converge to its slope. -/
private theorem tendsto_average {r : ℕ → ℝ} {c D : ℝ}
    (h : ∀ n : ℕ, |∑ t ∈ Finset.range n, r t - n * c| ≤ D) :
    Tendsto (fun n : ℕ => (∑ t ∈ Finset.range n, r t) / n) atTop (𝓝 c) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (.of_forall fun T => norm_nonneg _) ?_
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => D / n) _ _)
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  rw [Real.norm_eq_abs, div_sub' hn'.ne', abs_div, abs_of_pos hn']
  exact div_le_div_of_nonneg_right (h n) hn'.le

/-! ### Patient players -/

omit [DecidableEq N] in
/-- The path of play does not depend on the discount factor. -/
private theorem outcome_eq (σ : S.ForeverProfile) {δ : ℝ} (h₀ : 0 ≤ δ) (h₁ : δ < 1) (t : ℕ) :
    (S.repeated δ h₀ h₁).outcome σ t = S.play (T := 0) σ t := by
  have h (t : ℕ) : (S.repeated δ h₀ h₁).playHistory σ t =
      (S.repeated 0 le_rfl zero_lt_one).playHistory σ t := by
    induction t with
    | zero => rfl
    | succ t ih =>
      simp only [RepeatedGame.playHistory]
      rw [ih]
      rfl
  exact congrArg ((S.repeated δ h₀ h₁).action σ) (h t)

/-- A gain that is followed by losses is not worth it for patient players. The discount factor
depends only on the constants. -/
private theorem discountedAverage_le_of_loss {δ c K M : ℝ} (h₀ : 0 ≤ δ) (h₁ : δ < 1)
    (hδ : (1 - δ) * (K + c) ≤ c) {r s : ℕ → ℝ} (hr : ∀ t, |r t| ≤ M) (hs : ∀ t, |s t| ≤ M) {k : ℕ}
    (hbefore : ∀ t < k, r t = s t)
    (h : ∀ n : ℕ, ∑ t ∈ Finset.range n, (r (k + t) - s (k + t)) ≤ (n : ℝ) * (-c) + (K + c)) :
    MathlibExtras.discountedAverage δ r ≤ MathlibExtras.discountedAverage δ s := by
  induction k generalizing r s with
  | zero =>
    have hle := MathlibExtras.discountedAverage_le_of_sum_le h₀ h₁ (c := -c) (K := K + c)
      (r := fun t => r t - s t) (M := M + M)
      (fun t => (abs_sub _ _).trans (add_le_add (hr t) (hs t))) (by simpa using h)
    have hsub : MathlibExtras.discountedAverage δ (fun t => r t - s t) =
        MathlibExtras.discountedAverage δ r - MathlibExtras.discountedAverage δ s := by
      rw [← ((MathlibExtras.hasSum_discountedAverage h₀ h₁ hr).sub
          (MathlibExtras.hasSum_discountedAverage h₀ h₁ hs)).tsum_eq,
        ← (MathlibExtras.hasSum_discountedAverage h₀ h₁ (r := fun t => r t - s t) (M := M + M)
          (fun t => (abs_sub _ _).trans (add_le_add (hr t) (hs t)))).tsum_eq]
      simp only [mul_sub]
    linarith
  | succ k ih =>
    rw [MathlibExtras.discountedAverage_eq h₀ h₁ hr, MathlibExtras.discountedAverage_eq h₀ h₁ hs,
      hbefore 0 k.succ_pos]
    have := ih (r := fun t => r (t + 1)) (s := fun t => s (t + 1)) (fun t => hr _) (fun t => hs _)
      (fun t ht => hbefore _ (Nat.succ_lt_succ ht)) fun n => by
        simpa only [Nat.add_right_comm k _ 1] using h n
    gcongr

/-- **One plan for all patient players.** Each feasible payoff vector that gives everybody more than
the minmax value is the limit of the payoffs of one plan. This plan is an equilibrium of the
discounted game for all discount factors close to one. The plan does not depend on the discount
factor, and players gain nothing at all from a deviation.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Theorem 13.29, where the limit is only
close to the given payoff vector. Here the actions are pure. -/
theorem exists_forall_patient_isNashEquilibrium [Finite N] (hb : ∀ i, S.BoundedPayoff i)
    (hv : v ∈ S.feasiblePayoffs) (hm : ∀ i, S.pureMinmax i < v i) :
    ∃ σ : S.ForeverProfile,
      (∀ᶠ δ in 𝓝[<] (1 : ℝ), ∀ (h₀ : 0 ≤ δ) (h₁ : δ < 1),
        (S.repeated δ h₀ h₁).IsNashEquilibrium σ) ∧
      ∀ i, Tendsto (fun δ => (S.repeated 0 le_rfl zero_lt_one).payoffAt δ σ i) (𝓝[<] 1)
        (𝓝 (v i)) := by
  let := Fintype.ofFinite N
  obtain ⟨y, hy⟩ := FinitelyRepeated.exists_path hv
  have hS : Nonempty S.Profile := ⟨y 0⟩
  choose p d hd hp using fun i => exists_punishment_of_pureMinmax_lt (hb i) (hm i)
  choose M hM using hb
  let σ := FinitelyRepeated.plan y ⊤ (fun i _ => p i) 0
  have hσ (t : ℕ) : S.play σ t = y t := FinitelyRepeated.play_plan t
  refine ⟨σ, ?_, fun i => ?_⟩
  · suffices ∀ i, ∀ᶠ δ in 𝓝[<] (1 : ℝ), ∀ (h₀ : 0 ≤ δ) (h₁ : δ < 1)
        (τ : (S.finitelyRepeated 0).strategy i),
        MathlibExtras.discountedAverage δ (fun t => S.payoff (S.play (deviate σ i τ) t) i) ≤
          MathlibExtras.discountedAverage δ (fun t => S.payoff (S.play σ t) i) by
      filter_upwards [eventually_all.2 this] with δ h h₀ h₁ i τ
      have heq (ρ : S.ForeverProfile) : (S.repeated δ h₀ h₁).payoffAt δ ρ i =
          MathlibExtras.discountedAverage δ fun t => S.payoff (S.play (T := 0) ρ t) i :=
        congrArg _ (funext fun t => congrArg (S.payoff · i) (outcome_eq ρ h₀ h₁ t))
      exact (heq _).trans_le ((h i h₀ h₁ τ).trans_eq (heq σ).symm)
    intro i
    set D := ((Fintype.card N : ℝ) + 1) ^ 2 * M i
    set c := v i - d i
    have hc : 0 < c := sub_pos.2 (hd i)
    have hlim : Tendsto (fun δ : ℝ => (1 - δ) * (2 * M i + 2 * D + c)) (𝓝[<] 1) (𝓝 0) := by
      have : Continuous fun δ : ℝ => (1 - δ) * (2 * M i + 2 * D + c) := by fun_prop
      simpa using (this.tendsto 1).mono_left nhdsWithin_le_nhds
    filter_upwards [hlim.eventually (gt_mem_nhds hc)] with δ hδ h₀ h₁ τ
    rcases FinitelyRepeated.play_deviate_plan (x := y) (C := ⊤) (p := fun i _ => p i) (T := 0) i τ
      with h | ⟨k, -, hbefore, -, hafter⟩
    · refine le_of_eq (congrArg _ (funext fun t => ?_))
      rw [hσ, ← h t (ENat.natCast_lt_top t)]
    · refine discountedAverage_le_of_loss h₀ h₁ hδ.le (fun t => hM i _) (fun t => hM i _)
        (fun t ht => by rw [hσ, ← hbefore t ht]) fun n => ?_
      have hpath (n : ℕ) : (n : ℝ) * v i - 2 * D ≤
          ∑ t ∈ Finset.range n, S.payoff (y (k + t)) i := by
        have h₂ := (abs_le.1 (hy i (M i) (hM i) (k + n))).1
        have h₃ := (abs_le.1 (hy i (M i) (hM i) k)).2
        rw [Finset.sum_range_add] at h₂
        push_cast at h₂
        linarith
      simp only [hσ, Finset.sum_sub_distrib]
      cases n with
      | zero =>
        have hM₀ : 0 ≤ M i := (abs_nonneg _).trans (hM i (y 0))
        have : 0 ≤ D := by positivity
        simp only [Finset.range_zero, Finset.sum_empty, sub_self, Nat.cast_zero, zero_mul, zero_add]
        positivity
      | succ n =>
        have h₄ : ∑ t ∈ Finset.range n, S.payoff (S.play (deviate σ i τ) (k + (t + 1))) i ≤
            n * d i := by
          refine (Finset.sum_le_card_nsmul _ _ (d i) fun t _ => ?_).trans_eq (by simp)
          obtain ⟨b, hb⟩ := hafter (k + (t + 1)) (by omega)
          exact (congrArg (fun a => S.payoff a i) hb).trans_le (hp i b)
        have h₅ := (abs_le.1 (hM i (S.play (deviate σ i τ) (k + 0)))).2
        have h₆ := (abs_le.1 (hM i (y 0))).1
        have h₇ := hpath (n + 1)
        have h₈ : d i ≤ v i := (hd i).le
        have h₉ : |v i| ≤ M i := abs_le_of_mem_feasiblePayoffs (hM i) hv
        rw [Finset.sum_range_succ' (fun t => S.payoff (S.play (deviate σ i τ) (k + t)) i)]
        push_cast at h₇ ⊢
        linarith [(abs_le.1 h₉).1]
  · refine MathlibExtras.tendsto_discountedAverage (fun t => hM i _)
      ((tendsto_average (hy i (M i) (hM i))).congr fun n => ?_)
    exact congrArg (· / (n : ℝ)) (Finset.sum_congr rfl fun t _ => by rw [← hσ t]; rfl)

/-! ### A fixed number of rounds -/

/-- In every equilibrium, the last round is an equilibrium of the stage game. -/
theorem _root_.GameTheoryLib.FinitelyRepeated.isNashEquilibrium_play_last {T : ℕ}
    {σ : (S.finitelyRepeated (T + 1)).Profile}
    (hσ : (S.finitelyRepeated (T + 1)).IsNashEquilibrium σ) :
    S.IsNashEquilibrium (S.play σ T) := by
  intro i b
  let τ : (S.finitelyRepeated (T + 1)).strategy i := fun s h =>
    if hs : s = T then b else σ i s h
  have hbefore (s : ℕ) (hs : s < T) : S.play (deviate σ i τ) s = S.play σ s := by
    induction s using Nat.strong_induction_on with
    | _ s ih =>
      rw [FinitelyRepeated.play_deviate, FinitelyRepeated.play_eq σ s]
      have hh : (fun k : Fin s => S.play (deviate σ i τ) k) = fun k : Fin s => S.play σ k :=
        funext fun k => ih k k.2 (k.2.trans hs)
      rw [hh]
      simp only [τ, hs.ne, ↓reduceDIte]
      exact Function.update_eq_self i _
  have hlast : S.play (deviate σ i τ) T = deviate (S.play σ T) i b := by
    rw [FinitelyRepeated.play_deviate, FinitelyRepeated.play_eq σ T]
    have hh : (fun k : Fin T => S.play (deviate σ i τ) k) = fun k : Fin T => S.play σ k :=
      funext fun k => hbefore k k.2
    rw [hh]
    simp only [τ, ↓reduceDIte]
  have h := hσ i τ
  rw [FinitelyRepeated.payoff_eq, FinitelyRepeated.payoff_eq,
    div_le_div_iff_of_pos_right (by positivity), Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_congr rfl fun s hs => by rw [hbefore s (Finset.mem_range.1 hs)], hlast] at h
  linarith

/-- **One plan for all long games plays equilibria of the stage game.** If a plan is an equilibrium
for each number of rounds from some number on, then every round from some round on is an equilibrium
of the stage game.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Exercise 13.51, for pure actions. -/
theorem eventually_isNashEquilibrium_play {σ : S.ForeverProfile}
    (h : ∀ᶠ T in atTop, (S.finitelyRepeated T).IsNashEquilibrium σ) :
    ∀ᶠ t in atTop, S.IsNashEquilibrium (S.play (T := 0) σ t) :=
  ((tendsto_add_atTop_nat 1).eventually h).mono fun _ hT =>
    FinitelyRepeated.isNashEquilibrium_play_last hT

/-- If an equilibrium of the stage game is played in each round, whatever happened before, then
this is an equilibrium for every number of rounds. -/
private theorem isNashEquilibrium_of_forall {y : ℕ → S.Profile}
    (hy : ∀ t, S.IsNashEquilibrium (y t)) {T : ℕ} :
    (S.finitelyRepeated T).IsNashEquilibrium fun i t _ => y t i := by
  let σ : (S.finitelyRepeated T).Profile := fun i t _ => y t i
  have hσ (t : ℕ) : S.play σ t = y t := FinitelyRepeated.play_eq σ t
  suffices (S.finitelyRepeated T).IsNashEquilibrium σ from this
  intro i τ
  rw [FinitelyRepeated.payoff_eq, FinitelyRepeated.payoff_eq]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun t _ => ?_) (Nat.cast_nonneg T)
  rw [FinitelyRepeated.play_deviate, hσ]
  exact hy t i _

/-- **The payoffs of one plan for all long games.** For finitely many action profiles, these are the
mixtures of equilibrium payoffs of the stage game. So for exact equilibria, there is no folk
theorem.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), §13.8, after Definition 13.30, for pure
actions. -/
theorem exists_forall_long_isNashEquilibrium_iff [Finite N] [Finite S.Profile] :
    (∃ σ : S.ForeverProfile, (∀ᶠ T in atTop, (S.finitelyRepeated T).IsNashEquilibrium σ) ∧
      ∀ i, Tendsto (fun T => (S.finitelyRepeated T).payoff σ i) atTop (𝓝 (v i))) ↔
      v ∈ convexHull ℝ (S.payoff '' {a | S.IsNashEquilibrium a}) := by
  constructor
  · rintro ⟨σ, hσ, hlim⟩
    obtain ⟨T₀, hT₀⟩ := eventually_atTop.1 (eventually_isNashEquilibrium_play hσ)
    have hcl : IsClosed (convexHull ℝ (S.payoff '' {a | S.IsNashEquilibrium a})) :=
      ((Set.toFinite _).image _).isClosed_convexHull ℝ
    let z (n : ℕ) : N → ℝ :=
      ∑ t ∈ Finset.range n, (n : ℝ)⁻¹ • S.payoff (S.play (T := 0) σ (T₀ + t))
    refine hcl.mem_of_tendsto (f := z) (b := atTop) (tendsto_pi_nhds.2 fun i => ?_) ?_
    · set C := ∑ t ∈ Finset.range T₀, S.payoff (S.play (T := 0) σ t) i
      have h₁ : Tendsto (fun n : ℕ => (S.finitelyRepeated (n + T₀)).payoff σ i) atTop (𝓝 (v i)) :=
        (hlim i).comp (tendsto_add_atTop_nat T₀)
      have h₂ (K : ℝ) : Tendsto (fun n : ℕ => K / n) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      have h₃ := (h₁.mul ((h₂ T₀).const_add 1)).sub (h₂ C)
      rw [add_zero, mul_one, sub_zero] at h₃
      refine h₃.congr' ((eventually_gt_atTop 0).mono fun n hn => ?_)
      have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
      have hpay : (S.finitelyRepeated (n + T₀)).payoff σ i =
          (C + ∑ t ∈ Finset.range n, S.payoff (S.play (T := 0) σ (T₀ + t)) i) / (n + T₀ : ℕ) := by
        rw [← Finset.sum_range_add, Nat.add_comm T₀ n]
        rfl
      simp only [z, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
      rw [hpay]
      push_cast
      field_simp
      ring
    · filter_upwards [eventually_ne_atTop 0] with n hn
      exact (convex_convexHull ℝ _).sum_mem (fun _ _ => by positivity) (by simp [hn])
        fun t _ => subset_convexHull ℝ _ ⟨_, hT₀ _ (Nat.le_add_right _ _), rfl⟩
  · intro hv
    let := Fintype.ofFinite N
    obtain ⟨y, hyA, hy⟩ := FinitelyRepeated.exists_path_of_mem_convexHull hv
    let σ : S.ForeverProfile := fun i t _ => y t i
    have hσ {T : ℕ} (t : ℕ) : S.play (T := T) σ t = y t := FinitelyRepeated.play_eq (T := T) σ t
    refine ⟨σ, .of_forall fun T => isNashEquilibrium_of_forall hyA, fun i => ?_⟩
    obtain ⟨M, hM⟩ := S.boundedPayoff_of_finite i
    refine (tendsto_average (hy i M hM)).congr fun n => ?_
    exact congrArg (· / (n : ℝ)) (Finset.sum_congr rfl fun t _ => by rw [← hσ (T := n) t]; rfl)

end StrategicGame

end

end GameTheoryLib
