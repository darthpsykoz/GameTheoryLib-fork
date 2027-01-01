module

public import GameTheoryLib.MathlibExtras.DiscountedTrajectory
public import GameTheoryLib.Repeated.Approachability.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import GameTheoryLib.MathlibExtras.StdSimplex
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Reputation

A patient player meets a new opponent at each date. The opponents see all earlier actions, but they
do not know the type of the patient player. The normal type maximizes a discounted payoff. Another
type always plays one action `u`, whatever happens.

If the patient player always plays `u`, then the opponents must soon expect `u`: each surprise
makes the type that always plays `u` much more likely, so there are only a few surprises. After
that, each opponent chooses a best reply to `u`. So in each equilibrium, a patient normal type gets
almost the payoff of a player who can commit to `u` (`exists_forall_le_longPayoff`). The other types
can play in any way.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), §15.3, after Fudenberg and
Levine (1989).
-/

namespace GameTheoryLib

public section

open Convexity MathlibExtras VectorGame

/-- A game between one patient player, who chooses in `U`, and a sequence of opponents, who choose
in `W`. The type of the patient player is drawn from `Ω` once. Only the payoff of the normal type
matters, because the other types are not assumed to maximize anything.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), §15.2. -/
structure ReputationGame (Ω U W : Type*) where
  /-- The payoff of the normal type of the patient player at one date. -/
  payoff : U → W → ℝ
  /-- The payoff of the opponent at this date. -/
  shortPayoff : U → W → ℝ
  /-- What the opponents believe about the type at the start. -/
  prior : StdSimplex ℝ Ω

namespace ReputationGame

variable {Ω U W : Type*} (G : ReputationGame Ω U W)

/-- The probability that a strategy of the patient player chooses the actions in a history, if the
opponents choose their actions in this history. -/
@[expose] def likelihood (ρ : Strategy U W U) : {t : ℕ} → (Fin t → U × W) → ℝ
  | 0, _ => 1
  | t + 1, h => likelihood ρ (Fin.init h) * (ρ t (Fin.init h)).weights (h (Fin.last t)).1

/-- The opponents choose their actions in this history with a positive probability, if the patient
player chooses the actions in this history. -/
@[expose] def Reached (τ : Strategy U W W) : {t : ℕ} → (Fin t → U × W) → Prop
  | 0, _ => True
  | t + 1, h => Reached τ (Fin.init h) ∧ (τ t (Fin.init h)).weights (h (Fin.last t)).2 ≠ 0

/-- The probability of the actions of the patient player in a history, before the type is known. -/
@[expose] noncomputable def weight (σ : Ω → Strategy U W U) {t : ℕ} (h : Fin t → U × W) : ℝ :=
  G.prior.iConvexComb fun ω => likelihood (σ ω) h

/-- The expected value of `f` at the next action of the patient player, times the weight of the
history. All types count with their likelihoods, as in Bayes' rule. -/
@[expose] noncomputable def forecast (σ : Ω → Strategy U W U) {t : ℕ} (h : Fin t → U × W)
    (f : U → ℝ) : ℝ :=
  G.prior.iConvexComb fun ω => likelihood (σ ω) h * (σ ω t h).iConvexComb f

open Classical in
/-- The probability of the action `u` after a history, as the opponents see it.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), (15.3.1). -/
@[expose] noncomputable def chance (σ : Ω → Strategy U W U) {t : ℕ} (h : Fin t → U × W) (u : U) :
    ℝ :=
  G.forecast σ h (fun u' => if u' = u then 1 else 0) / G.weight σ h

/-- The opponents only choose actions that are optimal for their beliefs. This only matters after
histories with a positive probability. After other histories of the patient player, both sides of
the inequality are zero.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), Definition 15.3.1. -/
@[expose] def IsShortOptimal (σ : Ω → Strategy U W U) (τ : Strategy U W W) : Prop :=
  ∀ (t : ℕ) (h : Fin t → U × W), Reached τ h → ∀ w, (τ t h).weights w ≠ 0 → ∀ w',
    G.forecast σ h (G.shortPayoff · w') ≤ G.forecast σ h (G.shortPayoff · w)

/-- The normalized discounted payoff of the normal type. -/
@[expose] noncomputable def longPayoff [Finite U] [Finite W] (δ : ℝ) (ρ : Strategy U W U)
    (τ : Strategy U W W) : ℝ :=
  Trajectory.expectedSum δ (playDist ρ τ) fun _ _ a => (1 - δ) * G.payoff a.1 a.2

/-- A Nash equilibrium in which `ω₀` is the normal type. The other types play their given
strategies.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), Definition 15.3.1. -/
@[expose] def IsNashEquilibrium [Finite U] [Finite W] (δ : ℝ) (ω₀ : Ω) (σ : Ω → Strategy U W U)
    (τ : Strategy U W W) : Prop :=
  G.IsShortOptimal σ τ ∧ ∀ ρ, G.longPayoff δ ρ τ ≤ G.longPayoff δ (σ ω₀) τ

/-- Play the action `u` at each date. -/
@[expose] noncomputable def always (u : U) : Strategy U W U := fun _ _ => .single u

/-- The action `w` is a best reply to the mixed action `α`. -/
@[expose] def IsBestReply (α : StdSimplex ℝ U) (w : W) : Prop :=
  ∀ w', α.iConvexComb (G.shortPayoff · w') ≤ α.iConvexComb (G.shortPayoff · w)

/-! ### Beliefs -/

variable {σ : Ω → Strategy U W U} {τ : Strategy U W W} {t : ℕ}

@[simp]
theorem likelihood_snoc (ρ : Strategy U W U) (h : Fin t → U × W) (a : U × W) :
    likelihood ρ (Fin.snoc h a : Fin (t + 1) → U × W) = likelihood ρ h * (ρ t h).weights a.1 := by
  simp [likelihood]

@[simp]
theorem reached_snoc (h : Fin t → U × W) (a : U × W) :
    Reached τ (Fin.snoc h a : Fin (t + 1) → U × W) ↔ Reached τ h ∧ (τ t h).weights a.2 ≠ 0 := by
  simp [Reached]

private theorem weights_le_one (p : StdSimplex ℝ U) (u : U) : p.weights u ≤ 1 := by
  classical
  have h := iConvexComb_ite p u 1
  rw [mul_one] at h
  rw [← h]
  refine (iConvexComb_mono (g := fun _ => 1) fun i _ => ?_).trans_eq (iConvexComb_const _ _)
  split_ifs <;> norm_num

/-- Likelihoods are not negative. -/
theorem likelihood_nonneg (ρ : Strategy U W U) :
    ∀ {t : ℕ} (h : Fin t → U × W), 0 ≤ likelihood ρ h
  | 0, _ => zero_le_one
  | _ + 1, _ => mul_nonneg (likelihood_nonneg ρ _) ((ρ _ _).weights_nonneg _)

private theorem likelihood_le_one (ρ : Strategy U W U) :
    ∀ {t : ℕ} (h : Fin t → U × W), likelihood ρ h ≤ 1
  | 0, _ => le_rfl
  | _ + 1, _ => (mul_le_of_le_one_left ((ρ _ _).weights_nonneg _) (likelihood_le_one ρ _)).trans
      (weights_le_one _ _)

/-- A type that always plays `u` never leaves the histories in which `u` is always played. -/
theorem likelihood_always {u : U} :
    ∀ {t : ℕ} {h : Fin t → U × W}, (∀ i, (h i).1 = u) → likelihood (always u) h = 1
  | 0, _, _ => rfl
  | _ + 1, h, hu => by
    have h₁ : likelihood (always u) (Fin.init h) = 1 :=
      likelihood_always fun i => hu (Fin.castSucc i)
    simp [likelihood, h₁, always, hu]

/-- The weight of a history is a probability. -/
theorem weight_le_one (h : Fin t → U × W) : G.weight σ h ≤ 1 :=
  (iConvexComb_mono (g := fun _ => 1) fun _ _ => likelihood_le_one _ h).trans_eq
    (iConvexComb_const _ _)

/-- As long as `u` is played, the weight of the history is at least the probability of the type that
always plays `u`. -/
theorem prior_le_weight {ω : Ω} {u : U} (hω : σ ω = always u) {h : Fin t → U × W}
    (hu : ∀ i, (h i).1 = u) : G.prior.weights ω ≤ G.weight σ h := by
  classical
  have h₁ := iConvexComb_ite G.prior ω 1
  rw [mul_one] at h₁
  rw [← h₁]
  refine iConvexComb_mono fun i _ => ?_
  split_ifs with hi
  · rw [hi, hω, likelihood_always hu]
  · exact likelihood_nonneg _ h

/-- The opponents predict a mixed action, and the chance of `u` is its weight at `u`. -/
theorem exists_forecast_eq {h : Fin t → U × W} (hw : 0 < G.weight σ h) :
    ∃ α : StdSimplex ℝ U, (∀ f, G.forecast σ h f = G.weight σ h * α.iConvexComb f) ∧
      ∀ u, α.weights u = G.chance σ h u := by
  classical
  obtain ⟨q, hq⟩ := exists_mul_iConvexComb_eq G.prior (L := fun ω => likelihood (σ ω) h)
    fun _ => likelihood_nonneg _ h
  have hf (f : U → ℝ) : G.forecast σ h f =
      G.weight σ h * (q.iConvexComb fun ω => σ ω t h).iConvexComb f := by
    rw [← iConvexComb_assoc]
    exact (hq _).symm
  refine ⟨q.iConvexComb fun ω => σ ω t h, hf, fun u => ?_⟩
  have h₁ := iConvexComb_ite (q.iConvexComb fun ω => σ ω t h) u 1
  rw [mul_one] at h₁
  rw [chance, hf, mul_div_cancel_left₀ _ hw.ne', ← h₁]

/-- **Bayes' rule.** The next action multiplies the weight by its chance.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), (15.3.3). -/
theorem weight_snoc {h : Fin t → U × W} (hw : 0 < G.weight σ h) (a : U × W) :
    G.weight σ (Fin.snoc h a : Fin (t + 1) → U × W) = G.weight σ h * G.chance σ h a.1 := by
  classical
  rw [chance, mul_div_cancel₀ _ hw.ne', forecast, weight]
  refine iConvexComb_congr fun ω _ => ?_
  have h₁ := iConvexComb_ite (σ ω t h) a.1 1
  rw [mul_one] at h₁
  rw [likelihood_snoc, ← h₁]

/-- While `u` is played, each surprise makes the history less likely by a factor of at most `ζ`. So
the number `k` of surprises satisfies `μ ≤ ζ ^ k`, where `μ` is the probability of the type that
always plays `u`. -/
theorem prior_le_pow {ω : Ω} {u : U} (hω : σ ω = always u) (hp : 0 < G.prior.weights ω) {ζ : ℝ}
    (hζ : 0 ≤ ζ) {x : ℕ → U × W} (hx : ∀ n, (x n).1 = u) (s : Finset ℕ)
    (hs : ∀ n ∈ s, G.chance σ (Trajectory.past n x) u ≤ ζ) : G.prior.weights ω ≤ ζ ^ s.card := by
  have hw (n : ℕ) : 0 < G.weight σ (Trajectory.past n x) :=
    hp.trans_le (G.prior_le_weight hω fun _ => hx _)
  have hstep (n : ℕ) : G.weight σ (Trajectory.past (n + 1) x) =
      G.weight σ (Trajectory.past n x) * G.chance σ (Trajectory.past n x) u := by
    rw [← hx n, ← G.weight_snoc (hw n)]
    congr 1
    funext i
    refine Fin.lastCases ?_ (fun i => ?_) i <;> simp [Trajectory.past]
  have key (n : ℕ) : G.weight σ (Trajectory.past n x) ≤ ζ ^ {m ∈ s | m < n}.card := by
    induction n with
    | zero => simpa using G.weight_le_one _
    | succ n ih =>
      have hc : G.chance σ (Trajectory.past n x) u ≤ 1 := by
        have h₁ := hstep n
        obtain ⟨α, -, hα⟩ := G.exists_forecast_eq (hw n)
        exact (hα u).symm.trans_le (weights_le_one α u)
      have hpow : (0 : ℝ) ≤ ζ ^ {m ∈ s | m < n}.card := pow_nonneg hζ _
      rw [hstep]
      by_cases hn : n ∈ s
      · have hcard : {m ∈ s | m < n + 1} = insert n {m ∈ s | m < n} := by
          ext m
          simp only [Finset.mem_filter, Finset.mem_insert]
          constructor
          · rintro ⟨h₁, h₂⟩
            exact (Nat.lt_succ_iff_lt_or_eq.1 h₂).elim (fun h => .inr ⟨h₁, h⟩) .inl
          · rintro (rfl | ⟨h₁, h₂⟩)
            · exact ⟨hn, Nat.lt_succ_self _⟩
            · exact ⟨h₁, h₂.trans (Nat.lt_succ_self _)⟩
        rw [hcard, Finset.card_insert_of_notMem (by simp), pow_succ]
        exact mul_le_mul ih (hs n hn) (by
          obtain ⟨α, -, hα⟩ := G.exists_forecast_eq (hw n)
          rw [← hα]
          exact α.weights_nonneg u) hpow
      · have hcard : {m ∈ s | m < n + 1} = {m ∈ s | m < n} := by
          ext m
          simp only [Finset.mem_filter, and_congr_right_iff]
          intro h₁
          have : m ≠ n := fun h => hn (h ▸ h₁)
          omega
        rw [hcard]
        exact (mul_le_of_le_one_right (hw n).le hc).trans ih
  obtain ⟨n, hn⟩ := s.exists_nat_subset_range
  have h₁ := key n
  rw [Finset.filter_true_of_mem fun m hm => Finset.mem_range.1 (hn hm)] at h₁
  exact (G.prior_le_weight hω fun _ => hx _).trans h₁

/-- **There are only a few surprises.** Let some type always play `u`, with the probability `μ > 0`.
If the patient player always plays `u`, then the chance of `u` is at most `ζ` at no more than
`log μ / log ζ` dates. This holds for all strategies of the other types and of the opponents.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), Lemma 15.3.1. -/
theorem finite_surprises {ω : Ω} {u : U} (hω : σ ω = always u) (hp : 0 < G.prior.weights ω)
    {ζ : ℝ} (hζ : 0 < ζ) (hζ' : ζ < 1) {x : ℕ → U × W} (hx : ∀ n, (x n).1 = u) :
    {n | G.chance σ (Trajectory.past n x) u ≤ ζ}.Finite ∧
      ({n | G.chance σ (Trajectory.past n x) u ≤ ζ}.ncard : ℝ) ≤
        Real.log (G.prior.weights ω) / Real.log ζ := by
  have hlog := Real.log_neg hζ hζ'
  have key (s : Finset ℕ) (hs : ∀ n ∈ s, G.chance σ (Trajectory.past n x) u ≤ ζ) :
      (s.card : ℝ) ≤ Real.log (G.prior.weights ω) / Real.log ζ := by
    rw [le_div_iff_of_neg hlog, ← Real.log_pow]
    exact Real.log_le_log hp (G.prior_le_pow hω hp hζ.le hx s hs)
  have hfin : {n | G.chance σ (Trajectory.past n x) u ≤ ζ}.Finite := by
    by_contra hinf
    obtain ⟨k, hk⟩ := exists_nat_gt (Real.log (G.prior.weights ω) / Real.log ζ)
    obtain ⟨s, hs, hc⟩ := (Set.not_finite.1 hinf : Set.Infinite _).exists_subset_card_eq k
    have := key s fun n hn => hs hn
    rw [hc] at this
    linarith
  refine ⟨hfin, ?_⟩
  rw [Set.ncard_eq_toFinset_card _ hfin]
  exact key _ fun n hn => by simpa using hn

/-! ### The payoff of the patient player -/

/-- If `u` is expected with a probability near one, then each best reply is also a best reply to
`u`.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), proof of
Proposition 15.3.1. -/
theorem exists_forall_isBestReply [Finite U] [Finite W] (u : U) :
    ∃ ζ : ℝ, 0 < ζ ∧ ζ < 1 ∧ ∀ α : StdSimplex ℝ U, ζ < α.weights u → ∀ w, G.IsBestReply α w →
      G.IsBestReply (.single u) w := by
  classical
  have := Fintype.ofFinite U
  have := Fintype.ofFinite W
  obtain ⟨M, hM⟩ := (Set.finite_range fun a : U × W => |G.shortPayoff a.1 a.2|).bddAbove
  have hM (u' : U) (w : W) : |G.shortPayoff u' w| ≤ M := hM ⟨(u', w), rfl⟩
  -- One threshold for each pair of replies.
  have hpair (a : W × W) : ∃ ζ : ℝ, 0 < ζ ∧ ζ < 1 ∧ ∀ α : StdSimplex ℝ U, ζ < α.weights u →
      α.iConvexComb (G.shortPayoff · a.2) ≤ α.iConvexComb (G.shortPayoff · a.1) →
        G.shortPayoff u a.2 ≤ G.shortPayoff u a.1 := by
    rcases le_or_gt (G.shortPayoff u a.2) (G.shortPayoff u a.1) with h | h
    · exact ⟨1 / 2, by norm_num, by norm_num, fun _ _ _ => h⟩
    let d := G.shortPayoff u a.2 - G.shortPayoff u a.1
    have hd : 0 < d := sub_pos.2 h
    have hM₀ : 0 ≤ M := (abs_nonneg _).trans (hM u a.1)
    have hD : 0 < 2 * M + d := by linarith
    refine ⟨(2 * M + d / 2) / (2 * M + d), by positivity, (div_lt_one hD).2 (by linarith),
      fun α hα hle => absurd hle (not_le.2 ?_)⟩
    rw [div_lt_iff₀ hD] at hα
    -- Away from `u`, the reply `a.2` is worse by at most `2 * M`.
    have h₁ : (α.iConvexComb fun u' => (if u' = u then 2 * M + d else 0) + -(2 * M)) ≤
        α.iConvexComb fun u' => G.shortPayoff u' a.2 - G.shortPayoff u' a.1 := by
      refine iConvexComb_mono fun u' _ => ?_
      split_ifs with hu
      · simp [hu, d]
      · linarith [abs_le.1 (hM u' a.1), abs_le.1 (hM u' a.2)]
    rw [iConvexComb_add_const, iConvexComb_ite, iConvexComb_sub] at h₁
    linarith
  choose ζ hζ hζ' h using hpair
  rcases isEmpty_or_nonempty W with hW | hW
  · exact ⟨1 / 2, by norm_num, by norm_num, fun _ _ w => hW.elim w⟩
  obtain ⟨b, hb⟩ := Finite.exists_max ζ
  refine ⟨ζ b, hζ b, hζ' b, fun α hα w hw w' => ?_⟩
  simpa only [iConvexComb_single] using h (w, w') α ((hb _).trans_lt hα) (hw w')

variable [Finite U] [Finite W]

/-- **The payoff of a reputation.** Let some type always play `u`, with the probability `μ > 0`.
Assume that the patient player gets at least `v` from `u` if the opponent chooses a best reply to a
mixed action that has more than the weight `ζ` at `u`, and at least `m` in any case. If the
opponents are rational, then the normal type gets at least `δ ^ k * v + (1 - δ ^ k) * m` from
playing `u` at each date, where `k = log μ / log ζ`. So the loss is not larger than the loss of `k`
bad dates at the start.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), proof of
Proposition 15.3.1. -/
theorem le_longPayoff_always {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1) {ω : Ω} {u : U}
    (hω : σ ω = always u) (hp : 0 < G.prior.weights ω) (hS : G.IsShortOptimal σ τ) {ζ : ℝ}
    (hζ : 0 < ζ) (hζ' : ζ < 1) {v m : ℝ} (hmv : m ≤ v)
    (hv : ∀ α : StdSimplex ℝ U, ζ < α.weights u → ∀ w, G.IsBestReply α w → v ≤ G.payoff u w)
    (hm : ∀ w, m ≤ G.payoff u w) :
    δ ^ (Real.log (G.prior.weights ω) / Real.log ζ) * v +
        (1 - δ ^ (Real.log (G.prior.weights ω) / Real.log ζ)) * m ≤
      G.longPayoff δ (always u) τ := by
  classical
  set μ := G.prior.weights ω
  have hlog := Real.log_neg hζ hζ'
  have hlogδ := Real.log_neg hδ hδ'
  set c := Real.log δ / Real.log ζ with hc_def
  have hc : 0 < c := div_pos_of_neg_of_neg hlogδ hlog
  have hζc : ζ ^ c = δ := by
    rw [Real.rpow_def_of_pos hζ, hc_def, mul_div_cancel₀ _ hlog.ne, Real.exp_log hδ]
  have hμc : μ ^ c = δ ^ (Real.log μ / Real.log ζ) := by
    rw [Real.rpow_def_of_pos hp, Real.rpow_def_of_pos hδ, hc_def]
    congr 1
    ring
  -- What the patient player can expect after each history.
  let V (t : ℕ) (h : Fin t → U × W) : ℝ :=
    if (∀ i, (h i).1 = u) ∧ Reached τ h then m + (v - m) * (μ / G.weight σ h) ^ c else m
  have hratio {t : ℕ} {h : Fin t → U × W} (hu : ∀ i, (h i).1 = u) :
      0 ≤ (μ / G.weight σ h) ^ c ∧ (μ / G.weight σ h) ^ c ≤ 1 := by
    have h₁ := G.prior_le_weight hω hu
    have h₂ : 0 ≤ μ / G.weight σ h := div_nonneg hp.le (hp.le.trans h₁)
    exact ⟨Real.rpow_nonneg h₂ _,
      Real.rpow_le_one h₂ ((div_le_one (hp.trans_le h₁)).2 h₁) hc.le⟩
  have hVm (t : ℕ) (h : Fin t → U × W) : m ≤ V t h ∧ V t h ≤ v := by
    simp only [V]
    split_ifs with hh
    · have h₁ := hratio hh.1
      constructor <;> nlinarith
    · exact ⟨le_rfl, hmv⟩
  have hV₀ : V 0 Fin.elim0 = δ ^ (Real.log μ / Real.log ζ) * v +
      (1 - δ ^ (Real.log μ / Real.log ζ)) * m := by
    have h₁ : G.weight σ (Fin.elim0 : Fin 0 → U × W) = 1 := iConvexComb_const _ _
    have h₂ : (∀ i : Fin 0, (Fin.elim0 i : U × W).1 = u) ∧
      Reached τ (Fin.elim0 : Fin 0 → U × W) := ⟨fun i => i.elim0, trivial⟩
    simp only [V, ite_eq_left h₂, h₁, div_one, hμc]
    ring
  rw [← hV₀]
  obtain ⟨R, hR⟩ :=
    (Set.finite_range fun a : U × W => |(1 - δ) * G.payoff a.1 a.2|).bddAbove
  refine Trajectory.le_expectedSum _ (W := V) (R := R) (B := max |m| |v|) hδ.le hδ'
    (fun _ _ a => hR ⟨a, rfl⟩) (fun t h => abs_le_max_abs_abs (hVm t h).1 (hVm t h).2) ?_
  intro t h
  rw [playDist_average, always, iConvexComb_single]
  by_cases hh : (∀ i, (h i).1 = u) ∧ Reached τ h
  swap
  · have h₁ : V t h = m := ite_eq_right hh
    rw [h₁]
    refine le_of_eq_of_le (iConvexComb_const (τ t h) m).symm (iConvexComb_mono fun w _ => ?_)
    have h₂ := mul_le_mul_of_nonneg_left (hm w) (sub_nonneg.2 hδ'.le)
    have h₃ := mul_le_mul_of_nonneg_left (hVm (t + 1) (Fin.snoc h (u, w))).1 hδ.le
    simp only
    linarith
  have hw₀ : μ ≤ G.weight σ h := G.prior_le_weight hω hh.1
  have hw : 0 < G.weight σ h := hp.trans_le hw₀
  obtain ⟨α, hα, hαu⟩ := G.exists_forecast_eq hw
  refine le_of_eq_of_le (iConvexComb_const (τ t h) (V t h)).symm (iConvexComb_mono fun w hτ => ?_)
  rw [Finsupp.mem_support_iff] at hτ
  have hu' (i : Fin (t + 1)) : ((Fin.snoc h (u, w) : Fin (t + 1) → U × W) i).1 = u := by
    refine Fin.lastCases ?_ (fun i => ?_) i <;> simp [hh.1]
  have hsnoc : V (t + 1) (Fin.snoc h (u, w)) =
      m + (v - m) * (μ / (G.weight σ h * G.chance σ h u)) ^ c := by
    rw [← G.weight_snoc hw (u, w)]
    exact ite_eq_left ⟨hu', (reached_snoc h (u, w)).2 ⟨hh.2, hτ⟩⟩
  have hnext := hratio hu'
  rw [G.weight_snoc hw] at hnext
  have hpos : 0 < G.weight σ h * G.chance σ h u := by
    rw [← G.weight_snoc hw (u, w)]
    exact hp.trans_le (G.prior_le_weight hω hu')
  have hVh : V t h = m + (v - m) * (μ / G.weight σ h) ^ c := ite_eq_left hh
  have hnow := hratio hh.1
  simp only
  rw [hsnoc, hVh]
  by_cases hq : ζ < α.weights u
  · -- The opponent expects `u` and chooses a best reply to it.
    have h₁ : v ≤ G.payoff u w := by
      refine hv α hq w fun w' => ?_
      have h₂ := hS t h hh.2 w hτ w'
      rw [hα, hα] at h₂
      exact le_of_mul_le_mul_left h₂ hw
    have h₂ : (μ / G.weight σ h) ^ c ≤ (μ / (G.weight σ h * G.chance σ h u)) ^ c := by
      refine Real.rpow_le_rpow (div_nonneg hp.le hw.le) ?_ hc.le
      refine div_le_div_of_nonneg_left hp.le hpos (mul_le_of_le_one_right hw.le ?_)
      rw [← hαu]
      exact weights_le_one α u
    have h₃ := mul_le_mul_of_nonneg_left h₁ (sub_nonneg.2 hδ'.le)
    have h₄ := mul_le_mul_of_nonneg_left h₂ (mul_nonneg hδ.le (sub_nonneg.2 hmv))
    have h₅ := mul_le_mul_of_nonneg_left hnow.2
      (mul_nonneg (sub_nonneg.2 hδ'.le) (sub_nonneg.2 hmv))
    nlinarith
  · -- A surprise, which pays for itself later.
    rw [not_lt, hαu] at hq
    have h₂ : (μ / G.weight σ h) ^ c ≤ δ * (μ / (G.weight σ h * G.chance σ h u)) ^ c := by
      rw [← hζc, ← Real.mul_rpow hζ.le (div_nonneg hp.le hpos.le)]
      refine Real.rpow_le_rpow (div_nonneg hp.le hw.le) ?_ hc.le
      rw [mul_div_assoc', div_le_div_iff₀ hw hpos]
      have h₃ := mul_le_mul_of_nonneg_left hq (mul_nonneg hp.le hw.le)
      linarith
    have h₃ := mul_le_mul_of_nonneg_left (hm w) (sub_nonneg.2 hδ'.le)
    have h₄ := mul_le_mul_of_nonneg_left h₂ (sub_nonneg.2 hmv)
    nlinarith

/-- **The reputation bound.** Let some type `ω` always play `u`, with a positive probability. In
each Nash equilibrium, the normal type gets at least `δ ^ k * v + (1 - δ ^ k) * m`. Here `v` is the
least payoff from `u` if the opponent chooses a best reply to `u`, and `m` is the least payoff from
`u`. The number `k` is the same for all discount factors and for all equilibria.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), Proposition 15.3.1. -/
theorem exists_forall_bound {ω : Ω} (hp : 0 < G.prior.weights ω) (u : U) {v m : ℝ} (hmv : m ≤ v)
    (hv : ∀ w, G.IsBestReply (.single u) w → v ≤ G.payoff u w) (hm : ∀ w, m ≤ G.payoff u w) :
    ∃ k : ℝ, ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ (ω₀ : Ω) (σ : Ω → Strategy U W U) (τ : Strategy U W W),
      σ ω = always u → G.IsNashEquilibrium δ ω₀ σ τ →
        δ ^ k * v + (1 - δ ^ k) * m ≤ G.longPayoff δ (σ ω₀) τ := by
  obtain ⟨ζ, hζ, hζ', h⟩ := G.exists_forall_isBestReply u
  exact ⟨_, fun δ hδ hδ' ω₀ σ τ hω hE => (G.le_longPayoff_always hδ hδ' hω hp hE.1 hζ hζ' hmv
    (fun α hα w hw => hv w (h α hα w hw)) hm).trans (hE.2 _)⟩

/-- **Reputation.** Let some type `ω` always play `u`, with a positive probability that can be very
small. If the normal type is patient enough, then it gets at least `v - ε` in each Nash equilibrium,
where `v` is the least payoff from `u` if the opponent chooses a best reply to `u`. So the normal
type gets almost as much as a player who can commit to `u`.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), Corollary 15.3.1. -/
theorem exists_forall_le_longPayoff {ω : Ω} (hp : 0 < G.prior.weights ω) (u : U) {v ε : ℝ}
    (hε : 0 < ε) (hv : ∀ w, G.IsBestReply (.single u) w → v ≤ G.payoff u w) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ < 1 ∧ ∀ δ : ℝ, δ₀ < δ → δ < 1 → ∀ (ω₀ : Ω) (σ : Ω → Strategy U W U)
      (τ : Strategy U W W), σ ω = always u → G.IsNashEquilibrium δ ω₀ σ τ →
        v - ε ≤ G.longPayoff δ (σ ω₀) τ := by
  obtain ⟨m, hm⟩ := (Set.finite_range fun w => G.payoff u w).bddBelow
  have hm (w : W) : min m v ≤ G.payoff u w := (min_le_left _ _).trans (hm ⟨w, rfl⟩)
  obtain ⟨k, hk⟩ := G.exists_forall_bound hp u (min_le_right m v) hv hm
  have hcont : ContinuousAt (fun δ : ℝ => δ ^ k * v + (1 - δ ^ k) * min m v) 1 := by
    have h₁ : ContinuousAt (fun δ : ℝ => δ ^ k) 1 :=
      Real.continuousAt_rpow_const _ _ (.inl one_ne_zero)
    fun_prop
  have hlt : ∀ᶠ δ in nhds (1 : ℝ), v - ε < δ ^ k * v + (1 - δ ^ k) * min m v := by
    refine hcont.eventually (lt_mem_nhds ?_)
    simp [hε]
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff.1 hlt
  refine ⟨max (1 / 2) (1 - r), by simp, max_lt (by norm_num) (by linarith),
    fun δ hδ hδ' ω₀ σ τ hω hE => ?_⟩
  obtain ⟨h₁, h₂⟩ := max_lt_iff.1 hδ
  refine le_trans (h ?_).le (hk δ (by linarith) hδ' ω₀ σ τ hω hE)
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end ReputationGame

end

end GameTheoryLib
