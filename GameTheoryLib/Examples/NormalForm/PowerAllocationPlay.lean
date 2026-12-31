module

public import GameTheoryLib.Examples.NormalForm.PowerAllocation
public import GameTheoryLib.NormalForm.Potential.BestResponsePlay

import GameTheoryLib.Examples.NormalForm.ParallelChannels
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Repeated water-filling with one receiver

All users send to the same receiver and split their power budgets over the channels. They fill water
one after the other, and no user waits longer than a fixed number of steps.

The potential of `PowerAllocation.lean` converges to its maximum from every start, for all gains. It
is the sum rate if the receiver decodes the users one after the other, not the sum of the payoffs.
There can be several equilibria, but they all have the same received power on each channel. So the
received power on each channel also converges.
-/

namespace GameTheoryLib.Examples.PowerAllocation

@[expose] public section

open Filter Function MathlibExtras Topology

variable {N Q : Type*} [Fintype N] [DecidableEq N] [Fintype Q] {h : N → Q → ℝ} {s : Q → ℝ}
  {P : N → ℝ}

/-- For positive budgets, the best response is unique. -/
theorem isBestResponse_unique [Nonempty Q] (hh : ∀ i q, 0 < h i q) (hs : ∀ q, 0 < s q)
    (hP : ∀ i, 0 < P i) (σ : (game h s P).toStrategicGame.Profile) (i : N)
    (a b : (game h s P).toStrategicGame.strategy i)
    (ha : (game h s P).toStrategicGame.IsBestResponse σ i a)
    (hb : (game h s P).toStrategicGame.IsBestResponse σ i b) : a = b := by
  -- This is a game with several receivers that all have the same gains.
  have key (a : (game h s P).actions i) := ParallelChannels.isBestResponse_iff_waterFill
    (h := fun j _ => h j) (s := fun _ => s) (fun j _ q => (hh j q).le) hh (fun _ => hs) hP σ i a
  obtain ⟨ν, ha, ha'⟩ := (key a).1 ha
  obtain ⟨μ, hb, hb'⟩ := (key b).1 hb
  rw [ha] at ha'
  rw [hb] at hb'
  refine Subtype.ext (ha.trans (Eq.trans ?_ hb.symm))
  rw [(existsUnique_sum_waterFill_eq _ (hP i)).unique ha' hb']

/-- The received power on channel `q`. -/
def received (h : N → Q → ℝ) (p : N → Q → ℝ) (q : Q) : ℝ :=
  ∑ j, h j q * p j q

/-- **All equilibria have the same received power on each channel.** -/
theorem received_eq (hh : ∀ i q, 0 < h i q) (hs : ∀ q, 0 < s q)
    {σ τ : (game h s P).toStrategicGame.Profile}
    (hσ : (game h s P).toStrategicGame.IsNashEquilibrium σ)
    (hτ : (game h s P).toStrategicGame.IsNashEquilibrium τ) (q : Q) :
    received h (fun j => (σ j).val) q = received h (fun j => (τ j).val) q := by
  have hσ' := isMaxOn_iff.1 ((isNashEquilibrium_iff_isMaxOn hh hs σ).1 hσ)
  have hτ' := isMaxOn_iff.1 ((isNashEquilibrium_iff_isMaxOn hh hs τ).1 hτ)
  set x := (game h s P).profileEquiv σ
  set y := (game h s P).profileEquiv τ
  have hpos (z : (game h s P).feasible) (q : Q) : 0 < s q + received h z.val q :=
    add_pos_of_pos_of_nonneg (hs q)
      (Finset.sum_nonneg fun j _ => mul_nonneg (hh j q).le ((z.property j).1 q))
  by_contra hne
  -- The mean of two equilibria would have a higher sum rate.
  let z : PiLp 2 fun _ : N => Q → ℝ := (1 / 2 : ℝ) • x.val + (1 / 2 : ℝ) • y.val
  have hz : z ∈ (game h s P).feasible :=
    (concaveOn_potential (P := P) hh hs).1 x.property y.property (by norm_num) (by norm_num)
      (by norm_num)
  have hrec (q : Q) : s q + received h z q =
      1 / 2 * (s q + received h x.val q) + 1 / 2 * (s q + received h y.val q) := by
    have : received h z q = 1 / 2 * received h x.val q + 1 / 2 * received h y.val q := by
      simp only [received, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      change h j q * (1 / 2 * x.val j q + 1 / 2 * y.val j q) = _
      ring
    rw [this]
    ring
  have hlt : 1 / 2 * potential h s x.val + 1 / 2 * potential h s y.val < potential h s z := by
    simp only [potential, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_lt_sum (fun q _ => ?_) ⟨q, Finset.mem_univ q, ?_⟩
    · change _ ≤ Real.log (s q + received h z q)
      rw [hrec]
      exact strictConcaveOn_log_Ioi.concaveOn.2 (hpos x q) (hpos y q) (by norm_num) (by norm_num)
        (by norm_num)
    · change _ < Real.log (s q + received h z q)
      rw [hrec]
      exact strictConcaveOn_log_Ioi.2 (hpos x q) (hpos y q)
        (fun h => hne (add_left_cancel h)) (by norm_num) (by norm_num) (by norm_num)
  have h₁ := hσ' z hz
  have h₂ := hτ' z hz
  linarith

omit [DecidableEq N] in
private theorem continuousOn_potential (hh : ∀ i q, 0 < h i q) (hs : ∀ q, 0 < s q) :
    ContinuousOn (fun p : N → Q → ℝ => potential h s (WithLp.toLp 2 p))
      {p | ∀ i q, 0 ≤ p i q} := by
  unfold potential
  refine continuousOn_finsetSum _ fun q _ => ContinuousOn.log
    (Continuous.continuousOn (by fun_prop)) fun x hx => ?_
  exact (add_pos_of_pos_of_nonneg (hs q)
    (Finset.sum_nonneg fun j _ => mul_nonneg (hh j q).le (hx j q))).ne'

variable [Nonempty Q] {p : ℕ → (game h s P).toStrategicGame.Profile} {m : ℕ → N} {B : ℕ}

/-- A function that is continuous for nonnegative powers, and has the same value at all equilibria,
converges to this value if the users fill water one after the other. -/
theorem tendsto_of_forall_eq (hh : ∀ i q, 0 < h i q) (hs : ∀ q, 0 < s q)
    (hP : ∀ i, 0 < P i) (hp : (game h s P).toStrategicGame.IsTurnPlay p m B)
    {g : (N → Q → ℝ) → ℝ}
    (hg : ContinuousOn g {p | ∀ i q, 0 ≤ p i q}) {c : ℝ}
    (hc : ∀ σ, (game h s P).toStrategicGame.IsNashEquilibrium σ → g (fun j => (σ j).val) = c) :
    Tendsto (fun t => g fun j => (p t j).val) atTop (𝓝 c) := by
  let _ (i : N) : TopologicalSpace ((game h s P).toStrategicGame.strategy i) :=
    (inferInstance : TopologicalSpace ((game h s P).actions i))
  have _ (i : N) : CompactSpace ((game h s P).toStrategicGame.strategy i) :=
    isCompact_iff_compactSpace.mp (isCompact_actions i)
  have _ (i : N) : T2Space ((game h s P).toStrategicGame.strategy i) :=
    (inferInstance : T2Space ((game h s P).actions i))
  have hcont {f : (N → Q → ℝ) → ℝ} (hf : ContinuousOn f {p | ∀ i q, 0 ≤ p i q}) :
      Continuous fun σ : (game h s P).toStrategicGame.Profile => f fun j => (σ j).val :=
    hf.comp_continuous (continuous_pi fun i => continuous_subtype_val.comp (continuous_apply i))
      fun σ i => (σ i).property.1
  exact hp.tendsto_of_forall_eq
    (isExactPotential hh hs).isOrdinalPotential.isBestResponsePotential
    (hcont (continuousOn_potential hh hs))
    (isBestResponse_unique hh hs hP) (hcont hg) hc

/-- **The sum rate converges to its maximum.** The users fill water one after the other, and nobody
waits longer than `B` steps. The number `potential h s x` is the sum rate for the powers `x`, up to
a constant, if the receiver decodes the users one after the other. It is not the sum of the payoffs.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), §8.2.1.1,
which refers to Yu et al. (2004). There the users have several antennas and take turns in a fixed
order. -/
theorem tendsto_potential (hh : ∀ i q, 0 < h i q) (hs : ∀ q, 0 < s q) (hP : ∀ i, 0 < P i)
    (hp : (game h s P).toStrategicGame.IsTurnPlay p m B) :
    ∃ c, IsGreatest (potential h s '' (game h s P).feasible) c ∧
      Tendsto (fun t => potential h s ((game h s P).profileEquiv (p t))) atTop (𝓝 c) := by
  obtain ⟨σ, hσ⟩ := exists_isNashEquilibrium hh hs fun i => (hP i).le
  have hmax := isMaxOn_iff.1 ((isNashEquilibrium_iff_isMaxOn hh hs σ).1 hσ)
  refine ⟨potential h s ((game h s P).profileEquiv σ),
    ⟨⟨_, Subtype.property _, rfl⟩, by rintro _ ⟨x, hx, rfl⟩; exact hmax x hx⟩, ?_⟩
  refine tendsto_of_forall_eq hh hs hP hp (g := fun p => potential h s (WithLp.toLp 2 p))
    (continuousOn_potential hh hs) fun τ hτ => ?_
  exact le_antisymm (hmax _ fun j => (τ j).property)
    (isMaxOn_iff.1 ((isNashEquilibrium_iff_isMaxOn hh hs τ).1 hτ) _ (Subtype.property _))

/-- **The received power on each channel converges** to its value at the equilibria. -/
theorem tendsto_received (hh : ∀ i q, 0 < h i q) (hs : ∀ q, 0 < s q) (hP : ∀ i, 0 < P i)
    (hp : (game h s P).toStrategicGame.IsTurnPlay p m B)
    {σ : (game h s P).toStrategicGame.Profile}
    (hσ : (game h s P).toStrategicGame.IsNashEquilibrium σ) (q : Q) :
    Tendsto (fun t => received h (fun j => (p t j).val) q) atTop
      (𝓝 (received h (fun j => (σ j).val) q)) :=
  tendsto_of_forall_eq hh hs hP hp (g := fun p => received h p q)
    (Continuous.continuousOn (by unfold received; fun_prop)) fun _ hτ => received_eq hh hs hτ hσ q

end

end GameTheoryLib.Examples.PowerAllocation
