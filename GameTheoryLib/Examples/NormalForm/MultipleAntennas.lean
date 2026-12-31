module

public import GameTheoryLib.MathlibExtras.LogDet
public import GameTheoryLib.NormalForm.CorrelatedConcave
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import GameTheoryLib.MathlibExtras.LogDetIntegral
import GameTheoryLib.NormalForm.Existence
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Users with several antennas and one receiver

Each user chooses a covariance matrix for its antennas, and the rates are averages over the states
of the channel. The receiver has several antennas. A public signal tells in which order the receiver
decodes the users, and a user can choose another matrix for each signal. The interference of a user
comes from all users that are decoded later or at the same time.

This has two well-known cases. If all users are decoded at the same time, then each user treats all
others as noise. If all users have different places in the order, then the receiver removes the
signals that it has already decoded. We use one proof for both cases and for all orders in between.

There is always an equilibrium. At two equilibria, the received signal of each group of users that
are decoded at the same time is the same for almost all channels. This also holds if the choices
follow a correlated equilibrium.
-/

namespace GameTheoryLib.Examples.MultipleAntennas

@[expose] public section

open Convexity Filter Function MathlibExtras Matrix MeasureTheory Set
open scoped ComplexOrder

variable {N S R Ω : Type*} {T : N → Type*} [Fintype N] [Fintype R]
  [DecidableEq R] [∀ i, Fintype (T i)]

/-- The covariance matrix of the signal of user `i` at the receiver, for the channel `h`. -/
def signal (h : ∀ i, Matrix R (T i) ℂ) (x : ∀ i, Matrix (T i) (T i) ℂ) (i : N) : Matrix R R ℂ :=
  h i * x i * (h i)ᴴ

/-- The covariance matrix of the noise and of the signals of the users in `I`. The noise has the
identity as covariance matrix. For another noise level, one scales the channel. -/
def covariance (h : ∀ i, Matrix R (T i) ℂ) (I : Finset N) (x : ∀ i, Matrix (T i) (T i) ℂ) :
    Matrix R R ℂ := 1 + ∑ i ∈ I, signal h x i

variable [DecidableEq N] [Fintype S] [MeasurableSpace Ω]

/-- **The game with several antennas.** The channel `H ω` has the law `ν`, and the public signal `s`
has the probability `p s`. For the signal `s`, the users with a larger number `r s i` are decoded
earlier. User `i` chooses one covariance matrix for each signal, from the set `C i`, and its payoff
is the average rate.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), §8.2.2,
equations (8.11), (8.16) and (8.17), where the signal is the decoding order. -/
noncomputable def game (ν : Measure Ω) (H : Ω → ∀ i, Matrix R (T i) ℂ) (p : S → ℝ)
    (r : S → N → ℕ) (C : ∀ i, Set (S → Matrix (T i) (T i) ℂ)) :
    ConstrainedGame N (fun i => S → Matrix (T i) (T i) ℂ) ℝ where
  actions := C
  payoff x i := ∑ s, p s * ∫ ω,
    (logDet (covariance (H ω) {j | r s j ≤ r s i} fun j => x j s) -
      logDet (covariance (H ω) {j | j ≠ i ∧ r s j ≤ r s i} fun j => x j s)) ∂ν

/-- A channel with a finite second moment, and compact convex sets of covariance matrices. -/
structure IsRegular (ν : Measure Ω) (H : Ω → ∀ i, Matrix R (T i) ℂ)
    (C : ∀ i, Set (S → Matrix (T i) (T i) ℂ)) : Prop where
  /-- The channel is measurable. -/
  measurable : AEStronglyMeasurable H ν
  /-- The gains have finite second moments. -/
  integrable : ∀ i a b, Integrable (fun ω => ‖H ω i a b‖ ^ 2) ν
  /-- The sets are convex. -/
  convex : ∀ i, Convex ℝ (C i)
  /-- The sets are compact. -/
  isCompact : ∀ i, IsCompact (C i)
  /-- The matrices are positive semidefinite. -/
  posSemidef : ∀ i, ∀ x ∈ C i, ∀ s, (x s).PosSemidef

variable {ν : Measure Ω} {H : Ω → ∀ i, Matrix R (T i) ℂ} {p : S → ℝ} {r : S → N → ℕ}
  {C : ∀ i, Set (S → Matrix (T i) (T i) ℂ)}

omit [Fintype N] [Fintype R] [DecidableEq R] [DecidableEq N] in
/-- The covariance matrix of a signal is positive semidefinite. -/
theorem posSemidef_signal {h : ∀ i, Matrix R (T i) ℂ} {x : ∀ i, Matrix (T i) (T i) ℂ} {i : N}
    (hx : (x i).PosSemidef) : (signal h x i).PosSemidef := hx.mul_mul_conjTranspose_same _

omit [Fintype N] [Fintype R] [DecidableEq N] in
private theorem posSemidef_covariance_sub_one {h : ∀ i, Matrix R (T i) ℂ} {I : Finset N}
    {x : ∀ i, Matrix (T i) (T i) ℂ} (hx : ∀ i, (x i).PosSemidef) :
    (covariance h I x - 1).PosSemidef := by
  rw [covariance, add_sub_cancel_left]
  exact posSemidef_sum _ fun i _ => posSemidef_signal (hx i)

section Measure

omit [Fintype N] [Fintype R] [DecidableEq R] [DecidableEq N] [Fintype S] in
private theorem aestronglyMeasurable_signal (hC : IsRegular ν H C) (i : N)
    (x : ∀ i, Matrix (T i) (T i) ℂ) : AEStronglyMeasurable (fun ω => signal (H ω) x i) ν := by
  have hc : Continuous fun h : ∀ i, Matrix R (T i) ℂ => signal h x i :=
    ((continuous_apply i).matrix_mul continuous_const).matrix_mul
      (continuous_apply i).matrix_conjTranspose
  exact hc.comp_aestronglyMeasurable hC.measurable

omit [Fintype N] [Fintype R] [DecidableEq N] [Fintype S] in
private theorem aestronglyMeasurable_covariance (hC : IsRegular ν H C) (I : Finset N)
    (x : ∀ i, Matrix (T i) (T i) ℂ) :
    AEStronglyMeasurable (fun ω => covariance (H ω) I x) ν := by
  have hc : Continuous fun h : ∀ i, Matrix R (T i) ℂ => covariance h I x :=
    continuous_const.add (continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).matrix_mul continuous_const).matrix_mul
        (continuous_apply i).matrix_conjTranspose)
  exact hc.comp_aestronglyMeasurable hC.measurable

/-- A number that bounds the power of the signal of user `i` if all entries of the covariance matrix
are at most one. -/
private noncomputable def strength (h : ∀ i, Matrix R (T i) ℂ) (i : N) : ℝ :=
  ∑ a, ∑ b, ∑ c, (‖h i a b‖ ^ 2 + ‖h i a c‖ ^ 2)

omit [Fintype N] [DecidableEq R] [DecidableEq N] in
private theorem abs_trace_signal_le {h : ∀ i, Matrix R (T i) ℂ} {x : ∀ i, Matrix (T i) (T i) ℂ}
    {i : N} {c : ℝ} (hc : ∀ a b, ‖x i a b‖ ≤ c) :
    |RCLike.re (signal h x i).trace| ≤ c * strength h i := by
  refine (RCLike.abs_re_le_norm _).trans ?_
  have h₁ : (signal h x i).trace = ∑ a, ∑ b, ∑ d, h i a d * x i d b * star (h i a b) := by
    simp only [signal, trace, Matrix.diag_apply, Matrix.mul_apply, conjTranspose_apply,
      Finset.sum_mul]
  rw [h₁, strength, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d _ => ?_)
  rw [norm_mul, norm_mul, norm_star]
  have h₂ := hc d b
  have h₃ := (norm_nonneg _).trans h₂
  calc ‖h i a d‖ * ‖x i d b‖ * ‖h i a b‖ = ‖x i d b‖ * (‖h i a d‖ * ‖h i a b‖) := by ring
    _ ≤ c * (‖h i a b‖ ^ 2 + ‖h i a d‖ ^ 2) := by
      refine mul_le_mul h₂ ?_ (by positivity) h₃
      nlinarith [sq_nonneg (‖h i a d‖ - ‖h i a b‖), norm_nonneg (h i a d), norm_nonneg (h i a b),
        mul_nonneg (norm_nonneg (h i a d)) (norm_nonneg (h i a b))]

omit [Fintype N] [DecidableEq R] [DecidableEq N] [Fintype S] in
private theorem integrable_strength (hC : IsRegular ν H C) (i : N) :
    Integrable (fun ω => strength (H ω) i) ν :=
  integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ =>
    integrable_finsetSum _ fun d _ => (hC.integrable i a b).add (hC.integrable i a d)

omit [Fintype N] [DecidableEq R] [DecidableEq N] [Fintype S] in
private theorem integrable_trace_signal (hC : IsRegular ν H C) (i : N)
    (x : ∀ i, Matrix (T i) (T i) ℂ) :
    Integrable (fun ω => RCLike.re (signal (H ω) x i).trace) ν := by
  have hc : Continuous fun A : Matrix R R ℂ => RCLike.re A.trace :=
    RCLike.continuous_re.comp continuous_id.matrix_trace
  refine ((integrable_strength hC i).const_mul (∑ a, ∑ b, ‖x i a b‖)).mono'
    (hc.comp_aestronglyMeasurable (aestronglyMeasurable_signal hC i x)) (.of_forall fun ω => ?_)
  refine abs_trace_signal_le fun a b => ?_
  exact (Finset.single_le_sum (f := fun b => ‖x i a b‖) (fun b _ => norm_nonneg _)
    (Finset.mem_univ b)).trans (Finset.single_le_sum (f := fun a => ∑ b, ‖x i a b‖)
      (fun a _ => Finset.sum_nonneg fun b _ => norm_nonneg _) (Finset.mem_univ a))

omit [Fintype N] [DecidableEq N] [Fintype S] in
private theorem integrable_trace_covariance (hC : IsRegular ν H C) (I : Finset N)
    (x : ∀ i, Matrix (T i) (T i) ℂ) :
    Integrable (fun ω => RCLike.re (covariance (H ω) I x - 1).trace) ν := by
  simp only [covariance, add_sub_cancel_left, trace_sum, map_sum]
  exact integrable_finsetSum _ fun i _ => integrable_trace_signal hC i x

omit [Fintype N] [DecidableEq N] [Fintype S] in
/-- The sum rate of the users in `I`, as a function of the channel, has a finite average. -/
theorem integrable_logDet_covariance (hC : IsRegular ν H C) (I : Finset N)
    {x : ∀ i, Matrix (T i) (T i) ℂ} (hx : ∀ i, (x i).PosSemidef) :
    Integrable (fun ω => logDet (covariance (H ω) I x)) ν :=
  integrable_logDet (aestronglyMeasurable_covariance hC I x)
    (fun _ => posSemidef_covariance_sub_one hx) (integrable_trace_covariance hC I x)

end Measure

/-! ### The slopes -/

/-- The slope of the payoff of user `i` if the user moves from `x i` towards `y`. -/
noncomputable def slope (ν : Measure Ω) (H : Ω → ∀ i, Matrix R (T i) ℂ) (p : S → ℝ)
    (r : S → N → ℕ) (x : ∀ i, S → Matrix (T i) (T i) ℂ) (i : N)
    (y : S → Matrix (T i) (T i) ℂ) : ℝ :=
  ∑ s, p s * ∫ ω, RCLike.re ((covariance (H ω) {j | r s j ≤ r s i} fun j => x j s)⁻¹ *
    (H ω i * y s * (H ω i)ᴴ - H ω i * x i s * (H ω i)ᴴ)).trace ∂ν

omit [Fintype N] [Fintype R] [Fintype S] in
private theorem covariance_update {h : ∀ i, Matrix R (T i) ℂ} {I : Finset N} {i : N} (hi : i ∈ I)
    (x : ∀ i, S → Matrix (T i) (T i) ℂ) (y : S → Matrix (T i) (T i) ℂ) (t : ℝ) (s : S) :
    covariance h I (fun j => update x i (x i + t • (y - x i)) j s) =
      covariance h I (fun j => x j s) +
        t • (h i * y s * (h i)ᴴ - h i * x i s * (h i)ᴴ) := by
  rw [covariance, covariance, ← Finset.add_sum_erase _ _ hi, ← Finset.add_sum_erase _ _ hi]
  have h₁ : ∑ j ∈ I.erase i, signal h (fun j => update x i (x i + t • (y - x i)) j s) j =
      ∑ j ∈ I.erase i, signal h (fun j => x j s) j := by
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [signal, signal, update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [h₁, signal, signal, update_self]
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul]
  abel

omit [Fintype N] [Fintype R] [Fintype S] in
private theorem covariance_update_of_notMem {h : ∀ i, Matrix R (T i) ℂ} {I : Finset N} {i : N}
    (hi : i ∉ I) (x : ∀ i, S → Matrix (T i) (T i) ℂ) (y : S → Matrix (T i) (T i) ℂ) (s : S) :
    covariance h I (fun j => update x i y j s) = covariance h I (fun j => x j s) := by
  rw [covariance, covariance]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [signal, signal, update_of_ne (ne_of_mem_of_not_mem hj hi)]

/-- **The slopes of the payoffs.** -/
theorem isOwnSlope (hC : IsRegular ν H C) :
    (game ν H p r C).IsOwnSlope (slope ν H p r) := by
  intro x hx i y hy
  have hxp (s : S) (j : N) := hC.posSemidef j _ (hx j) s
  have hyp (s : S) := hC.posSemidef i _ hy s
  simp only [ConstrainedGame.ownPayoff, game, slope]
  refine HasDerivWithinAt.fun_sum fun s _ => HasDerivWithinAt.const_mul _ ?_
  have hi : i ∈ ({j | r s j ≤ r s i} : Finset N) := by simp
  have hi' : i ∉ ({j | j ≠ i ∧ r s j ≤ r s i} : Finset N) := by simp
  simp only [covariance_update hi, covariance_update_of_notMem hi']
  have hsig (z : S → Matrix (T i) (T i) ℂ) (ω : Ω) :
      H ω i * z s * (H ω i)ᴴ = signal (H ω) (update (fun j => x j s) i (z s)) i := by
    rw [signal, update_self]
  have h₁ := hasDerivWithinAt_integral_logDet (ν := ν)
    (X := fun ω => covariance (H ω) {j | r s j ≤ r s i} fun j => x j s)
    (P := fun ω => H ω i * y s * (H ω i)ᴴ) (Q := fun ω => H ω i * x i s * (H ω i)ᴴ)
    (aestronglyMeasurable_covariance hC _ _)
    (by simp only [hsig]; exact aestronglyMeasurable_signal hC _ _)
    (by simp only [hsig]; exact aestronglyMeasurable_signal hC _ _)
    (fun ω => posSemidef_covariance_sub_one (hxp s))
    (fun ω => (hyp s).mul_mul_conjTranspose_same _)
    (fun ω => (hxp s i).mul_mul_conjTranspose_same _)
    (fun ω => by
      have h := covariance_update (h := H ω) hi x y 1 s
      rw [one_smul, one_smul, add_sub_cancel] at h
      rw [← h]
      refine posSemidef_covariance_sub_one fun j => ?_
      rcases eq_or_ne j i with rfl | hj
      · simpa using hyp s
      · simpa [hj] using hxp s j)
    (integrable_trace_covariance hC _ _)
    (by simp only [hsig]; exact integrable_trace_signal hC _ _)
    (by simp only [hsig]; exact integrable_trace_signal hC _ _)
  have h₂ := (h₁.sub_const (∫ ω, logDet (covariance (H ω) {j | j ≠ i ∧ r s j ≤ r s i}
    fun j => x j s) ∂ν)).mono (Icc_subset_Ici_self (a := 1))
  refine (h₂.congr_of_mem (fun t ht => ?_) (by simp)).mono_of_mem_nhdsWithin
    (Icc_mem_nhdsGE zero_lt_one)
  refine integral_sub ?_ (integrable_logDet_covariance hC _ (hxp s))
  simp only [← covariance_update hi]
  refine integrable_logDet_covariance hC _ fun j => ?_
  rcases eq_or_ne j i with rfl | hj
  · rw [update_self]
    exact hC.posSemidef j _ ((hC.convex j).add_smul_sub_mem (hx j) hy ht) s
  · rw [update_of_ne hj]
    exact hxp s j

/-! ### Rosen's condition -/

omit [Fintype R] [DecidableEq N] in
private theorem covariance_succ_sub (h : ∀ i, Matrix R (T i) ℂ) (q : N → ℕ)
    (x : ∀ i, Matrix (T i) (T i) ℂ) (m : ℕ) :
    covariance h {j | q j < m + 1} x - covariance h {j | q j < m} x =
      ∑ j with q j = m, signal h x j := by
  classical
  have h₁ : ({j | q j < m + 1} : Finset N) =
      ({j | q j < m} : Finset N) ∪ ({j | q j = m} : Finset N) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    omega
  have h₂ : Disjoint ({j | q j < m} : Finset N) ({j | q j = m} : Finset N) := by
    refine Finset.disjoint_left.2 fun j hj hj' => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj hj'
    omega
  rw [covariance, covariance, h₁, Finset.sum_union h₂]
  abel

/-- The sum of the slopes at one channel if each user moves from `x` towards `y`, and back. -/
private noncomputable def gapAt (h : ∀ i, Matrix R (T i) ℂ) (q : N → ℕ)
    (x y : ∀ i, Matrix (T i) (T i) ℂ) : ℝ :=
  ∑ i, (RCLike.re ((covariance h {j | q j ≤ q i} x)⁻¹ * (signal h y i - signal h x i)).trace +
    RCLike.re ((covariance h {j | q j ≤ q i} y)⁻¹ * (signal h x i - signal h y i)).trace)

omit [DecidableEq N] in
/-- **Rosen's condition at one channel.** The inequality for traces gives the sign, for all orders
of decoding. The sum is only zero if each group has the same received signal. -/
private theorem gapAt_nonneg (h : ∀ i, Matrix R (T i) ℂ) (q : N → ℕ)
    {x y : ∀ i, Matrix (T i) (T i) ℂ} (hx : ∀ i, (x i).PosSemidef) (hy : ∀ i, (y i).PosSemidef) :
    0 ≤ gapAt h q x y ∧ (gapAt h q x y = 0 →
      ∀ m, ∑ j with q j = m, signal h x j = ∑ j with q j = m, signal h y j) := by
  let X (m : ℕ) := covariance h {j | q j < m} x
  let Y (m : ℕ) := covariance h {j | q j < m} y
  have hXs (m : ℕ) : X (m + 1) - X m = ∑ j with q j = m, signal h x j :=
    covariance_succ_sub h q x m
  have hYs (m : ℕ) : Y (m + 1) - Y m = ∑ j with q j = m, signal h y j :=
    covariance_succ_sub h q y m
  have hpos {z : ∀ i, Matrix (T i) (T i) ℂ} (hz : ∀ i, (z i).PosSemidef) (I : Finset N) :
      (covariance h I z).PosDef := by
    simpa using PosDef.one.add_posSemidef (posSemidef_covariance_sub_one (h := h) (I := I) hz)
  have hstep {z : ∀ i, Matrix (T i) (T i) ℂ} (hz : ∀ i, (z i).PosSemidef) (I : Finset N) :
      (∑ j ∈ I, signal h z j).PosSemidef := posSemidef_sum _ fun i _ => posSemidef_signal (hz i)
  let M := Finset.univ.sup q + 1
  have hM (i : N) : q i < M := Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ i))
  have hsum : gapAt h q x y = ∑ m ∈ Finset.range M,
      RCLike.re ((X (m + 1) - X m - (Y (m + 1) - Y m)) *
        ((Y (m + 1))⁻¹ - (X (m + 1))⁻¹)).trace := by
    rw [gapAt, ← Finset.sum_fiberwise_of_maps_to (g := q) (t := Finset.range M)
      fun i _ => Finset.mem_range.2 (hM i)]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [hXs, hYs, ← Finset.sum_sub_distrib, Finset.sum_mul, trace_sum, map_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi : q i = m := (Finset.mem_filter.1 hi).2
    have h₁ (z : ∀ i, Matrix (T i) (T i) ℂ) : covariance h {j | q j ≤ q i} z =
        covariance h {j | q j < m + 1} z := by simp only [hi, Nat.lt_succ_iff]
    rw [h₁, h₁, trace_mul_comm (signal h x i - signal h y i)]
    change _ = RCLike.re (((covariance h {j | q j < m + 1} y)⁻¹ -
      (covariance h {j | q j < m + 1} x)⁻¹) * (signal h x i - signal h y i)).trace
    simp only [Matrix.mul_sub, Matrix.sub_mul, trace_sub, map_sub]
    ring
  have h₀ := sum_invSq_le_trace (X := X) (Y := Y) (by simp [X, Y, covariance]) (hpos hx _)
    (fun m => by rw [hXs]; exact hstep hx _) (fun m => by rw [hYs]; exact hstep hy _) M
  rw [← hsum] at h₀
  have hsq (m : ℕ) : 0 ≤ invSq (X (m + 1)) (Y (m + 1)) (X (m + 1) - X m - (Y (m + 1) - Y m)) :=
    invSq_nonneg (hpos hx _) (hpos hy _)
      (((hpos hx _).1.sub (hpos hx _).1).sub ((hpos hy _).1.sub (hpos hy _).1))
  have h₁ := Finset.sum_nonneg fun m (_ : m ∈ Finset.range M) => hsq m
  refine ⟨by linarith, fun hz m => ?_⟩
  rw [hz, mul_zero] at h₀
  by_cases hm : m < M
  · have h₂ := (Finset.sum_eq_zero_iff_of_nonneg fun m _ => hsq m).1 (h₀.antisymm h₁) m
      (Finset.mem_range.2 hm)
    have h₃ := eq_zero_of_invSq_eq_zero (hpos hx _) (hpos hy _)
      (((hpos hx _).1.sub (hpos hx _).1).sub ((hpos hy _).1.sub (hpos hy _).1)) h₂
    rwa [hXs, hYs, sub_eq_zero] at h₃
  · have h₄ : ({j | q j = m} : Finset N) = ∅ :=
      Finset.filter_eq_empty_iff.2 fun i _ hi => hm (hi ▸ hM i)
    rw [h₄, Finset.sum_empty, Finset.sum_empty]

omit [Fintype N] [Fintype S] [DecidableEq N] in
private theorem integrable_slope_term (hC : IsRegular ν H C) (I : Finset N) (i : N)
    {x y z : ∀ i, Matrix (T i) (T i) ℂ} (hx : ∀ i, (x i).PosSemidef) (hy : ∀ i, (y i).PosSemidef)
    (hz : ∀ i, (z i).PosSemidef) :
    Integrable (fun ω => RCLike.re ((covariance (H ω) I x)⁻¹ *
      (signal (H ω) y i - signal (H ω) z i)).trace) ν :=
  integrable_slope (aestronglyMeasurable_covariance hC _ _) (aestronglyMeasurable_signal hC _ _)
    (aestronglyMeasurable_signal hC _ _) (fun _ => posSemidef_covariance_sub_one hx)
    (fun _ => posSemidef_signal (hy i)) (fun _ => posSemidef_signal (hz i))
    (integrable_trace_signal hC _ _) (integrable_trace_signal hC _ _)

omit [DecidableEq N] [Fintype S] in
private theorem integrable_gapAt (hC : IsRegular ν H C) (q : N → ℕ)
    {x y : ∀ i, Matrix (T i) (T i) ℂ} (hx : ∀ i, (x i).PosSemidef) (hy : ∀ i, (y i).PosSemidef) :
    Integrable (fun ω => gapAt (H ω) q x y) ν :=
  integrable_finsetSum _ fun i _ => (integrable_slope_term hC _ i hx hy hx).add
    (integrable_slope_term hC _ i hy hx hy)

omit [DecidableEq N] in
private theorem sum_slope (hC : IsRegular ν H C) {x y : ∀ i, S → Matrix (T i) (T i) ℂ}
    (hx : ∀ i s, (x i s).PosSemidef) (hy : ∀ i s, (y i s).PosSemidef) :
    ∑ i, (slope ν H p r x i (y i) + slope ν H p r y i (x i)) =
      ∑ s, p s * ∫ ω, gapAt (H ω) (r s) (fun j => x j s) (fun j => y j s) ∂ν := by
  simp only [slope, ← Finset.sum_add_distrib, ← mul_add]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  have h₁ (i : N) := integrable_slope_term hC {j | r s j ≤ r s i} i (fun j => hx j s)
    (fun j => hy j s) (fun j => hx j s)
  have h₂ (i : N) := integrable_slope_term hC {j | r s j ≤ r s i} i (fun j => hy j s)
    (fun j => hx j s) (fun j => hy j s)
  exact (Finset.sum_congr rfl fun i _ => (integral_add (h₁ i) (h₂ i)).symm).trans
    (integral_finsetSum _ fun i _ => (h₁ i).add (h₂ i)).symm

/-- **A correlated equilibrium has the same received signals as each equilibrium.** For each public
signal and each group of users that are decoded at the same time, the covariance matrix of the
received signal of the group is the same for almost all channels. -/
theorem sum_signal_eq (hC : IsRegular ν H C) (hp : ∀ s, 0 ≤ p s)
    {μ : StdSimplex ℝ (game ν H p r C).toStrategicGame.Profile}
    (hμ : (game ν H p r C).toStrategicGame.IsCorrelatedEquilibrium μ)
    {τ : (game ν H p r C).toStrategicGame.Profile}
    (hτ : (game ν H p r C).toStrategicGame.IsNashEquilibrium τ)
    {σ : (game ν H p r C).toStrategicGame.Profile} (hσ : σ ∈ μ.weights.support) {s : S}
    (hs : 0 < p s) : ∀ᵐ ω ∂ν, ∀ m,
      ∑ j with r s j = m, signal (H ω) (fun j => (σ j).val s) j =
        ∑ j with r s j = m, signal (H ω) (fun j => (τ j).val s) j := by
  have hpsd (σ : (game ν H p r C).toStrategicGame.Profile) (i : N) (s : S) :
      ((σ i).val s).PosSemidef := hC.posSemidef i _ (σ i).property s
  have hgap (σ : (game ν H p r C).toStrategicGame.Profile) (s : S) :
      0 ≤ ∫ ω, gapAt (H ω) (r s) (fun j => (σ j).val s) (fun j => (τ j).val s) ∂ν :=
    integral_nonneg fun ω => (gapAt_nonneg _ _ (fun j => hpsd σ j s) (fun j => hpsd τ j s)).1
  have h₁ := (isOwnSlope (p := p) (r := r) hC).gap_eq_zero hC.convex (r := fun _ => 1)
    (fun _ => zero_le_one) hμ hτ
    (gap := fun σ => ∑ s, p s * ∫ ω, gapAt (H ω) (r s) (fun j => (σ j).val s)
      (fun j => (τ j).val s) ∂ν)
    (fun σ => Finset.sum_nonneg fun s _ => mul_nonneg (hp s) (hgap σ s))
    (fun σ => by
      simp only [one_mul]
      exact (sum_slope hC (hpsd σ) (hpsd τ)).ge) hσ
  have h₂ := (mul_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun s _ =>
    mul_nonneg (hp s) (hgap σ s)).1 h₁ s (Finset.mem_univ s))).resolve_left hs.ne'
  have h₃ := (integral_eq_zero_iff_of_nonneg
    (fun ω => (gapAt_nonneg _ _ (fun j => hpsd σ j s) (fun j => hpsd τ j s)).1)
    (integrable_gapAt hC (r s) (fun j => hpsd σ j s) (fun j => hpsd τ j s))).1 h₂
  filter_upwards [h₃] with ω hω
  exact (gapAt_nonneg _ _ (fun j => hpsd σ j s) (fun j => hpsd τ j s)).2 hω

/-! ### Existence -/

omit [DecidableEq N] in
private theorem abs_logDet_covariance_le {h : ∀ i, Matrix R (T i) ℂ} {I : Finset N}
    {x : ∀ i, Matrix (T i) (T i) ℂ} (hx : ∀ i, (x i).PosSemidef) {c : ℝ}
    (hc : ∀ i a b, ‖x i a b‖ ≤ c) : |logDet (covariance h I x)| ≤ ∑ i, c * strength h i := by
  have h₁ := logDet_mem_Icc (posSemidef_covariance_sub_one (h := h) (I := I) hx)
  rw [abs_of_nonneg h₁.1]
  refine h₁.2.trans ?_
  rw [covariance, add_sub_cancel_left, trace_sum, map_sum]
  refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ I) fun i _ _ =>
    (RCLike.nonneg_iff.1 (posSemidef_signal (hx i)).trace_nonneg).1).trans ?_
  exact Finset.sum_le_sum fun i _ => (le_abs_self _).trans (abs_trace_signal_le (hc i))

omit [Fintype N] [Fintype S] [DecidableEq N] in
/-- The average sum rate of the users in `I` for the signal `s` is continuous. -/
theorem continuousOn_integral_logDet_covariance [Finite N] [Finite S] (hC : IsRegular ν H C)
    (I : Finset N) (s : S) : ContinuousOn (fun x : ∀ i, S → Matrix (T i) (T i) ℂ =>
      ∫ ω, logDet (covariance (H ω) I fun j => x j s) ∂ν) (univ.pi C) := by
  have := Fintype.ofFinite N
  have := Fintype.ofFinite S
  -- One number bounds all entries of all feasible matrices.
  have hb (j : N) : ∃ c, ∀ x ∈ C j, ∀ s a b, ‖x s a b‖ ≤ c := by
    obtain ⟨c, hc⟩ := (hC.isCompact j).exists_bound_of_continuousOn
      (f := fun x : S → Matrix (T j) (T j) ℂ => ∑ s, ∑ a, ∑ b, ‖x s a b‖)
      (Continuous.continuousOn (continuous_finsetSum _ fun s _ => continuous_finsetSum _ fun a _ =>
        continuous_finsetSum _ fun b _ => ((continuous_apply s).matrix_elem a b).norm))
    refine ⟨c, fun x hx s a b => ?_⟩
    refine le_trans ?_ ((le_abs_self _).trans (hc x hx))
    refine (Finset.single_le_sum (f := fun b => ‖x s a b‖) (fun b _ => norm_nonneg _)
      (Finset.mem_univ b)).trans ?_
    refine (Finset.single_le_sum (f := fun a => ∑ b, ‖x s a b‖)
      (fun a _ => Finset.sum_nonneg fun b _ => norm_nonneg _) (Finset.mem_univ a)).trans ?_
    exact Finset.single_le_sum (f := fun s => ∑ a, ∑ b, ‖x s a b‖) (fun s _ =>
      Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => norm_nonneg _) (Finset.mem_univ s)
  choose c hc using hb
  have hc' (x : ∀ i, S → Matrix (T i) (T i) ℂ) (hx : x ∈ univ.pi C) (s : S) (j : N)
      (a b : T j) : ‖x j s a b‖ ≤ ∑ j, |c j| :=
    ((hc j _ (hx j (mem_univ j)) s a b).trans (le_abs_self _)).trans
      (Finset.single_le_sum (f := fun j => |c j|) (fun j _ => abs_nonneg _) (Finset.mem_univ j))
  have hpsd (x : ∀ i, S → Matrix (T i) (T i) ℂ) (hx : x ∈ univ.pi C) (s : S) (j : N) :
      (x j s).PosSemidef := hC.posSemidef j _ (hx j (mem_univ j)) s
  have hcont (ω : Ω) : ContinuousOn (fun x : ∀ i, S → Matrix (T i) (T i) ℂ =>
      logDet (covariance (H ω) I fun j => x j s)) (univ.pi C) := by
    have h₁ : Continuous fun x : ∀ i, S → Matrix (T i) (T i) ℂ =>
        RCLike.re (covariance (H ω) I fun j => x j s).det :=
      RCLike.continuous_re.comp (continuous_const.add (continuous_finsetSum _ fun j _ =>
        (continuous_const.matrix_mul (continuous_apply_apply j s)).matrix_mul
          continuous_const)).matrix_det
    refine h₁.continuousOn.log fun x hx => ?_
    have h₂ : (covariance (H ω) I fun j => x j s).PosDef := by
      simpa using PosDef.one.add_posSemidef
        (posSemidef_covariance_sub_one (h := H ω) (I := I) (hpsd x hx s))
    exact (RCLike.pos_iff.1 h₂.det_pos).1.ne'
  have _ (j : N) : FirstCountableTopology (Matrix (T j) (T j) ℂ) :=
    inferInstanceAs (FirstCountableTopology (T j → T j → ℂ))
  exact continuousOn_of_dominated (bound := fun ω => ∑ j, (∑ j, |c j|) * strength (H ω) j)
    (fun x hx => (integrable_logDet_covariance hC _ (hpsd x hx s)).aestronglyMeasurable)
    (fun x hx => .of_forall fun ω => abs_logDet_covariance_le (hpsd x hx s) (hc' x hx s))
    (integrable_finsetSum _ fun j _ => (integrable_strength hC j).const_mul _) (.of_forall hcont)

/-- The payoffs are continuous. -/
theorem continuousOn_payoff (hC : IsRegular ν H C) (i : N) :
    ContinuousOn (fun x => (game ν H p r C).payoff x i) (univ.pi C) := by
  refine continuousOn_finsetSum _ fun s _ => ContinuousOn.const_mul ?_ _
  have h (I : Finset N) (x : ∀ i, S → Matrix (T i) (T i) ℂ) (hx : x ∈ univ.pi C) :=
    integrable_logDet_covariance hC I fun j => hC.posSemidef j _ (hx j (mem_univ j)) s
  exact ((continuousOn_integral_logDet_covariance hC _ s).sub
    (continuousOn_integral_logDet_covariance hC _ s)).congr fun x hx =>
      integral_sub (h _ x hx) (h _ x hx)

/-- The payoffs are concave in the own action. -/
theorem concaveOn_ownPayoff (hC : IsRegular ν H C) (hp : ∀ s, 0 ≤ p s)
    {x : ∀ i, S → Matrix (T i) (T i) ℂ} (hx : x ∈ univ.pi C) (i : N) :
    ConcaveOn ℝ (C i) ((game ν H p r C).ownPayoff x i) := by
  refine ⟨hC.convex i, fun a ha b hb u v hu hv huv => ?_⟩
  have hpsd (y : S → Matrix (T i) (T i) ℂ) (hy : y ∈ C i) (s : S) (j : N) :
      (update x i y j s).PosSemidef := by
    rcases eq_or_ne j i with rfl | hj
    · rw [update_self]
      exact hC.posSemidef j _ hy s
    · rw [update_of_ne hj]
      exact hC.posSemidef j _ (hx j (mem_univ j)) s
  have hab := hC.convex i ha hb hu hv huv
  simp only [ConstrainedGame.ownPayoff, game, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun s _ => ?_
  rw [mul_left_comm u, mul_left_comm v, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (hp s)
  have hi : i ∈ ({j | r s j ≤ r s i} : Finset N) := by simp
  have hi' : i ∉ ({j | j ≠ i ∧ r s j ≤ r s i} : Finset N) := by simp
  simp only [covariance_update_of_notMem hi']
  have hint (y : S → Matrix (T i) (T i) ℂ) (hy : y ∈ C i) : Integrable (fun ω =>
      logDet (covariance (H ω) {j | r s j ≤ r s i} fun j => update x i y j s) -
        logDet (covariance (H ω) {j | j ≠ i ∧ r s j ≤ r s i} fun j => x j s)) ν :=
    (integrable_logDet_covariance hC _ (hpsd y hy s)).sub
      (integrable_logDet_covariance hC _ fun j => hC.posSemidef j _ (hx j (mem_univ j)) s)
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add ((hint a ha).const_mul u) ((hint b hb).const_mul v)]
  refine integral_mono (((hint a ha).const_mul u).add ((hint b hb).const_mul v)) (hint _ hab)
    fun ω => ?_
  have hpos (y : S → Matrix (T i) (T i) ℂ) (hy : y ∈ C i) :
      (covariance (H ω) {j | r s j ≤ r s i} fun j => update x i y j s).PosDef := by
    simpa using PosDef.one.add_posSemidef
      (posSemidef_covariance_sub_one (h := H ω) (I := {j | r s j ≤ r s i}) (hpsd y hy s))
  have h₁ := (strictConcaveOn_logDet (𝕜 := ℂ) (n := R)).concaveOn.2 (hpos a ha) (hpos b hb) hu hv
    huv
  have h₂ : u • (covariance (H ω) {j | r s j ≤ r s i} fun j => update x i a j s) +
      v • (covariance (H ω) {j | r s j ≤ r s i} fun j => update x i b j s) =
      covariance (H ω) {j | r s j ≤ r s i} fun j => update x i (u • a + v • b) j s := by
    have h₃ := covariance_update (h := H ω) hi (update x i a) b v s
    simp only [update_idem, update_self] at h₃
    have hu' : u = 1 - v := by linarith
    have h₄ : a + v • (b - a) = u • a + v • b := by
      rw [hu']
      module
    rw [h₄] at h₃
    have h₅ := covariance_update (h := H ω) hi (update x i a) b 1 s
    simp only [update_idem, update_self, one_smul, add_sub_cancel] at h₅
    rw [h₃, h₅, hu']
    module
  rw [h₂, smul_eq_mul, smul_eq_mul] at h₁
  have h₆ : (u + v) * logDet (covariance (H ω) {j | j ≠ i ∧ r s j ≤ r s i} fun j => x j s) =
      logDet (covariance (H ω) {j | j ≠ i ∧ r s j ≤ r s i} fun j => x j s) := by
    rw [huv, one_mul]
  simp only
  linarith

/-- **An equilibrium exists.**

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011),
§8.2.2, for the two cases of the book. -/
theorem exists_isNashEquilibrium (hC : IsRegular ν H C) (hp : ∀ s, 0 ≤ p s)
    (hne : ∀ i, (C i).Nonempty) : ∃ τ, (game ν H p r C).toStrategicGame.IsNashEquilibrium τ :=
  ConstrainedGame.exists_isNashEquilibrium_of_concaveOn hne hC.isCompact
    (continuousOn_payoff hC) fun _ hx i => concaveOn_ownPayoff hC hp hx i

/-! ### The payoffs only depend on the received signals -/

private theorem payoff_congr {x y : ∀ i, S → Matrix (T i) (T i) ℂ}
    (h : ∀ s, p s ≠ 0 → ∀ᵐ ω ∂ν, ∀ j,
      signal (H ω) (fun j => x j s) j = signal (H ω) (fun j => y j s) j) :
    (game ν H p r C).payoff x = (game ν H p r C).payoff y := by
  funext i
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases hs : p s = 0
  · rw [hs, zero_mul, zero_mul]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [h s hs] with ω hω
  simp only [covariance, hω]

/-- If the received signals are the same for almost all channels, then a profile is an equilibrium
if and only if the other one is. Public signals with probability zero do not count. -/
theorem isNashEquilibrium_congr {σ τ : (game ν H p r C).toStrategicGame.Profile}
    (h : ∀ s, p s ≠ 0 → ∀ᵐ ω ∂ν, ∀ j,
      signal (H ω) (fun j => (σ j).val s) j = signal (H ω) (fun j => (τ j).val s) j) :
    (game ν H p r C).toStrategicGame.IsNashEquilibrium σ ↔
      (game ν H p r C).toStrategicGame.IsNashEquilibrium τ := by
  refine forall_congr' fun i => forall_congr' fun a => ?_
  have h₁ : (game ν H p r C).payoff (fun j => (update σ i a j).val) =
      (game ν H p r C).payoff fun j => (update τ i a j).val := by
    refine payoff_congr fun s hs => ?_
    filter_upwards [h s hs] with ω hω j
    rcases eq_or_ne j i with rfl | hj
    · simp only [signal, update_self]
    · have h₂ := hω j
      simp only [signal, update_of_ne hj] at h₂ ⊢
      exact h₂
  have h₃ : (game ν H p r C).payoff (fun j => (σ j).val) =
      (game ν H p r C).payoff fun j => (τ j).val := payoff_congr h
  change (game ν H p r C).payoff (fun j => (update σ i a j).val) i ≤
      (game ν H p r C).payoff (fun j => (σ j).val) i ↔
    (game ν H p r C).payoff (fun j => (update τ i a j).val) i ≤
      (game ν H p r C).payoff (fun j => (τ j).val) i
  rw [h₁, h₃]

/-- If the channel of a user is almost always zero and the user has two different choices, then the
equilibrium is not unique. -/
theorem not_existsUnique_of_ae_eq_zero {i : N} (hi : ∀ᵐ ω ∂ν, H ω i = 0)
    (hC : (C i).Nontrivial) : ¬∃! τ, (game ν H p r C).toStrategicGame.IsNashEquilibrium τ := by
  rintro ⟨τ, hτ, hu⟩
  obtain ⟨a, ha, hne⟩ := hC.exists_ne (τ i).val
  let σ : (game ν H p r C).toStrategicGame.Profile := update τ i ⟨a, ha⟩
  have hσ : (game ν H p r C).toStrategicGame.IsNashEquilibrium σ := by
    refine (isNashEquilibrium_congr fun s _ => ?_).2 hτ
    filter_upwards [hi] with ω hω j
    rcases eq_or_ne j i with rfl | hj
    · simp [signal, hω]
    · have h : σ j = τ j := update_of_ne hj _ _
      rw [signal, signal, h]
  refine hne ?_
  rw [← hu σ hσ]
  have h : σ i = ⟨a, ha⟩ := update_self i _ _
  rw [h]

/-! ### Uniqueness -/

/-- The channel tells different covariance matrices apart: if the sum of the received signals is
zero for almost all channels, then all matrices are zero. The matrices need not be positive. -/
def Separates (ν : Measure Ω) (H : Ω → ∀ i, Matrix R (T i) ℂ) : Prop :=
  ∀ x : ∀ i, Matrix (T i) (T i) ℂ, (∀ᵐ ω ∂ν, ∑ i, signal (H ω) x i = 0) → x = 0

private theorem eq_of_separates (hC : IsRegular ν H C) (hp : ∀ s, 0 < p s)
    (hsep : Separates ν H) {τ : (game ν H p r C).toStrategicGame.Profile}
    (hτ : (game ν H p r C).toStrategicGame.IsNashEquilibrium τ)
    (μ : StdSimplex ℝ (game ν H p r C).toStrategicGame.Profile)
    (hμ : (game ν H p r C).toStrategicGame.IsCorrelatedEquilibrium μ)
    (σ : (game ν H p r C).toStrategicGame.Profile) (hσ : σ ∈ μ.weights.support) : σ = τ := by
  refine funext fun i => Subtype.ext (funext fun s => ?_)
  -- Only compare the users of the group of user `i`.
  have h := hsep (fun j => if r s j = r s i then (σ j).val s - (τ j).val s else 0) (by
    filter_upwards [sum_signal_eq hC (fun s => (hp s).le) hμ hτ hσ (hp s)] with ω hω
    have h₁ := sub_eq_zero.2 (hω (r s i))
    rw [← Finset.sum_sub_distrib, Finset.sum_filter] at h₁
    rw [← h₁]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp [signal, Matrix.mul_sub, Matrix.sub_mul, *])
  have h₂ := congrFun h i
  simp only [ite_true, Pi.zero_apply] at h₂
  exact sub_eq_zero.1 h₂

/-- **There is exactly one equilibrium**, if the channel tells different covariance matrices apart
and all public signals have a positive probability.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), Theorems 187
and 188. The book refers to Belmega et al. (2010) for the proof. We have not compared the paper. -/
theorem existsUnique_isNashEquilibrium (hC : IsRegular ν H C) (hp : ∀ s, 0 < p s)
    (hne : ∀ i, (C i).Nonempty) (hsep : Separates ν H) :
    ∃! τ, (game ν H p r C).toStrategicGame.IsNashEquilibrium τ := by
  obtain ⟨τ, hτ⟩ := exists_isNashEquilibrium (r := r) hC (fun s => (hp s).le) hne
  exact ⟨τ, hτ, fun σ hσ => (hτ.isCorrelatedEquilibrium_iff_of_forall_mem_support
    (eq_of_separates hC hp hsep hτ)).2 σ hσ⟩

/-- **There is only one correlated equilibrium.** It recommends the equilibrium with probability
one.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), §8.2.2.1,
page 220, if each user treats all others as noise. -/
theorem isCorrelatedEquilibrium_iff (hC : IsRegular ν H C) (hp : ∀ s, 0 < p s)
    (hsep : Separates ν H) {τ : (game ν H p r C).toStrategicGame.Profile}
    (hτ : (game ν H p r C).toStrategicGame.IsNashEquilibrium τ)
    (μ : StdSimplex ℝ (game ν H p r C).toStrategicGame.Profile) :
    (game ν H p r C).toStrategicGame.IsCorrelatedEquilibrium μ ↔ μ = .single τ :=
  (hτ.isCorrelatedEquilibrium_iff_of_forall_mem_support (eq_of_separates hC hp hsep hτ)).1 μ

end

end GameTheoryLib.Examples.MultipleAntennas
