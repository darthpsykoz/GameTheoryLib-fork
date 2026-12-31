module

public import GameTheoryLib.Examples.NormalForm.MultipleAntennas
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Matrix.Order
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Several antennas and fast fading

The channel changes fast, and the users only know its law. The entries of the channel matrices are
independent and have a Gaussian law. A variance profile gives the strength of each entry, and fixed
invertible matrices on both sides describe the correlation of the antennas.

Then the channel tells different covariance matrices apart if each transmit antenna reaches at least
one receive antenna. So there is exactly one equilibrium, and it is also the only correlated
equilibrium. This holds if each user treats all others as noise, and if the receiver decodes the
users one after the other in a random order. If the variance profile of one user is zero, then its
payoff is always zero and the equilibrium is not unique.
-/

namespace GameTheoryLib.Examples.MultipleAntennas

@[expose] public section

open Convexity Filter Function MathlibExtras Matrix MeasureTheory ProbabilityTheory Set
open scoped ComplexOrder

variable {N S R Ω : Type*} {T : N → Type*}

/-! ### Sets of covariance matrices -/

section Budget

variable {A : Type*} [Fintype A] [Fintype S] {p : S → ℝ} {P : ℝ}

/-- The covariance matrices with a budget for the average power. The user can use more power and
other directions for some of the public signals.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), equation
(8.9), and equation (8.2) if there is only one public signal. -/
def budget (p : S → ℝ) (P : ℝ) : Set (S → Matrix A A ℂ) :=
  {x | (∀ s, (x s).PosSemidef) ∧ ∑ s, p s * RCLike.re (x s).trace ≤ P}

private theorem norm_apply_le {x : Matrix A A ℂ} (hx : x.PosSemidef) (a b : A) :
    ‖x a b‖ ≤ 2 * RCLike.re x.trace := by
  classical
  open scoped MatrixOrder in
  obtain ⟨y, hy⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hx.nonneg
  rw [star_eq_conjTranspose] at hy
  have hd (a : A) : RCLike.re (x a a) = ∑ c, ‖y c a‖ ^ 2 := by
    rw [hy, Matrix.mul_apply, map_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [conjTranspose_apply, RCLike.star_def, RCLike.conj_mul]
    norm_cast
  have hle (a : A) : ∑ c, ‖y c a‖ ^ 2 ≤ RCLike.re x.trace := by
    rw [← hd, trace, map_sum]
    exact Finset.single_le_sum (f := fun a => RCLike.re (x.diag a))
      (fun a _ => (RCLike.nonneg_iff.1 hx.diag_nonneg).1) (Finset.mem_univ a)
  have h₁ : ‖x a b‖ ≤ ∑ c, (‖y c a‖ ^ 2 + ‖y c b‖ ^ 2) := by
    rw [hy, Matrix.mul_apply]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ => ?_)
    rw [conjTranspose_apply, norm_mul, norm_star]
    nlinarith [sq_nonneg (‖y c a‖ - ‖y c b‖), sq_nonneg (‖y c a‖ + ‖y c b‖)]
  rw [Finset.sum_add_distrib] at h₁
  linarith [hle a, hle b]

/-- The set with a budget is convex. -/
theorem convex_budget : Convex ℝ (budget (A := A) p P) := by
  intro x hx y hy u v hu hv huv
  refine ⟨fun s => ((hx.1 s).smul hu).add ((hy.1 s).smul hv), ?_⟩
  have h : ∑ s, p s * RCLike.re ((u • x + v • y) s).trace =
      u * ∑ s, p s * RCLike.re (x s).trace + v * ∑ s, p s * RCLike.re (y s).trace := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, trace_add, trace_smul, trace_smul, map_add,
      RCLike.smul_re, RCLike.smul_re]
    ring
  rw [h]
  calc _ ≤ u * P + v * P := add_le_add (mul_le_mul_of_nonneg_left hx.2 hu)
        (mul_le_mul_of_nonneg_left hy.2 hv)
    _ = P := by rw [← add_mul, huv, one_mul]

/-- If all public signals have a positive probability, then the set with a budget is compact. -/
theorem isCompact_budget (hp : ∀ s, 0 < p s) : IsCompact (budget (A := A) p P) := by
  have h₁ : IsCompact (univ.pi fun s => univ.pi fun _ : A => univ.pi fun _ : A =>
      Metric.closedBall (0 : ℂ) (2 * (P / p s))) :=
    isCompact_univ_pi fun s => isCompact_univ_pi fun _ => isCompact_univ_pi fun _ =>
      isCompact_closedBall _ _
  refine IsCompact.of_isClosed_subset (X := S → Matrix A A ℂ) h₁ ?_ fun x hx s _ a _ b _ => ?_
  · have hc (s : S) : Continuous fun x : S → Matrix A A ℂ => RCLike.re (x s).trace :=
      RCLike.continuous_re.comp (continuous_apply s).matrix_trace
    simp only [budget, ofPred_and, ofPred_forall]
    exact (isClosed_iInter fun s => isClosed_setOfPred_posSemidef.preimage
      (continuous_apply s)).inter (isClosed_le
        (continuous_finsetSum _ fun s _ => (hc s).const_mul _) continuous_const)
  · rw [mem_closedBall_zero_iff]
    refine (norm_apply_le (hx.1 s) a b).trans ?_
    have h₂ : p s * RCLike.re (x s).trace ≤ P := (Finset.single_le_sum
      (f := fun s => p s * RCLike.re (x s).trace) (fun s _ => mul_nonneg (hp s).le
        (RCLike.nonneg_iff.1 (hx.1 s).trace_nonneg).1) (Finset.mem_univ s)).trans hx.2
    have h₃ : RCLike.re (x s).trace ≤ P / p s := by
      rw [le_div_iff₀ (hp s)]
      linarith
    linarith

/-- With a budget that is not negative, the user can stay silent. -/
theorem nonempty_budget (hP : 0 ≤ P) : (budget (A := A) p P).Nonempty :=
  ⟨0, fun _ => PosSemidef.zero, by simpa using hP⟩

/-- The covariance matrices with the same budget for each public signal. The user cannot save power
for other signals.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), equation
(8.7). -/
def spatial (S : Type*) (P : ℝ) : Set (S → Matrix A A ℂ) :=
  {x | ∀ s, (x s).PosSemidef ∧ RCLike.re (x s).trace ≤ P}

/-- The user has the same power on all antennas, and chooses the power for each public signal. This
is the case with a choice in time only.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), equation
(8.8). -/
noncomputable def temporal [DecidableEq A] (p : S → ℝ) (P : ℝ) : Set (S → Matrix A A ℂ) :=
  (fun (α : S → ℝ) s => (α s * P) • 1) '' {α | (∀ s, 0 ≤ α s) ∧ ∑ s, p s * α s ≤ 1}

omit [Fintype S] in
private theorem mem_spatial_iff {x : S → Matrix A A ℂ} :
    x ∈ spatial S P ↔ ∀ s, (fun _ => x s) ∈ budget (S := Unit) (A := A) (fun _ => 1) P := by
  simp [spatial, budget]

omit [Fintype S] in
/-- The set with a budget for each signal is convex. -/
theorem convex_spatial : Convex ℝ (spatial (A := A) S P) := by
  intro x hx y hy u v hu hv huv
  exact mem_spatial_iff.2 fun s =>
    convex_budget (mem_spatial_iff.1 hx s) (mem_spatial_iff.1 hy s) hu hv huv

omit [Fintype S] in
/-- The set with a budget for each signal is compact. -/
theorem isCompact_spatial : IsCompact (spatial (A := A) S P) := by
  have h := isCompact_univ_pi fun _ : S => (isCompact_budget (S := Unit) (A := A) (P := P)
    fun _ => zero_lt_one).image (continuous_apply ())
  refine (congrArg IsCompact ?_).mp h
  ext x
  rw [mem_spatial_iff]
  refine ⟨fun hx s => ?_, fun hx s _ => ⟨_, hx s, rfl⟩⟩
  obtain ⟨y, hy, hys⟩ := hx s (mem_univ s)
  have : (fun _ => x s) = y := funext fun _ => hys.symm
  rwa [this]

omit [Fintype A] in
/-- The set with a choice in time only is convex. -/
theorem convex_temporal [DecidableEq A] : Convex ℝ (temporal (A := A) p P) := by
  refine Convex.is_linear_image ?_ ⟨fun a b => ?_, fun c a => ?_⟩
  · intro a ha b hb u v hu hv huv
    refine ⟨fun s => add_nonneg (mul_nonneg hu (ha.1 s)) (mul_nonneg hv (hb.1 s)), ?_⟩
    have h : ∑ s, p s * (u • a + v • b) s = u * ∑ s, p s * a s + v * ∑ s, p s * b s := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
      ring
    rw [h, ← huv]
    exact add_le_add (mul_le_of_le_one_right hu ha.2) (mul_le_of_le_one_right hv hb.2)
  · funext s
    simp [add_mul, add_smul]
  · funext s
    simp [mul_assoc, mul_smul]

omit [Fintype A] in
/-- The set with a choice in time only is compact. -/
theorem isCompact_temporal [DecidableEq A] (hp : ∀ s, 0 < p s) :
    IsCompact (temporal (A := A) p P) := by
  refine IsCompact.image ?_ (continuous_pi fun s => by fun_prop)
  refine (isCompact_Icc (a := (0 : S → ℝ)) (b := fun s => 1 / p s)).of_isClosed_subset ?_
    fun α hα => ⟨hα.1, fun s => ?_⟩
  · simp only [ofPred_and, ofPred_forall]
    exact (isClosed_iInter fun s => isClosed_le continuous_const (continuous_apply s)).inter
      (isClosed_le (by fun_prop) continuous_const)
  · rw [le_div_iff₀ (hp s), mul_comm]
    exact (Finset.single_le_sum (f := fun s => p s * α s)
      (fun s _ => mul_nonneg (hp s).le (hα.1 s)) (Finset.mem_univ s)).trans hα.2

omit [Fintype A] in
/-- The matrices with a choice in time only are positive semidefinite. -/
theorem posSemidef_of_mem_temporal [Finite A] [DecidableEq A] (hP : 0 ≤ P) {x : S → Matrix A A ℂ}
    (hx : x ∈ temporal p P) (s : S) : (x s).PosSemidef := by
  obtain ⟨α, hα, rfl⟩ := hx
  exact PosSemidef.one.smul (mul_nonneg (hα.1 s) hP)

omit [Fintype A] in
/-- The user can stay silent. -/
theorem nonempty_temporal [DecidableEq A] : (temporal (A := A) p P).Nonempty :=
  ⟨_, 0, ⟨fun _ => le_rfl, by simp⟩, rfl⟩

end Budget

/-! ### The channel -/

variable [Fintype N] [DecidableEq N] [∀ i, Fintype (T i)]

/-- A channel with fixed matrices `V i` and `W i` on both sides, a variance profile `v i`, and
the random entries `ω i a b`.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), equation
(8.10), where `V i` and `W i` are unitary. The number `v i a b` is the standard deviation of the
entry. -/
def profileChannel [Fintype R] (V : N → Matrix R R ℂ) (W : ∀ i, Matrix (T i) (T i) ℂ)
    (v : ∀ i, R → T i → ℝ) (ω : ∀ i, R → T i → ℂ) (i : N) : Matrix R (T i) ℂ :=
  V i * Matrix.of (fun a b => v i a b * ω i a b) * W i

variable [Fintype R] [DecidableEq R] [∀ i, DecidableEq (T i)]
  {V : N → Matrix R R ℂ} {W : ∀ i, Matrix (T i) (T i) ℂ} {v : ∀ i, R → T i → ℝ}

omit [Fintype N] [DecidableEq N] [DecidableEq R] [∀ i, DecidableEq (T i)] in
private theorem continuous_profileChannel :
    Continuous (profileChannel (R := R) (T := T) V W v) := by
  refine continuous_pi fun i => (continuous_const.matrix_mul ?_).matrix_mul continuous_const
  exact continuous_pi fun a => continuous_pi fun b =>
    continuous_const.mul
      ((continuous_apply b).comp ((continuous_apply a).comp (continuous_apply i)))

omit [Fintype R] [DecidableEq R] in
/-- A quadratic expression in matrices that is zero on a complex subspace is zero for all pairs. -/
private theorem mul_mul_conjTranspose_eq_zero {A : Type*} [Fintype A] {x : Matrix A A ℂ}
    {M M' : Matrix R A ℂ} (h : ∀ c : ℂ, (M + c • M') * x * (M + c • M')ᴴ = 0)
    (h₀ : M' * x * M'ᴴ = 0) :
    M * x * M'ᴴ = 0 := by
  have h₁ : M * x * Mᴴ = 0 := by simpa using h 0
  have h₂ := h 1
  have h₃ := h Complex.I
  simp only [Matrix.add_mul, Matrix.mul_add, conjTranspose_add, conjTranspose_smul,
    Matrix.smul_mul, Matrix.mul_smul, h₀, h₁, one_smul, smul_zero, zero_add,
    add_zero, RCLike.star_def, Complex.conj_I] at h₂ h₃
  have h₄ : M' * x * Mᴴ = -(M * x * M'ᴴ) := by
    rw [eq_neg_iff_add_eq_zero]
    exact h₂
  rw [h₄] at h₃
  have h₅ : (2 * Complex.I) • (M * x * M'ᴴ) = 0 := by
    rw [← neg_eq_zero, ← h₃]
    module
  exact (smul_eq_zero.1 h₅).resolve_left (by simp)

omit [DecidableEq N] in
/-- **The channel tells different covariance matrices apart** if the fixed matrices are invertible
and each transmit antenna reaches at least one receive antenna. The law of the random entries only
has to give a positive probability to each nonempty open set. -/
theorem separates_profileChannel {ν : Measure (∀ i, R → T i → ℂ)} [ν.IsOpenPosMeasure]
    (hV : ∀ i, IsUnit (V i)) (hW : ∀ i, IsUnit (W i)) (hv : ∀ i b, ∃ a, v i a b ≠ 0) :
    Separates ν (profileChannel V W v) := by
  classical
  intro x hx
  have hc : Continuous fun ω => ∑ i, signal (profileChannel V W v ω) x i :=
    continuous_finsetSum _ fun i _ =>
      ((continuous_apply i |>.comp continuous_profileChannel).matrix_mul
        continuous_const).matrix_mul
          (continuous_apply i |>.comp continuous_profileChannel).matrix_conjTranspose
  have h₀ := congrFun ((hc.ae_eq_iff_eq ν continuous_const).1 hx)
  funext i
  -- Only user `i` sends, and its matrix has the entries `g`.
  let M (g : R → T i → ℂ) : Matrix R (T i) ℂ := Matrix.of fun a b => v i a b * g a b
  let z := W i * x i * (W i)ᴴ
  have h₁ (g : R → T i → ℂ) : M g * z * (M g)ᴴ = 0 := by
    have h := h₀ (Pi.single i g)
    beta_reduce at h
    rw [Finset.sum_eq_single i (fun j _ hj => ?_) (by simp)] at h
    swap
    · have : profileChannel V W v (Pi.single i g) j = 0 := by
        rw [profileChannel, Pi.single_eq_of_ne hj]
        simp only [Pi.zero_apply, mul_zero]
        exact (congrArg (· * W j) (Matrix.mul_zero (V j))).trans (Matrix.zero_mul _)
      rw [signal, this, Matrix.zero_mul, Matrix.zero_mul]
    have h₂ : signal (profileChannel V W v (Pi.single i g)) x i =
        V i * (M g * z * (M g)ᴴ) * (V i)ᴴ := by
      rw [signal, profileChannel, Pi.single_eq_same]
      simp only [M, z, conjTranspose_mul, Matrix.mul_assoc]
    rw [h₂] at h
    exact ((hV i).mul_right_eq_zero.1 ((hV i).star.mul_left_eq_zero.1 h))
  have hadd (g g' : R → T i → ℂ) (c : ℂ) : M g + c • M g' = M (g + c • g') := by
    ext a b
    simp only [M, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    ring
  have h₂ (g g' : R → T i → ℂ) : M g * z * (M g')ᴴ = 0 :=
    mul_mul_conjTranspose_eq_zero (fun c => by rw [hadd]; exact h₁ _) (h₁ g')
  have hz : z = 0 := by
    ext b b'
    obtain ⟨a, ha⟩ := hv i b
    obtain ⟨a', ha'⟩ := hv i b'
    have hM {a : R} {b : T i} (ha : v i a b ≠ 0) :
        M (Pi.single a (Pi.single b ((v i a b : ℂ)⁻¹))) = Matrix.single a b 1 := by
      ext c d
      rcases eq_or_ne a c with rfl | hc
      · rcases eq_or_ne b d with rfl | hd
        · simp [M, ha]
        · simp [M, hd]
      · simp [M, hc]
    have h₃ := h₂ (Pi.single a (Pi.single b ((v i a b : ℂ)⁻¹)))
      (Pi.single a' (Pi.single b' ((v i a' b' : ℂ)⁻¹)))
    rw [hM ha, hM ha'] at h₃
    have h₄ := congrFun (congrFun h₃ a) a'
    simpa [Matrix.mul_apply, Matrix.single_apply] using h₄
  exact (hW i).mul_right_eq_zero.1 ((hW i).star.mul_left_eq_zero.1 hz)

omit [Fintype N] [DecidableEq N] [DecidableEq R] [∀ i, DecidableEq (T i)] in
/-- A channel with finite second moments and compact convex sets of covariance matrices satisfy the
conditions of the game. -/
theorem isRegular_profileChannel [Finite N] {ν : Measure (∀ i, R → T i → ℂ)}
    (hν : ∀ i a b, MemLp (fun ω => ω i a b) 2 ν) {C : ∀ i, Set (S → Matrix (T i) (T i) ℂ)}
    (hv : ∀ i, Convex ℝ (C i)) (hc : ∀ i, IsCompact (C i))
    (hpsd : ∀ i, ∀ x ∈ C i, ∀ s, (x s).PosSemidef) :
    IsRegular ν (profileChannel V W v) C where
  measurable := by
    have := Fintype.ofFinite N
    have _ (i : N) : TopologicalSpace.PseudoMetrizableSpace (Matrix R (T i) ℂ) :=
      inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (R → T i → ℂ))
    exact continuous_profileChannel.aestronglyMeasurable
  integrable i a b := by
    have h : MemLp (fun ω => profileChannel V W v ω i a b) 2 ν := by
      have h₁ : (fun ω => profileChannel V W v ω i a b) =
          fun ω => ∑ d, ∑ c, V i a c * (v i c d * ω i c d) * W i d b := by
        funext ω
        simp only [profileChannel, Matrix.mul_apply, Matrix.of_apply, Finset.sum_mul]
      rw [h₁]
      exact memLp_finsetSum _ fun d _ => memLp_finsetSum _ fun c _ =>
        (((hν i c d).const_mul _).const_mul _).mul_const _
    exact h.integrable_norm_pow two_ne_zero
  convex := hv
  isCompact := hc
  posSemidef := hpsd

/-! ### The Gaussian law -/

/-- A complex number whose real part and imaginary part are independent and Gaussian, with mean zero
and variance one half. So the mean of the square of the absolute value is one. -/
noncomputable def complexGaussian : Measure ℂ :=
  ((gaussianReal 0 (1 / 2)).prod (gaussianReal 0 (1 / 2))).map Complex.equivRealProdCLM.symm

/-- All entries of all channels are independent and have the same Gaussian law. -/
noncomputable def gaussianEntries (R : Type*) (T : N → Type*) [Fintype R] [∀ i, Fintype (T i)] :
    Measure (∀ i, R → T i → ℂ) :=
  Measure.pi fun _ => Measure.pi fun _ => Measure.pi fun _ => complexGaussian

instance : IsProbabilityMeasure complexGaussian :=
  (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance

instance : complexGaussian.IsOpenPosMeasure where
  open_pos U hU hne := by
    have _ : (gaussianReal 0 (1 / 2)).IsOpenPosMeasure :=
      (gaussianReal_absolutelyContinuous' 0 (by simp)).isOpenPosMeasure
    rw [complexGaussian, Measure.map_apply (by fun_prop) hU.measurableSet]
    exact (hU.preimage Complex.equivRealProdCLM.symm.continuous).measure_ne_zero _
      (hne.preimage Complex.equivRealProdCLM.symm.surjective)

instance : IsProbabilityMeasure (gaussianEntries R T) := by
  unfold gaussianEntries
  infer_instance

instance : (gaussianEntries R T).IsOpenPosMeasure := by
  unfold gaussianEntries
  infer_instance

private theorem memLp_complexGaussian : MemLp id 2 complexGaussian := by
  have h₁ : MemLp id 2 (gaussianReal 0 (1 / 2)) := memLp_id_gaussianReal' 2 (by simp)
  have h₂ := (h₁.comp_measurePreserving (measurePreserving_fst (μ := gaussianReal 0 (1 / 2))
    (ν := gaussianReal 0 (1 / 2)))).ofReal (K := ℂ)
  have h₃ := (h₁.comp_measurePreserving (measurePreserving_snd (μ := gaussianReal 0 (1 / 2))
    (ν := gaussianReal 0 (1 / 2)))).ofReal (K := ℂ)
  rw [complexGaussian, memLp_map_measure_iff aestronglyMeasurable_id (by fun_prop)]
  refine (h₂.add (h₃.mul_const Complex.I)).ae_eq (.of_forall fun x => ?_)
  simp [Complex.equivRealProdCLM_symm_apply]

omit [DecidableEq N] [DecidableEq R] [∀ i, DecidableEq (T i)] in
/-- The entries have finite second moments. -/
theorem memLp_gaussianEntries (i : N) (a : R) (b : T i) :
    MemLp (fun ω => ω i a b) 2 (gaussianEntries R T) := by
  have h₁ := measurePreserving_eval (fun i : N => Measure.pi fun _ : R =>
    Measure.pi fun _ : T i => complexGaussian) i
  have h₂ := measurePreserving_eval (fun _ : R => Measure.pi fun _ : T i => complexGaussian) a
  have h₃ := measurePreserving_eval (fun _ : T i => complexGaussian) b
  exact memLp_complexGaussian.comp_measurePreserving (h₃.comp (h₂.comp h₁))

/-! ### One equilibrium -/

section Main

variable {p : S → ℝ} {r : S → N → ℕ} {C : ∀ i, Set (S → Matrix (T i) (T i) ℂ)} [Fintype S]

/-- **With fast fading, there is exactly one equilibrium**, for all orders of decoding and all
compact convex sets of covariance matrices. The entries have a Gaussian law, the fixed matrices on
both sides are invertible, and each transmit antenna reaches at least one receive antenna.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), Theorems 187
and 188. The book does not say that each transmit antenna must reach a receive antenna. It refers to
Belmega et al. (2010) for the proof. We have not compared the paper. -/
theorem existsUnique_isNashEquilibrium_fading (hp : ∀ s, 0 < p s) (hV : ∀ i, IsUnit (V i))
    (hW : ∀ i, IsUnit (W i)) (hv : ∀ i b, ∃ a, v i a b ≠ 0) (hC : ∀ i, Convex ℝ (C i))
    (hc : ∀ i, IsCompact (C i)) (hpsd : ∀ i, ∀ x ∈ C i, ∀ s, (x s).PosSemidef)
    (hne : ∀ i, (C i).Nonempty) :
    ∃! τ, (game (gaussianEntries R T) (profileChannel V W v) p r
      C).toStrategicGame.IsNashEquilibrium τ :=
  existsUnique_isNashEquilibrium
    (isRegular_profileChannel memLp_gaussianEntries hC hc hpsd) hp hne
    (separates_profileChannel hV hW hv)

/-- **With fast fading, the equilibrium is also the only correlated equilibrium.**

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), §8.2.2.1,
page 220, if each user treats all others as noise. -/
theorem isCorrelatedEquilibrium_iff_fading (hp : ∀ s, 0 < p s) (hV : ∀ i, IsUnit (V i))
    (hW : ∀ i, IsUnit (W i)) (hv : ∀ i b, ∃ a, v i a b ≠ 0) (hC : ∀ i, Convex ℝ (C i))
    (hc : ∀ i, IsCompact (C i)) (hpsd : ∀ i, ∀ x ∈ C i, ∀ s, (x s).PosSemidef)
    {τ : (game (gaussianEntries R T) (profileChannel V W v) p r C).toStrategicGame.Profile}
    (hτ : (game (gaussianEntries R T) (profileChannel V W v) p r
      C).toStrategicGame.IsNashEquilibrium τ)
    (μ : StdSimplex ℝ (game (gaussianEntries R T) (profileChannel V W v) p r
      C).toStrategicGame.Profile) :
    (game (gaussianEntries R T) (profileChannel V W v) p r
      C).toStrategicGame.IsCorrelatedEquilibrium μ ↔ μ = .single τ :=
  isCorrelatedEquilibrium_iff (isRegular_profileChannel memLp_gaussianEntries hC hc hpsd) hp
    (separates_profileChannel hV hW hv) hτ μ

/-- **Each user treats all others as noise.** There is only one public signal, and all users are
decoded at the same time.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), Theorem 187.
The book does not say that each transmit antenna must reach a receive antenna. -/
theorem existsUnique_isNashEquilibrium_sameTime (hV : ∀ i, IsUnit (V i)) (hW : ∀ i, IsUnit (W i))
    (hv : ∀ i b, ∃ a, v i a b ≠ 0) {P : N → ℝ} (hP : ∀ i, 0 ≤ P i) :
    ∃! τ, (game (gaussianEntries R T) (profileChannel V W v) (fun _ : Unit => 1) (fun _ _ => 0)
      fun i => budget (fun _ => 1) (P i)).toStrategicGame.IsNashEquilibrium τ :=
  existsUnique_isNashEquilibrium_fading (fun _ => one_pos) hV hW hv (fun _ => convex_budget)
    (fun _ => isCompact_budget fun _ => one_pos) (fun _ _ hx => hx.1)
    fun i => nonempty_budget (hP i)

/-- The places for a receiver that decodes the users one after the other. For the order `π`, user
`i` is decoded at time `π i`. The interference comes from the users that are decoded later, see
`lt_iff_backwards`. -/
def backwards (π : N ≃ Fin (Fintype.card N)) (i : N) : ℕ := (π i).rev

omit [DecidableEq N] in
/-- A user gets interference from another user if and only if the other user is decoded later. -/
theorem lt_iff_backwards (π : N ≃ Fin (Fintype.card N)) {i j : N} :
    (j ≠ i ∧ backwards π j ≤ backwards π i) ↔ π i < π j := by
  rw [backwards, backwards, ← Fin.le_def, Fin.rev_le_rev, lt_iff_le_and_ne, and_comm, ne_comm,
    π.injective.ne_iff]

/-- **The receiver decodes the users one after the other.** The order is random, and each user has a
budget for the average power over all orders.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), Theorem 188.
The book does not say that all orders must have a positive probability, and that each transmit
antenna must reach a receive antenna. -/
theorem existsUnique_isNashEquilibrium_oneAfterOther {p : (N ≃ Fin (Fintype.card N)) → ℝ}
    (hp : ∀ π, 0 < p π) (hV : ∀ i, IsUnit (V i)) (hW : ∀ i, IsUnit (W i))
    (hv : ∀ i b, ∃ a, v i a b ≠ 0) {P : N → ℝ} (hP : ∀ i, 0 ≤ P i) :
    ∃! τ, (game (gaussianEntries R T) (profileChannel V W v) p backwards
      fun i => budget p (P i)).toStrategicGame.IsNashEquilibrium τ :=
  existsUnique_isNashEquilibrium_fading hp hV hW hv (fun _ => convex_budget)
    (fun _ => isCompact_budget hp) (fun _ _ hx => hx.1) fun i => nonempty_budget (hP i)

end Main

end

end GameTheoryLib.Examples.MultipleAntennas
