module

public import GameTheoryLib.NormalForm.TwoPlayer
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.SaddlePoint

import GameTheoryLib.NormalForm.ZeroSum.Minimax
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.Strict
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# An election with uncertain votes

Two candidates choose positions in a convex set. Each voter has a concave utility of the position
of the winner. The candidates do not know the votes. They only know the probability that a voter
votes for the first candidate, and it depends on the two utilities. Each candidate maximizes the
expected number of votes. This is a zero-sum game.

* If the probabilities are concave in the first utility and convex in the second, then the game has
  an equilibrium (`exists_isSaddlePointOn_election`).
* If the probability only depends on the difference of the utilities, then both candidates choose
  the position with the largest sum of the utilities in each equilibrium
  (`eq_and_isMaxOn_sum_of_isSaddlePointOn`).
* If it only depends on the quotient, then both choose the position with the largest product
  (`eq_and_isMaxOn_sum_log_of_isSaddlePointOn`).

For the last two results, the derivative of the probability must be positive, not only the function
increasing, see `GameTheoryLib.Examples.CubicVoters`.
-/

namespace GameTheoryLib

public section

open Set

variable {I E : Type*} [Fintype I]

/-- An election with two candidates. The second player chooses the position `x` of the first
candidate and maximizes the expected number of votes for this candidate. The first player chooses
the position `y` of the other candidate and minimizes this number. Voter `i` votes for `x` with the
probability `p i (u i x) (u i y)`.

Reference: Banks, *Strategic Aspects of Political Systems* (2002), §5. -/
@[expose]
def election (p : I → ℝ → ℝ → ℝ) (u : I → E → ℝ) : ZeroSumGame E E ℝ :=
  ⟨fun y x => ∑ i, p i (u i x) (u i y)⟩

section Existence

variable [TopologicalSpace E] [AddCommGroup E] [Module ℝ E] [IsTopologicalAddGroup E]
  [ContinuousSMul ℝ E] {X : Set E} {p : I → ℝ → ℝ → ℝ} {u : I → E → ℝ}

/-- **An equilibrium exists.** Let the set of positions be compact and convex, and let the utilities
be positive, continuous and concave. Let the probability of a vote be increasing and concave in the
utility of the own position, and decreasing and convex in the utility of the other position. Then
the election has an equilibrium.

Reference: Banks, *Strategic Aspects of Political Systems* (2002), Proposition 11 (a). -/
theorem exists_isSaddlePointOn_election (hne : X.Nonempty) (hX : IsCompact X)
    (hu₀ : ∀ i, ∀ x ∈ X, 0 < u i x) (huc : ∀ i, ContinuousOn (u i) X)
    (hu : ∀ i, ConcaveOn ℝ X (u i))
    (hp₁ : ∀ i, ∀ t > 0, MonotoneOn (fun s => p i s t) (Ioi 0) ∧
      ConcaveOn ℝ (Ioi 0) fun s => p i s t)
    (hp₂ : ∀ i, ∀ s > 0, AntitoneOn (p i s) (Ioi 0) ∧ ConvexOn ℝ (Ioi 0) (p i s)) :
    ∃ y ∈ X, ∃ x ∈ X, IsSaddlePointOn X X (election p u).cost y x := by
  have hv : Convex ℝ X ∨ IsEmpty I := by
    rcases isEmpty_or_nonempty I with h | ⟨⟨i⟩⟩
    · exact .inr h
    · exact .inl (hu i).1
  rcases hv with hv | hI
  swap
  · obtain ⟨z, hz⟩ := hne
    exact ⟨z, hz, z, hz, fun y _ x _ => by simp [election]⟩
  -- The expected number of votes is concave in the own position.
  have hcav : ∀ y ∈ X, ConcaveOn ℝ X ((election p u).cost y) := fun y hy =>
    ⟨hv, fun a ha b hb s t hs ht hst => by
      simp only [election, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      have h₁ := (hu i).2 ha hb hs ht hst
      have h₂ := (hp₁ i _ (hu₀ i y hy)).2.2 (hu₀ i a ha) (hu₀ i b hb) hs ht hst
      have h₃ := (convex_Ioi (0 : ℝ)) (hu₀ i a ha) (hu₀ i b hb) hs ht hst
      exact h₂.trans ((hp₁ i _ (hu₀ i y hy)).1 h₃ (hu₀ i _ (hv ha hb hs ht hst)) h₁)⟩
  -- It is convex in the position of the other candidate.
  have hvex : ∀ x ∈ X, ConvexOn ℝ X fun y => (election p u).cost y x := fun x hx =>
    ⟨hv, fun a ha b hb s t hs ht hst => by
      simp only [election, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      have h₁ := (hu i).2 ha hb hs ht hst
      have h₂ := (hp₂ i _ (hu₀ i x hx)).2.2 (hu₀ i a ha) (hu₀ i b hb) hs ht hst
      have h₃ := (convex_Ioi (0 : ℝ)) (hu₀ i a ha) (hu₀ i b hb) hs ht hst
      exact ((hp₂ i _ (hu₀ i x hx)).1 h₃ (hu₀ i _ (hv ha hb hs ht hst)) h₁).trans h₂⟩
  have hc₁ : ∀ y ∈ X, ContinuousOn ((election p u).cost y) X := fun y hy =>
    continuousOn_finsetSum _ fun i _ =>
      ((hp₁ i _ (hu₀ i y hy)).2.continuousOn isOpen_Ioi).comp (huc i) fun x hx => hu₀ i x hx
  have hc₂ : ∀ x ∈ X, ContinuousOn (fun y => (election p u).cost y x) X := fun x hx =>
    continuousOn_finsetSum _ fun i _ =>
      ((hp₂ i _ (hu₀ i x hx)).2.continuousOn isOpen_Ioi).comp (huc i) fun y hy => hu₀ i y hy
  exact (election p u).exists_isSaddlePointOn hne hX hne hX hc₂ hc₁ hvex hcav

end Existence

section Position

variable [AddCommGroup E] [Module ℝ E] {X : Set E} {u : I → E → ℝ} {x y : E}

/-- A position that is best against `b` also maximizes a weighted sum of the utilities. The weights
are the derivatives of the probability. -/
private theorem sum_deriv_mul_le {q q' : ℝ → ℝ} (hq : Monotone q)
    (hq' : ∀ t, HasDerivAt q (q' t) t) (hu : ∀ i, ConcaveOn ℝ X (u i)) {b : I → ℝ} (hx : x ∈ X)
    (h : ∀ z ∈ X, ∑ i, q (u i z - b i) ≤ ∑ i, q (u i x - b i)) {z : E} (hz : z ∈ X) :
    ∑ i, q' (u i x - b i) * u i z ≤ ∑ i, q' (u i x - b i) * u i x := by
  let f (t : ℝ) := ∑ i, q (u i x - b i + t * (u i z - u i x))
  have hf : HasDerivAt f (∑ i, q' (u i x - b i) * (u i z - u i x)) 0 := by
    refine HasDerivAt.fun_sum fun i _ => ?_
    have h₁ : HasDerivAt (fun t : ℝ => u i x - b i + t * (u i z - u i x)) (u i z - u i x) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (u i z - u i x)).const_add (u i x - b i)
    exact HasDerivAt.comp (0 : ℝ) (by simpa using hq' (u i x - b i)) h₁
  have hle : ∀ t ∈ Ioo (0 : ℝ) 1, f t ≤ f 0 := fun t ht => by
    rcases isEmpty_or_nonempty I with hI | ⟨⟨j⟩⟩
    · simp [f]
    have hmem : (1 - t) • x + t • z ∈ X :=
      (hu j).1 hx hz (by linarith [ht.2]) ht.1.le (by ring)
    have h₁ : f t ≤ ∑ i, q (u i ((1 - t) • x + t • z) - b i) :=
      Finset.sum_le_sum fun i _ => hq (by
        have := (hu i).2 hx hz (by linarith [ht.2] : 0 ≤ 1 - t) ht.1.le (by ring)
        simp only [smul_eq_mul] at this
        linarith)
    have h₂ : f 0 = ∑ i, q (u i x - b i) := by simp [f]
    rw [h₂]
    exact h₁.trans (h _ hmem)
  have h₁ : ∑ i, q' (u i x - b i) * (u i z - u i x) ≤ 0 := by
    have h₂ := (hasDerivAt_iff_tendsto_slope_zero.1 hf).mono_left
      (nhdsWithin_mono 0 fun t (ht : 0 < t) => ht.ne' : nhdsWithin (0 : ℝ) (Ioi 0) ≤ _)
    refine le_of_tendsto h₂ ?_
    filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
    rw [zero_add, smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_pos.2 ht.1).le (sub_nonpos.2 (hle t ht))
  simp only [mul_sub, Finset.sum_sub_distrib] at h₁
  linarith

/-- A strictly concave function has at most one maximum. -/
private theorem eq_of_forall_le [Nonempty I] (hu : ∀ i, StrictConcaveOn ℝ X (u i)) {w : I → ℝ}
    (hw : ∀ i, 0 < w i) (hx : x ∈ X) (hy : y ∈ X)
    (h : ∀ z ∈ X, ∑ i, w i * u i z ≤ ∑ i, w i * u i x)
    (h' : ∀ z ∈ X, ∑ i, w i * u i z ≤ ∑ i, w i * u i y) : x = y := by
  by_contra hne
  have h₁ : (2⁻¹ : ℝ) • x + (2⁻¹ : ℝ) • y ∈ X :=
    (hu (Classical.arbitrary I)).1 hx hy (by norm_num) (by norm_num) (by norm_num)
  have h₂ : ∑ i, w i * (2⁻¹ * u i x + 2⁻¹ * u i y) <
      ∑ i, w i * u i ((2⁻¹ : ℝ) • x + (2⁻¹ : ℝ) • y) :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ =>
      mul_lt_mul_of_pos_left ((hu i).2 hx hy hne (by norm_num) (by norm_num) (by norm_num)) (hw i)
  have h₃ : ∑ i, w i * (2⁻¹ * u i x + 2⁻¹ * u i y) =
      2⁻¹ * ∑ i, w i * u i x + 2⁻¹ * ∑ i, w i * u i y := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have := h _ h₁
  have := h x hx
  have := h y hy
  have := h' x hx
  linarith

/-- **The largest sum of the utilities.** Let the utilities be strictly concave, and let the
probability of a vote be a function of the difference of the utilities with a positive derivative.
Then in each equilibrium, both candidates choose the position with the largest sum of the utilities.

Reference: Banks, *Strategic Aspects of Political Systems* (2002), Proposition 11 (b), where the
function is only increasing and differentiable. -/
theorem eq_and_isMaxOn_sum_of_isSaddlePointOn [Nonempty I] {q q' : ℝ → ℝ}
    (hq : ∀ t, HasDerivAt q (q' t) t) (hq' : ∀ t, 0 < q' t)
    (hu : ∀ i, StrictConcaveOn ℝ X (u i)) (hx : x ∈ X) (hy : y ∈ X)
    (h : IsSaddlePointOn X X (election (fun _ s t => q (s - t)) u).cost y x) :
    x = y ∧ IsMaxOn (fun z => ∑ i, u i z) X x := by
  have hmono : Monotone q := monotone_of_deriv_nonneg (fun t => (hq t).differentiableAt) fun t => by
    rw [(hq t).deriv]
    exact (hq' t).le
  have hu' : ∀ i, ConcaveOn ℝ X (u i) := fun i => (hu i).concaveOn
  have h₁ : ∀ z ∈ X, ∑ i, q' (u i x - u i y) * u i z ≤ ∑ i, q' (u i x - u i y) * u i x :=
    fun z hz => sum_deriv_mul_le hmono hq hu' hx (fun z hz => h y hy z hz) hz
  -- The other candidate has the same problem for the probability `-q (-t)`.
  have h₂ : ∀ z ∈ X, ∑ i, q' (u i x - u i y) * u i z ≤ ∑ i, q' (u i x - u i y) * u i y := by
    intro z hz
    have h₃ := sum_deriv_mul_le (q := fun t => -q (-t)) (q' := fun t => q' (-t))
      (b := fun i => u i x) (fun s t hst => neg_le_neg (hmono (neg_le_neg hst)))
      (fun t => by simpa using ((hq (-t)).comp t (hasDerivAt_neg t)).fun_neg) hu' hy
      (fun z hz => by
        have := h z hz x hx
        simpa only [election, neg_sub, Finset.sum_neg_distrib, neg_le_neg_iff] using this) hz
    simpa only [neg_sub] using h₃
  have hxy := eq_of_forall_le hu (fun i => hq' _) hx hy h₁ h₂
  refine ⟨hxy, fun z hz => ?_⟩
  have h₃ := h₁ z hz
  simp only [hxy, sub_self, ← Finset.mul_sum] at h₃ ⊢
  exact le_of_mul_le_mul_left h₃ (hq' 0)

/-- **The largest product of the utilities.** Let the utilities be positive and strictly concave,
and let the probability of a vote be a function of the quotient of the utilities with a positive
derivative. Then in each equilibrium, both candidates choose the position with the largest product
of the utilities.

Reference: Banks, *Strategic Aspects of Political Systems* (2002), Proposition 11 (c), where the
function is only increasing and differentiable. -/
theorem eq_and_isMaxOn_sum_log_of_isSaddlePointOn [Nonempty I] {q q' : ℝ → ℝ}
    (hq : ∀ t > 0, HasDerivAt q (q' t) t) (hq' : ∀ t > 0, 0 < q' t) (hu₀ : ∀ i, ∀ z ∈ X, 0 < u i z)
    (hu : ∀ i, StrictConcaveOn ℝ X (u i)) (hx : x ∈ X) (hy : y ∈ X)
    (h : IsSaddlePointOn X X (election (fun _ s t => q (s / t)) u).cost y x) :
    x = y ∧ IsMaxOn (fun z => ∑ i, Real.log (u i z)) X x := by
  refine eq_and_isMaxOn_sum_of_isSaddlePointOn (q := fun t => q (Real.exp t))
    (q' := fun t => q' (Real.exp t) * Real.exp t)
    (fun t => (hq _ (Real.exp_pos t)).comp t (Real.hasDerivAt_exp t))
    (fun t => mul_pos (hq' _ (Real.exp_pos t)) (Real.exp_pos t)) (fun i => ?_) hx hy
    fun b hb a ha => ?_
  · refine ⟨(hu i).1, fun a ha b hb hab s t hs ht hst => ?_⟩
    have h₁ := strictConcaveOn_log_Ioi.concaveOn.2 (hu₀ i a ha) (hu₀ i b hb) hs.le ht.le hst
    refine h₁.trans_lt (Real.log_lt_log ?_ ((hu i).2 ha hb hab hs ht hst))
    exact (convex_Ioi (0 : ℝ)) (hu₀ i a ha) (hu₀ i b hb) hs.le ht.le hst
  · have h₁ : ∀ a ∈ X, ∀ b ∈ X, ∑ i, q (Real.exp (Real.log (u i a) - Real.log (u i b))) =
        ∑ i, q (u i a / u i b) := fun a ha b hb => Finset.sum_congr rfl fun i _ => by
      rw [Real.exp_sub, Real.exp_log (hu₀ i a ha), Real.exp_log (hu₀ i b hb)]
    simp only [election, h₁ x hx b hb, h₁ a ha y hy]
    exact h b hb a ha

end Position

end

end GameTheoryLib
