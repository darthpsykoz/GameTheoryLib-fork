module

public import GameTheoryLib.Population.PlayingTheField

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# How many seeds should fly away?

Each plant owns one place and has the same number of seeds. It chooses the fraction `r` of the seeds
that the wind carries to other places. The other seeds fall down at home. Only the fraction `s` of
the seeds in the wind survives, with `0 < s < 1`. In the next year, one seed grows at each place,
and all seeds at this place have the same chance.

If many seeds stay at home, then they mainly compete with each other. So it is good to send seeds
away, even if most of them die. The fraction `1 / (2 - s)` is the only equilibrium
(`isEquilibrium_iff`), and it is more than one half (`one_half_lt_fraction`). It has a uniform
invasion barrier (`hasUniformInvasionBarrier`): plants with another fraction cannot enter the
population if their share is small.

Reference: Hammerstein & Selten, *Game Theory and Evolutionary Biology*, Handbook of Game Theory 2
(1994), ch. 28, page 942, describes this model of Hamilton and May in words. The equations and the
proofs here are our own.
-/

namespace GameTheoryLib.Examples.SeedDispersal

open Filter Set
open scoped Topology

public section

/-- The expected number of places that the seeds of one plant win.

The share `1 - ε` of the plants sends away the fraction `p`, and the share `ε` sends away `q`. So
`s * ((1 - ε) * p + ε * q)` seeds from the wind arrive at each place, if each plant has one unit of
seeds. The first term is the chance to win the own place. The second term is for the seeds of the
plant that survive in the wind and arrive at places of both kinds. -/
@[expose] noncomputable def game (s : ℝ) : FieldGame ℝ where
  strategies := Icc 0 1
  payoff r p q ε := (1 - r) / (1 - r + s * ((1 - ε) * p + ε * q)) +
    s * r * ((1 - ε) / (1 - p + s * ((1 - ε) * p + ε * q)) +
      ε / (1 - q + s * ((1 - ε) * p + ε * q)))

/-- The fraction of the seeds in the wind at the equilibrium. -/
@[expose] noncomputable def fraction (s : ℝ) : ℝ := 1 / (2 - s)

variable {s : ℝ}

/-- Even if almost all seeds in the wind die, more than half of the seeds should fly away. -/
theorem one_half_lt_fraction (hs₀ : 0 < s) (hs₁ : s < 1) : 1 / 2 < fraction s :=
  one_div_lt_one_div_of_lt (by linarith) (by linarith)

/-- Some seeds stay at home. -/
theorem fraction_lt_one (hs₁ : s < 1) : fraction s < 1 := by
  rw [fraction, div_lt_one (by linarith)]
  linarith

private theorem fraction_mul (hs₁ : s < 1) : fraction s * (2 - s) = 1 :=
  div_mul_cancel₀ _ (by linarith)

private theorem payoff_zero (r p q : ℝ) : (game s).payoff r p q 0 =
    (1 - r) / (1 - r + s * p) + s * r / (1 - p + s * p) := by
  simp [game, div_eq_mul_inv]

private theorem payoff_same (r p ε : ℝ) :
    (game s).payoff r p p ε = (game s).payoff r p p 0 := by
  rw [payoff_zero]
  have h : (1 - ε) * p + ε * p = p := by ring
  simp only [game, h]
  rw [← add_div, sub_add_cancel, mul_one_div]

/-- The gain of a plant that sends away `r` and not `x`, if all others send away `x`. -/
private theorem payoff_sub {r x : ℝ} (hr : 1 - r + s * x ≠ 0) (hx : 1 - x + s * x ≠ 0) :
    (game s).payoff r x x 0 - (game s).payoff x x x 0 =
      s * ((r - x) * (1 - r + s * x - x)) / ((1 - x + s * x) * (1 - r + s * x)) := by
  rw [payoff_zero, payoff_zero]
  field_simp
  ring

/-- **The only equilibrium.** Suppose that all plants send away the fraction `x`. No plant gains
from another fraction if and only if `x = 1 / (2 - s)`. -/
theorem isEquilibrium_iff (hs₀ : 0 < s) (hs₁ : s < 1) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    (∀ r ∈ Icc (0 : ℝ) 1, (game s).payoff r x x 0 ≤ (game s).payoff x x x 0) ↔
      x = fraction s := by
  have hD : 0 < 1 - x + s * x := by nlinarith [hx.1, hx.2]
  have hgain {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) (h : 0 < (r - x) * (1 - r + s * x - x)) :
      (game s).payoff x x x 0 < (game s).payoff r x x 0 := by
    have hDr : 0 < 1 - r + s * x := by nlinarith [hx.1, hr.2]
    rw [← sub_pos, payoff_sub hDr.ne' hD.ne']
    positivity
  constructor
  · intro h
    rw [fraction, eq_div_iff (by linarith)]
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · -- More seeds should fly away.
      obtain ⟨r, hr₀, hr₁⟩ := exists_between (show x < min 1 (1 + s * x - x) from
        lt_min (by nlinarith) (by linarith))
      refine (h r ⟨hx.1.trans hr₀.le, (hr₁.trans_le (min_le_left _ _)).le⟩).not_gt
        (hgain ⟨hx.1.trans hr₀.le, hr₁.trans_le (min_le_left _ _)⟩ (mul_pos (by linarith) ?_))
      linarith [hr₁.trans_le (min_le_right _ _)]
    · -- Fewer seeds should fly away.
      obtain ⟨r, hr₀, hr₁⟩ := exists_between (show 1 + s * x - x < x by linarith)
      have hr : r ∈ Ico (0 : ℝ) 1 := ⟨by linarith, hr₁.trans_le hx.2⟩
      exact (h r (Ico_subset_Icc_self hr)).not_gt
        (hgain hr (mul_pos_of_neg_of_neg (by linarith) (by linarith)))
  · rintro rfl r hr
    have h₁ := fraction_mul hs₁
    have h₂ := one_half_lt_fraction hs₀ hs₁
    have hDr : 0 < 1 - r + s * fraction s := by nlinarith [hr.2]
    rw [← sub_nonpos, payoff_sub hDr.ne' hD.ne']
    refine div_nonpos_of_nonpos_of_nonneg ?_ (by positivity)
    have h₃ : 1 - r + s * fraction s - fraction s = -(r - fraction s) := by linarith
    rw [h₃]
    nlinarith [mul_nonneg hs₀.le (sq_nonneg (r - fraction s))]

/-- The equilibrium is strict. -/
theorem isStrictEquilibrium (hs₀ : 0 < s) (hs₁ : s < 1) :
    (game s).IsStrictEquilibrium (fraction s) := by
  have h₁ := fraction_mul hs₁
  have h₂ := one_half_lt_fraction hs₀ hs₁
  have h₄ := fraction_lt_one hs₁
  refine ⟨⟨by linarith, h₄.le⟩, fun r (hr : r ∈ Icc (0 : ℝ) 1) hne => ?_⟩
  have hD : 0 < 1 - fraction s + s * fraction s := by nlinarith
  have hDr : 0 < 1 - r + s * fraction s := by nlinarith [hr.2]
  rw [← sub_neg, payoff_sub hDr.ne' hD.ne']
  refine div_neg_of_neg_of_pos ?_ (by positivity)
  have h₃ : 1 - r + s * fraction s - fraction s = -(r - fraction s) := by linarith
  have h₅ := pow_pos (abs_pos.2 (sub_ne_zero.2 hne)) 2
  rw [sq_abs] at h₅
  rw [h₃]
  nlinarith [mul_pos hs₀ h₅]

/-- **Plants with another fraction cannot enter**: they win fewer places than the other plants if
their share is small, and the bound on the share is the same for all fractions. -/
theorem hasUniformInvasionBarrier (hs₀ : 0 < s) (hs₁ : s < 1) :
    (game s).HasUniformInvasionBarrier (fraction s) := by
  have h₁ := fraction_mul hs₁
  have h₂ := one_half_lt_fraction hs₀ hs₁
  have h₄ := fraction_lt_one hs₁
  set p := fraction s
  have hp₀ : 0 < p := by linarith
  have hD {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) : 1 - r + s * p ≠ 0 := by
    nlinarith [hr.2, mul_pos hs₀ hp₀]
  refine (isStrictEquilibrium hs₀ hs₁).hasUniformInvasionBarrier (convex_Icc 0 1)
    (R := {0, 1}) (Set.toFinite _).isCompact ?_ ?_ ?_ (fun r q => ?_) (fun r ε => payoff_same r p ε)
    ?_ ?_
  · rintro r (rfl | rfl)
    · exact left_mem_Icc.2 zero_le_one
    · exact right_mem_Icc.2 zero_le_one
  · rintro (h | h)
    · exact hp₀.ne' h
    · exact h₄.ne h
  · intro q (hq : q ∈ Icc (0 : ℝ) 1)
    rcases le_total q p with hqp | hqp
    · refine ⟨0, by simp, (p - q) / p, ⟨div_nonneg (by linarith) hp₀.le,
        (div_le_one hp₀).2 (by linarith [hq.1])⟩, ?_⟩
      rw [smul_eq_mul]
      field_simp
      ring
    · have : 0 < 1 - p := by linarith
      refine ⟨1, by simp, (q - p) / (1 - p), ⟨div_nonneg (by linarith) this.le,
        (div_le_one this).2 (by linarith [hq.2])⟩, ?_⟩
      rw [smul_eq_mul, div_mul_cancel₀ _ this.ne']
      ring
  · rw [payoff_zero, payoff_zero]
  · intro r hr q hq
    have h₅ := hD hr
    have h₆ := hD hq
    have h₇ := hD (r := p) ⟨hp₀.le, h₄.le⟩
    have hden {g : ℝ × ℝ × ℝ → ℝ} (hg : ContDiff ℝ 2 g) (h : g (r, q, 0) + s * p ≠ 0) :
        ContDiffAt ℝ 2 (fun z => (g z + s * ((1 - z.2.2) * p + z.2.2 * z.2.1))⁻¹) (r, q, 0) := by
      refine ContDiffAt.inv ?_ (by simpa using h)
      exact ContDiff.contDiffAt (by fun_prop)
    simp only [game, div_eq_mul_inv]
    refine ContDiffAt.add (ContDiffAt.mul ?_ (hden (g := fun z => 1 - z.1) (by fun_prop) h₅))
      (ContDiffAt.mul ?_ (ContDiffAt.add
        (ContDiffAt.mul ?_ (hden (g := fun _ => 1 - p) (by fun_prop) h₇))
        (ContDiffAt.mul ?_ (hden (g := fun z => 1 - z.2.1) (by fun_prop) h₆))))
    all_goals exact ContDiff.contDiffAt (by fun_prop)
  · intro r hr
    right
    have hv : r - p ≠ 0 := by
      rcases hr with rfl | rfl
      · linarith
      · linarith
    set v := r - p
    -- The number of seeds at each place is `p`, so the payoff has a simple form.
    have h₅ : 1 - p + s * p = p := by linarith
    have hinner (t : ℝ) : HasDerivAt (fun t : ℝ => p - t * v) (-v) t := by
      simpa using HasDerivAt.const_sub p (HasDerivAt.mul_const (hasDerivAt_id t) v)
    have hne : ∀ᶠ t in 𝓝 (0 : ℝ), p - t * v ≠ 0 :=
      (hinner 0).continuousAt.eventually_ne (by simpa using hp₀.ne')
    have h₆ : (fun t : ℝ => (game s).payoff (p + t • v) p p 0) =ᶠ[𝓝 0]
        fun t => 1 - s * p * (p - t * v)⁻¹ + (s + s / p * (t * v)) := by
      filter_upwards [hne] with t ht
      have h₇ : 1 - (p + t * v) + s * p = p - t * v := by linarith
      rw [payoff_zero, smul_eq_mul, h₇, h₅]
      field_simp
      linear_combination p * h₅
    have h₇ : deriv (fun t : ℝ => (game s).payoff (p + t • v) p p 0) =ᶠ[𝓝 0]
        fun t => -(s * p * (- -v / (p - t * v) ^ 2)) + s / p * v := by
      filter_upwards [h₆.eventuallyEq_nhds, hne] with t ht hne
      rw [ht.deriv_eq]
      have h₈ : HasDerivAt (fun t : ℝ => s + s / p * (t * v)) (s / p * v) t := by
        simpa using HasDerivAt.const_add s
          (HasDerivAt.const_mul (s / p) (HasDerivAt.mul_const (hasDerivAt_id t) v))
      exact HasDerivAt.deriv (HasDerivAt.fun_add (HasDerivAt.const_sub 1
        (HasDerivAt.const_mul (s * p) (HasDerivAt.fun_inv (hinner t) hne))) h₈)
    have h₈ : HasDerivAt (fun t => -(s * p * (- -v / (p - t * v) ^ 2)) + s / p * v)
        (-(2 * s * v ^ 2 / p ^ 2)) 0 := by
      have h := HasDerivAt.add_const (s / p * v) (HasDerivAt.fun_neg (HasDerivAt.const_mul (s * p)
        (HasDerivAt.const_mul (- -v) (HasDerivAt.fun_inv (HasDerivAt.fun_pow (hinner 0) 2)
          (by simpa using hp₀.ne')))))
      simp only [← div_eq_mul_inv] at h
      refine h.congr_deriv ?_
      simp only [zero_mul, sub_zero, Nat.cast_ofNat]
      field_simp
      ring
    rw [h₇.deriv_eq, h₈.deriv, neg_neg_iff_pos]
    have h₉ := pow_pos (abs_pos.2 hv) 2
    rw [sq_abs] at h₉
    positivity

end

end GameTheoryLib.Examples.SeedDispersal
