module

public import GameTheoryLib.Examples.NormalForm.ChannelsWithRelays

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Parallel channels with relays that send estimates

Every user splits a power budget over finitely many channels. The relay on a channel hears all users
and sends a compressed version of its signal to each receiver. The compression adds noise. This
noise gets smaller if the relay has more power, and it gets larger if the users send with more
power. The receiver combines the estimate with the direct signal.

The compression noise is an affine function of the power of the user. So the ratio between the
signal and the noise has the form `x * (a + b * x) / (c + d * x)`, and this is concave for
`b * c ≤ d * a`. The last inequality is a square in disguise. We show:

- the relay never makes the rate of a user smaller for given powers (`interferenceRate_le`);
- the game has an equilibrium, for all gains and any finite number of users
  (`exists_isNashEquilibrium_estimated`).

The source has two users, and its rate has no term for the correlation between the disturbances of
the direct signal and of the estimate. Then the rate can be larger than with exact knowledge of the
signal at the relay (compare `estimateRatio_le`), so a term is missing. The number `κ` covers both
versions, see `estimateRatio`.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), §8.4.2,
Theorem 190. The source refers to Belmega et al. (2011) for the proof. The proof here is our own.
-/

namespace GameTheoryLib.Examples.ParallelChannels

@[expose] public section

open ComplexConjugate Function

/-! ### One user and one channel -/

/-- The correlation between the disturbances of the direct signal and of the relay, seen from the
own signal. The gains `g` and `a` lead from the user to the receiver and to the relay. -/
def correlation (g a m : ℂ) : ℝ := (g * conj a * conj m).re

/-- The own power, up to a factor, that the receiver sees in both signals together. -/
def jointGain (κ : ℝ) (g a m : ℂ) (I B : ℝ) : ℝ :=
  Complex.normSq g * B + Complex.normSq a * I - 2 * κ * correlation g a m

/-- The noise from the compression, multiplied by the power `W` that the receiver gets from the
relay. It is affine in the own power `x`.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), equation
(8.38), see `compressionNoise_eq`. -/
def compressionNoise (g a m : ℂ) (I B x : ℝ) : ℝ :=
  x * jointGain 1 g a m I B + (I * B - Complex.normSq m)

/-- The signal divided by the noise for a user with the power `x`. The direct signal has the
disturbance `I`, the relay has the disturbance `B`, and `m` is their correlation. The receiver gets
the power `W` from the relay. For `W = 0`, only the direct signal remains.

For `κ = 1`, this is the best combination of the two signals (`one_add_estimateRatio`). For `κ = 0`,
it is the formula of the source (`estimateRatio_eq`). -/
noncomputable def estimateRatio (κ : ℝ) (g a m : ℂ) (I B W x : ℝ) : ℝ :=
  x * (W * jointGain κ g a m I B + Complex.normSq g * compressionNoise g a m I B x) /
    (W * (I * B - Complex.normSq m) + I * compressionNoise g a m I B x)

variable {κ : ℝ} {g a m : ℂ} {I B W x : ℝ}

/-- The compression noise has the form of the source: the product of the two received powers minus
the squared correlation.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), equation
(8.38). -/
theorem compressionNoise_eq : compressionNoise g a m I B x =
    (Complex.normSq g * x + I) * (Complex.normSq a * x + B) -
      Complex.normSq (g * conj a * x + m) := by
  simp only [compressionNoise, jointGain, correlation, Complex.normSq_apply, Complex.add_re,
    Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- The square that makes the rate concave. -/
private theorem mul_correlation_le (hκ : κ ∈ Set.Icc (0 : ℝ) 1) :
    2 * κ * I * correlation g a m ≤
      Complex.normSq a * I ^ 2 + Complex.normSq g * Complex.normSq m := by
  have h₁ : 0 ≤ Complex.normSq (a * I - g * conj m) := Complex.normSq_nonneg _
  have h₂ : Complex.normSq (a * I - g * conj m) =
      Complex.normSq a * I ^ 2 + Complex.normSq g * Complex.normSq m -
        2 * (I * correlation g a m) := by
    simp only [correlation, Complex.normSq_apply, Complex.sub_re,
      Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  have h₃ : 0 ≤ Complex.normSq a * I ^ 2 + Complex.normSq g * Complex.normSq m :=
    add_nonneg (mul_nonneg (Complex.normSq_nonneg _) (sq_nonneg _))
      (mul_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))
  rcases le_total 0 (I * correlation g a m) with h | h
  · nlinarith [mul_le_mul_of_nonneg_right hκ.2 h]
  · nlinarith [mul_nonneg hκ.1 (neg_nonneg.2 h)]

/-- The joint gain is at least the direct gain divided by the direct disturbance. -/
private theorem mul_le_mul_jointGain (hκ : κ ∈ Set.Icc (0 : ℝ) 1) :
    Complex.normSq g * (I * B - Complex.normSq m) ≤ I * jointGain κ g a m I B := by
  have h := mul_correlation_le (g := g) (a := a) (m := m) (I := I) hκ
  rw [jointGain]
  linarith

private theorem jointGain_nonneg (hκ : κ ∈ Set.Icc (0 : ℝ) 1) (hI : 0 < I)
    (hm : Complex.normSq m ≤ I * B) : 0 ≤ jointGain κ g a m I B :=
  nonneg_of_mul_nonneg_right ((mul_nonneg (Complex.normSq_nonneg g)
    (sub_nonneg.2 hm)).trans (mul_le_mul_jointGain hκ)) hI

private theorem compressionNoise_pos (hI : 0 < I) (hm : Complex.normSq m < I * B) (hx : 0 ≤ x) :
    0 < compressionNoise g a m I B x :=
  add_pos_of_nonneg_of_pos
    (mul_nonneg hx (jointGain_nonneg ⟨zero_le_one, le_rfl⟩ hI hm.le)) (sub_pos.2 hm)

private theorem denominator_pos (hI : 0 < I) (hm : Complex.normSq m < I * B) (hW : 0 ≤ W)
    (hx : 0 ≤ x) :
    0 < W * (I * B - Complex.normSq m) + I * compressionNoise g a m I B x :=
  add_pos_of_nonneg_of_pos (mul_nonneg hW (sub_nonneg.2 hm.le))
    (mul_pos hI (compressionNoise_pos hI hm hx))

/-- The ratio is never negative. -/
theorem estimateRatio_nonneg (hκ : κ ∈ Set.Icc (0 : ℝ) 1) (hI : 0 < I)
    (hm : Complex.normSq m < I * B) (hW : 0 ≤ W) (hx : 0 ≤ x) :
    0 ≤ estimateRatio κ g a m I B W x :=
  div_nonneg (mul_nonneg hx (add_nonneg (mul_nonneg hW (jointGain_nonneg hκ hI hm.le))
    (mul_nonneg (Complex.normSq_nonneg _) (compressionNoise_pos hI hm hx).le)))
    (denominator_pos hI hm hW hx).le

/-- **The estimate of the relay helps.** For given powers, the ratio between signal and noise is at
least the one of the direct signal. -/
theorem div_le_estimateRatio (hκ : κ ∈ Set.Icc (0 : ℝ) 1) (hI : 0 < I)
    (hm : Complex.normSq m < I * B) (hW : 0 ≤ W) (hx : 0 ≤ x) :
    Complex.normSq g * x / I ≤ estimateRatio κ g a m I B W x := by
  rw [estimateRatio, div_le_div_iff₀ hI (denominator_pos hI hm hW hx)]
  have h := mul_le_mul_of_nonneg_left (mul_le_mul_jointGain (g := g) (a := a) (m := m) (I := I)
    (B := B) hκ) (mul_nonneg hx hW)
  linarith

/-- **An estimate is not better than the signal itself.** For `κ = 1`, the ratio is at most the one
without compression noise. For `κ = 0`, this is false. -/
theorem estimateRatio_le (hI : 0 < I) (hm : Complex.normSq m < I * B) (hW : 0 ≤ W) (hx : 0 ≤ x) :
    estimateRatio 1 g a m I B W x ≤ x * jointGain 1 g a m I B / (I * B - Complex.normSq m) := by
  rw [estimateRatio, div_le_div_iff₀ (denominator_pos hI hm hW hx) (sub_pos.2 hm)]
  have h := mul_le_mul_of_nonneg_left (mul_le_mul_jointGain (κ := 1) (g := g) (a := a) (m := m)
    (I := I) (B := B) ⟨zero_le_one, le_rfl⟩) (mul_nonneg hx (compressionNoise_pos (g := g) (a := a)
      hI hm hx).le)
  linarith

/-- A fraction of a quadratic and an affine function can be concave. -/
private theorem concaveOn_quadratic_div {u v w z : ℝ} (hw : 0 < w) (hv : 0 ≤ v) (hz : 0 ≤ z)
    (h : v * w ≤ z * u) :
    ConcaveOn ℝ (Set.Ici 0) fun x => x * (u + v * x) / (w + z * x) := by
  rcases hz.eq_or_lt with rfl | hz
  · have hv₀ : v = 0 := le_antisymm (nonpos_of_mul_nonpos_left (by linarith) hw) hv
    subst hv₀
    refine ⟨convex_Ici 0, fun x _ y _ p q _ _ _ => le_of_eq ?_⟩
    simp only [smul_eq_mul, zero_mul, add_zero]
    ring
  · have hc : 0 ≤ u - v * w / z := by
      rw [sub_nonneg, div_le_iff₀ hz]
      linarith
    refine (((concaveOn_id (convex_Ici (0 : ℝ))).smul (div_nonneg hv hz.le)).add
      (concaveOn_mul_div hc hw hz.le)).congr fun x hx => ?_
    have hx' : (0 : ℝ) ≤ x := hx
    have : 0 < w + z * x := by positivity
    simp only [Pi.add_apply, id, smul_eq_mul]
    field_simp
    ring

/-- **The ratio is concave in the own power.** -/
theorem concaveOn_estimateRatio (hκ : κ ∈ Set.Icc (0 : ℝ) 1) (hI : 0 < I)
    (hm : Complex.normSq m < I * B) (hW : 0 ≤ W) :
    ConcaveOn ℝ (Set.Ici 0) (estimateRatio κ g a m I B W) := by
  have hg := Complex.normSq_nonneg g
  have hD : 0 < I * B - Complex.normSq m := sub_pos.2 hm
  have hU := jointGain_nonneg (g := g) (a := a) ⟨zero_le_one, le_rfl⟩ hI hm.le
  have h := mul_le_mul_jointGain (g := g) (a := a) (m := m) (I := I) (B := B) hκ
  refine (concaveOn_quadratic_div
    (u := W * jointGain κ g a m I B + Complex.normSq g * (I * B - Complex.normSq m))
    (v := Complex.normSq g * jointGain 1 g a m I B)
    (w := W * (I * B - Complex.normSq m) + I * (I * B - Complex.normSq m))
    (z := I * jointGain 1 g a m I B) (by positivity) (by positivity) (by positivity) ?_).congr
    fun x _ => ?_
  · have h₁ := mul_le_mul_of_nonneg_left h (mul_nonneg hW hU)
    linarith
  · simp only [estimateRatio, compressionNoise]
    congr 1 <;> ring

/-- For `κ = 1`, the ratio comes from the two signals together. The number `n` is the compression
noise. Then one plus the ratio is the determinant of the powers with the own signal, divided by the
determinant without it. -/
theorem one_add_estimateRatio (hI : 0 < I) (hm : Complex.normSq m < I * B) (hW : 0 < W)
    (hx : 0 ≤ x) {n : ℝ} (hn : n = compressionNoise g a m I B x / W) :
    1 + estimateRatio 1 g a m I B W x =
      ((Complex.normSq g * x + I) * (Complex.normSq a * x + B + n) -
        Complex.normSq (g * conj a * x + m)) / (I * (B + n) - Complex.normSq m) := by
  have h₁ := compressionNoise_pos (g := g) (a := a) hI hm hx
  have h₂ := denominator_pos (g := g) (a := a) hI hm hW.le hx
  have hc : compressionNoise g a m I B x = W * n := by
    rw [hn]
    field_simp
  have hn₀ : 0 < n := hn ▸ div_pos h₁ hW
  have h₃ : 0 < I * (B + n) - Complex.normSq m := by nlinarith [mul_pos hI hn₀]
  have h₄ : (Complex.normSq g * x + I) * (Complex.normSq a * x + B + n) -
      Complex.normSq (g * conj a * x + m) =
        compressionNoise g a m I B x + (Complex.normSq g * x + I) * n := by
    rw [compressionNoise_eq]
    ring
  rw [h₄, estimateRatio, one_add_div h₂.ne', div_eq_div_iff h₂.ne' h₃.ne', hc]
  have h₅ : W * n = x * jointGain 1 g a m I B + (I * B - Complex.normSq m) := by
    rw [← hc, compressionNoise]
  linear_combination -((I * (B + n) - Complex.normSq m) * W) * h₅

/-- For `κ = 0` and one other user, the ratio is the formula of the source. The other user has the
power `y` and the gains `c` and `b` to the receiver and to the relay. The noise is `s` at the
receiver and `r` at the relay, and `n` is the compression noise.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), equations
(8.37) and (8.38). -/
theorem estimateRatio_eq {c b : ℂ} {y s r n : ℝ} (hW : 0 < W)
    (hn : n = ((Complex.normSq g * x + Complex.normSq c * y + s) *
      (Complex.normSq a * x + Complex.normSq b * y + r) -
        Complex.normSq (g * conj a * x + c * conj b * y)) / W) :
    estimateRatio 0 g a (c * conj b * y) (Complex.normSq c * y + s) (Complex.normSq b * y + r) W x =
      ((Complex.normSq b * y + r + n) * (Complex.normSq g * x) +
        (Complex.normSq c * y + s) * (Complex.normSq a * x)) /
          ((r + n) * (Complex.normSq c * y + s) + Complex.normSq b * y * s) := by
  have hc : compressionNoise g a (c * conj b * y) (Complex.normSq c * y + s)
      (Complex.normSq b * y + r) x = W * n := by
    rw [compressionNoise_eq, hn, mul_div_cancel₀ _ hW.ne']
    ring
  have hm : Complex.normSq (c * conj b * y) = Complex.normSq c * Complex.normSq b * y ^ 2 := by
    rw [Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_conj, Complex.normSq_ofReal]
    ring
  rw [estimateRatio, hc, hm, jointGain]
  refine Eq.trans ?_ (mul_div_mul_left _ _ hW.ne')
  congr 1 <;> ring

/-! ### The game -/

variable {N Q : Type*} [Fintype N] [DecidableEq N]
  (h : N → N → Q → ℂ) (u : N → Q → ℂ)

/-- The correlation between the disturbances at the receiver of user `i` and at the relay. Both hear
the other users. -/
noncomputable def crossPower (i : N) (q : Q) (x : N → ℝ) : ℂ :=
  ∑ j ∈ Finset.univ.erase i, h j i q * conj (u j q) * x j

/-- The rate of user `i` on channel `q` with a relay that sends an estimate. The receiver gets the
power `W i q` from the relay. The number `s i q` is the noise at the receiver, together with the
power that the relay uses for the other users, and `r q` is the noise at the relay.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), equation
(8.37), for two users and `κ = 0`. -/
noncomputable def estimatedRate (κ : ℝ) (W : N → Q → ℝ) (r : Q → ℝ) (s : N → Q → ℝ) (i : N) (q : Q)
    (x : N → ℝ) : ℝ :=
  Real.log (1 + estimateRatio κ (h i i q) (u i q) (crossPower h u i q x)
    (interference (fun j i q => Complex.normSq (h j i q)) s i q x)
    (interference (fun j _ q => Complex.normSq (u j q)) (fun _ => r) i q x) (W i q) (x i))

variable {h u} {W : N → Q → ℝ} {r : Q → ℝ} {s : N → Q → ℝ} {P : N → ℝ}

/-- The correlation is small, by the inequality of Cauchy and Schwarz. -/
private theorem normSq_crossPower_lt (hr : ∀ q, 0 < r q) (hs : ∀ i q, 0 < s i q) (i : N) (q : Q)
    {x : N → ℝ} (hx : 0 ≤ x) : Complex.normSq (crossPower h u i q x) <
      interference (fun j i q => Complex.normSq (h j i q)) s i q x *
        interference (fun j _ q => Complex.normSq (u j q)) (fun _ => r) i q x := by
  have h₁ : ‖crossPower h u i q x‖ ≤
      ∑ j ∈ Finset.univ.erase i, (‖h j i q‖ * √(x j)) * (‖u j q‖ * √(x j)) := by
    refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun j _ => ?_)
    rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg (hx j)]
    linear_combination -(‖h j i q‖ * ‖u j q‖) * Real.mul_self_sqrt (hx j)
  have h₂ : Complex.normSq (crossPower h u i q x) ≤
      (∑ j ∈ Finset.univ.erase i, Complex.normSq (h j i q) * x j) *
        ∑ j ∈ Finset.univ.erase i, Complex.normSq (u j q) * x j := by
    rw [Complex.normSq_eq_norm_sq]
    refine (pow_le_pow_left₀ (norm_nonneg _) h₁ 2).trans
      ((Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans_eq ?_)
    congr 1 <;> refine Finset.sum_congr rfl fun j _ => ?_ <;>
      rw [mul_pow, Real.sq_sqrt (hx j), Complex.normSq_eq_norm_sq]
  have h₃ : 0 ≤ ∑ j ∈ Finset.univ.erase i, Complex.normSq (h j i q) * x j :=
    Finset.sum_nonneg fun j _ => mul_nonneg (Complex.normSq_nonneg _) (hx j)
  have h₄ : 0 ≤ ∑ j ∈ Finset.univ.erase i, Complex.normSq (u j q) * x j :=
    Finset.sum_nonneg fun j _ => mul_nonneg (Complex.normSq_nonneg _) (hx j)
  rw [interference, interference]
  nlinarith [mul_pos (hs i q) (hr q), mul_nonneg h₃ (hr q).le, mul_nonneg h₄ (hs i q).le]

/-- **The relay never makes a rate smaller.** For given powers of all users, the rate with the
estimate is at least the rate without the relay.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), §8.4.2,
says this without a proof. -/
theorem interferenceRate_le (hκ : κ ∈ Set.Icc (0 : ℝ) 1) (hW : ∀ i q, 0 ≤ W i q)
    (hr : ∀ q, 0 < r q) (hs : ∀ i q, 0 < s i q) (i : N) (q : Q) {x : N → ℝ} (hx : 0 ≤ x) :
    interferenceRate (fun j i q => Complex.normSq (h j i q)) s i q x ≤
      estimatedRate h u κ W r s i q x := by
  have hI := interference_pos (h := fun j i q => Complex.normSq (h j i q))
    (fun _ _ _ => Complex.normSq_nonneg _) hs hx i q
  refine Real.log_le_log (add_pos_of_pos_of_nonneg one_pos (div_nonneg
    (mul_nonneg (Complex.normSq_nonneg _) (hx i)) hI.le)) (add_le_add_right ?_ _)
  exact div_le_estimateRatio hκ hI (normSq_crossPower_lt (u := u) hr hs i q hx) (hW i q) (hx i)

/-- **With relays that send estimates, an equilibrium exists**, for all gains and any finite number
of users.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), Theorem
190, for two users and `κ = 0`. -/
theorem exists_isNashEquilibrium_estimated [Fintype Q] (hκ : κ ∈ Set.Icc (0 : ℝ) 1)
    (hW : ∀ i q, 0 ≤ W i q) (hr : ∀ q, 0 < r q) (hs : ∀ i q, 0 < s i q) (hP : ∀ i, 0 ≤ P i) :
    ∃ σ, (game P (estimatedRate h u κ W r s)).toStrategicGame.IsNashEquilibrium σ := by
  have hI (i : N) (q : Q) {x : N → ℝ} (hx : 0 ≤ x) :=
    interference_pos (h := fun j i q => Complex.normSq (h j i q))
      (fun _ _ _ => Complex.normSq_nonneg _) hs hx i q
  refine exists_isNashEquilibrium hP (fun i q => ?_) fun i q x hx => ?_
  · refine ContinuousOn.log (continuousOn_const.add (ContinuousOn.div
      (Continuous.continuousOn ?_) (Continuous.continuousOn ?_) fun x hx =>
        (denominator_pos (hI i q hx) (normSq_crossPower_lt (u := u) hr hs i q hx) (hW i q)
          (hx i)).ne'))
      fun x hx => (add_pos_of_pos_of_nonneg one_pos (estimateRatio_nonneg hκ (hI i q hx)
        (normSq_crossPower_lt (u := u) hr hs i q hx) (hW i q) (hx i))).ne'
    all_goals
      unfold compressionNoise jointGain correlation crossPower interference
      fun_prop
  · have hsum {f : N → ℝ} (t : ℝ) : ∑ j ∈ Finset.univ.erase i, f j * update x i t j =
        ∑ j ∈ Finset.univ.erase i, f j * x j :=
      Finset.sum_congr rfl fun j hj => by rw [update_of_ne (Finset.ne_of_mem_erase hj)]
    have hm (t : ℝ) : crossPower h u i q (update x i t) = crossPower h u i q x :=
      Finset.sum_congr rfl fun j hj => by rw [update_of_ne (Finset.ne_of_mem_erase hj)]
    have hc := concaveOn_log_one_add_div (I := 1)
      (concaveOn_estimateRatio (g := h i i q) (a := u i q) hκ (hI i q hx)
        (normSq_crossPower_lt (u := u) hr hs i q hx) (hW i q))
      (fun t ht => estimateRatio_nonneg hκ (hI i q hx) (normSq_crossPower_lt (u := u) hr hs i q hx)
        (hW i q) ht) one_pos
    refine hc.congr fun t _ => ?_
    simp only [estimatedRate, hm, interference, hsum, update_self, div_one]

end

end GameTheoryLib.Examples.ParallelChannels
