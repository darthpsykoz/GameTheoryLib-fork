module

public import GameTheoryLib.Examples.NormalForm.ParallelChannels
public import Mathlib.Basic.Complex.Basic

import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Order.Lattice

/-!
# Parallel channels with relays

Every user splits a power budget over finitely many channels, and each channel has a relay that
helps. The gains are complex numbers: `h j i q` is the gain from user `j` to the receiver of user
`i`, `u j q` is the gain from user `j` to the relay, and `v i q` is the gain from the relay to the
receiver of user `i`. We show that an equilibrium exists for three kinds of relays.

- A relay that amplifies its input by a constant factor only changes the gains and the noise. So
  this is a game with interference.
- A relay that amplifies and always uses its whole power has a factor that depends on the powers of
  the users. If there are no direct links from the users to the receivers, then the rate is concave.
- A relay that decodes the messages limits the rate in two ways: the relay has to decode the
  message, and so does the receiver. The relay and the user send signals that add up at the
  receiver. If the two gains do not work against each other, then the rate is concave.
-/

namespace GameTheoryLib.Examples.ParallelChannels

@[expose] public section

open ComplexConjugate Function

variable {N Q : Type*} [Fintype N] [DecidableEq N]
  (h : N → N → Q → ℂ) (u v : N → Q → ℂ)

/-- The gain from user `j` to the receiver of user `i`, if the relay on channel `q` amplifies its
input by the factor `A q`. The direct signal and the amplified signal add up.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011),
equation (8.40). -/
def amplifiedGain (A : Q → ℝ) (j i : N) (q : Q) : ℝ :=
  Complex.normSq (A q * u j q * v i q + h j i q)

/-- The noise at the receiver of user `i`. The relay also amplifies its own noise `r q`. -/
def amplifiedNoise (A r : Q → ℝ) (s : N → Q → ℝ) (i : N) (q : Q) : ℝ :=
  A q ^ 2 * Complex.normSq (v i q) * r q + s i q

variable {h u v} {A r : Q → ℝ} {s : N → Q → ℝ} {P : N → ℝ}

/-- **With relays that amplify by constant factors, an equilibrium exists.**

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011),
Theorem 191 (iii), for two users. -/
theorem exists_isNashEquilibrium_amplified [Fintype Q] (hr : ∀ q, 0 ≤ r q)
    (hs : ∀ i q, 0 < s i q) (hP : ∀ i, 0 ≤ P i) :
    ∃ σ, (game P (interferenceRate (amplifiedGain h u v A)
      (amplifiedNoise v A r s))).toStrategicGame.IsNashEquilibrium σ :=
  exists_isNashEquilibrium_interferenceRate (fun _ _ _ => Complex.normSq_nonneg _)
    (fun i q => add_pos_of_nonneg_of_pos
      (mul_nonneg (mul_nonneg (sq_nonneg _) (Complex.normSq_nonneg _)) (hr q)) (hs i q)) hP

/-- The power of two signals that add up at a receiver. A user sends with the power `x`, and the
relay helps with the power `w`. The user spends the part `τ` of the power on the signal that the
relay also sends. The last term is positive if these two signals support each other.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011),
equation (8.34). -/
noncomputable def jointPower (g k : ℂ) (τ w x : ℝ) : ℝ :=
  Complex.normSq g * x + Complex.normSq k * w + 2 * (g * conj k).re * √(τ * x * w)

/-- The power of two signals is never negative. -/
theorem jointPower_nonneg (g k : ℂ) {τ w x : ℝ} (hτ : τ ∈ Set.Icc 0 1) (hw : 0 ≤ w)
    (hx : 0 ≤ x) : 0 ≤ jointPower g k τ w x := by
  have h₁ : |(g * conj k).re| ≤ ‖g‖ * ‖k‖ :=
    (Complex.abs_re_le_norm _).trans_eq (by rw [norm_mul, Complex.norm_conj])
  have h₂ : √(τ * x * w) ≤ √x * √w := by
    rw [← Real.sqrt_mul hx]
    exact Real.sqrt_le_sqrt (by
      rw [mul_assoc]
      exact mul_le_of_le_one_left (mul_nonneg hx hw) hτ.2)
  have h₃ : -(‖g‖ * ‖k‖ * (√x * √w)) ≤ (g * conj k).re * √(τ * x * w) := by
    refine neg_le_of_abs_le ?_
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul h₁ h₂ (Real.sqrt_nonneg _) (by positivity)
  rw [jointPower, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
  nlinarith [sq_nonneg (‖g‖ * √x - ‖k‖ * √w), Real.sq_sqrt hx, Real.sq_sqrt hw]

/-- If the two gains do not work against each other, then the power is concave in the power of the
user. -/
theorem concaveOn_jointPower {g k : ℂ} {τ w : ℝ} (hgk : 0 ≤ (g * conj k).re) (hτ : 0 ≤ τ)
    (hw : 0 ≤ w) : ConcaveOn ℝ (Set.Ici 0) (jointPower g k τ w) := by
  have h₁ (x : ℝ) : √(τ * x * w) = √(τ * w) * √x := by
    rw [← Real.sqrt_mul (mul_nonneg hτ hw)]
    ring_nf
  refine ((((concaveOn_id (convex_Ici (0 : ℝ))).smul (Complex.normSq_nonneg g)).add_const
    (Complex.normSq k * w)).add (Real.strictConcaveOn_sqrt.concaveOn.smul
      (mul_nonneg (mul_nonneg zero_le_two hgk) (Real.sqrt_nonneg (τ * w))))).congr fun x _ => ?_
  simp only [jointPower, h₁, Pi.add_apply, id, smul_eq_mul]
  ring

variable (h u v) in
/-- The rate of user `i` on channel `q` with a relay that decodes the messages. User `j` spends the
part `τ j q` of the power on the signal that the relay also sends, and the relay helps user `j` with
the power `w j q`. The first number is the rate that the relay can decode, and the second number is
the rate that the receiver can decode.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011),
equations (8.33) and (8.34), for two users. -/
noncomputable def decodedRate (r : Q → ℝ) (s τ w : N → Q → ℝ) (i : N) (q : Q) (x : N → ℝ) : ℝ :=
  min
    (interferenceRate (fun j _ q => Complex.normSq (u j q) * (1 - τ j q)) (fun _ => r) i q x)
    (Real.log (1 + jointPower (h i i q) (v i q) (τ i q) (w i q) (x i) /
      (s i q + ∑ j ∈ Finset.univ.erase i, jointPower (h j i q) (v i q) (τ j q) (w j q) (x j))))

/-- **With relays that decode the messages, an equilibrium exists** if the direct signal and the
relayed signal of each user do not work against each other.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011),
Theorem 189, for two users. -/
theorem exists_isNashEquilibrium_decoded [Fintype Q] {τ w : N → Q → ℝ} (hr : ∀ q, 0 < r q)
    (hs : ∀ i q, 0 < s i q) (hP : ∀ i, 0 ≤ P i) (hτ : ∀ i q, τ i q ∈ Set.Icc 0 1)
    (hw : ∀ i q, 0 ≤ w i q) (hhv : ∀ i q, 0 ≤ (h i i q * conj (v i q)).re) :
    ∃ σ, (game P (decodedRate h u v r s τ w)).toStrategicGame.IsNashEquilibrium σ := by
  have hJ (j i : N) (q : Q) {t : ℝ} (ht : 0 ≤ t) :
      0 ≤ jointPower (h j i q) (v i q) (τ j q) (w j q) t :=
    jointPower_nonneg _ _ (hτ j q) (hw j q) ht
  have hI (i : N) (q : Q) {x : N → ℝ} (hx : 0 ≤ x) : 0 < s i q +
      ∑ j ∈ Finset.univ.erase i, jointPower (h j i q) (v i q) (τ j q) (w j q) (x j) :=
    add_pos_of_pos_of_nonneg (hs i q) (Finset.sum_nonneg fun j _ => hJ j i q (hx j))
  have hu (j _i : N) (q : Q) : 0 ≤ Complex.normSq (u j q) * (1 - τ j q) :=
    mul_nonneg (Complex.normSq_nonneg _) (sub_nonneg.2 (hτ j q).2)
  refine exists_isNashEquilibrium hP (fun i q => ?_) fun i q x hx => ?_
  · refine ContinuousOn.inf (continuousOn_interferenceRate hu (fun _ => hr) i q) ?_
    refine ContinuousOn.log (continuousOn_const.add
      (ContinuousOn.div (Continuous.continuousOn (by unfold jointPower; fun_prop))
        (Continuous.continuousOn (by unfold jointPower; fun_prop)) fun x hx => (hI i q hx).ne'))
      fun x hx => ?_
    exact (add_pos_of_pos_of_nonneg one_pos (div_nonneg (hJ i i q (hx i)) (hI i q hx).le)).ne'
  · refine (concaveOn_interferenceRate hu (fun _ => hr) i q hx).inf ?_
    refine (concaveOn_log_one_add_div (concaveOn_jointPower (hhv i q) (hτ i q).1 (hw i q))
      (fun t ht => hJ i i q ht) (hI i q hx)).congr fun t _ => ?_
    have hsum : ∑ j ∈ Finset.univ.erase i,
        jointPower (h j i q) (v i q) (τ j q) (w j q) (update x i t j) =
          ∑ j ∈ Finset.univ.erase i, jointPower (h j i q) (v i q) (τ j q) (w j q) (x j) :=
      Finset.sum_congr rfl fun j hj => by rw [update_of_ne (Finset.ne_of_mem_erase hj)]
    simp only [update_self, hsum]

variable (u) in
/-- The factor of a relay that always uses its whole power `W q`. The relay receives the signals of
all users and its own noise `r q`.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), §8.4.3,
after equation (8.40), for two users. -/
noncomputable def fullPowerFactor (W r : Q → ℝ) (x : N → ℝ) (q : Q) : ℝ :=
  √(W q / (∑ j, Complex.normSq (u j q) * x j + r q))

variable (h u v) in
/-- The rate of user `i` if the relays amplify and always use their whole power. Now the factor
depends on the powers of the users. -/
noncomputable def fullPowerRate (W r : Q → ℝ) (s : N → Q → ℝ) (i : N) (q : Q) (x : N → ℝ) : ℝ :=
  interferenceRate (amplifiedGain h u v (fullPowerFactor u W r x))
    (amplifiedNoise v (fullPowerFactor u W r x) r s) i q x

/-- The function `a * t / (b + c * t)` is concave for `0 ≤ t`. -/
private theorem concaveOn_mul_div {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hc : 0 ≤ c) :
    ConcaveOn ℝ (Set.Ici 0) fun t => a * t / (b + c * t) := by
  -- Every tangent is above the function.
  have key {t z : ℝ} (ht : 0 ≤ t) (hz : 0 ≤ z) :
      a * t / (b + c * t) ≤ a * z / (b + c * z) + a * b / (b + c * z) ^ 2 * (t - z) := by
    have h₁ : 0 < b + c * t := by positivity
    have h₂ : 0 < b + c * z := by positivity
    have : a * z / (b + c * z) + a * b / (b + c * z) ^ 2 * (t - z) - a * t / (b + c * t) =
        a * b * c * (t - z) ^ 2 / ((b + c * z) ^ 2 * (b + c * t)) := by
      field_simp
      ring
    have h₃ : 0 ≤ a * b * c * (t - z) ^ 2 / ((b + c * z) ^ 2 * (b + c * t)) := by positivity
    linarith
  refine ⟨convex_Ici 0, fun y hy z hz p q hp hq hpq => ?_⟩
  have hm : 0 ≤ p * y + q * z := add_nonneg (mul_nonneg hp hy) (mul_nonneg hq hz)
  have h₁ := mul_le_mul_of_nonneg_left (key hy hm) hp
  have h₂ := mul_le_mul_of_nonneg_left (key hz hm) hq
  simp only [smul_eq_mul]
  refine (add_le_add h₁ h₂).trans_eq ?_
  generalize a * (p * y + q * z) / (b + c * (p * y + q * z)) = A
  generalize a * b / (b + c * (p * y + q * z)) ^ 2 = B
  linear_combination (A - B * (p * y + q * z)) * hpq

/-- Without direct links, the rate has a simple form. Here `w` is the power that the relay hears
from the other users, together with its noise. -/
private theorem fullPowerRate_eq {W : Q → ℝ} (hW : ∀ q, 0 ≤ W q) (hr : ∀ q, 0 < r q)
    (hs : ∀ i q, 0 < s i q) (i : N) (q : Q) {x : N → ℝ} (hx : 0 ≤ x) :
    let w := r q + ∑ j ∈ Finset.univ.erase i, Complex.normSq (u j q) * x j
    fullPowerRate 0 u v W r s i q x = Real.log (1 +
      W q * Complex.normSq (v i q) * Complex.normSq (u i q) * x i /
        ((W q * Complex.normSq (v i q) + s i q) * w + s i q * Complex.normSq (u i q) * x i)) := by
  intro w
  have hw : 0 < w := add_pos_of_pos_of_nonneg (hr q)
    (Finset.sum_nonneg fun j _ => mul_nonneg (Complex.normSq_nonneg _) (hx j))
  have hu := mul_nonneg (Complex.normSq_nonneg (u i q)) (hx i)
  have hv := Complex.normSq_nonneg (v i q)
  have hD : ∑ j, Complex.normSq (u j q) * x j + r q = w + Complex.normSq (u i q) * x i := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    ring
  have hA : fullPowerFactor u W r x q ^ 2 = W q / (w + Complex.normSq (u i q) * x i) := by
    rw [fullPowerFactor, hD, Real.sq_sqrt (div_nonneg (hW q) (by positivity))]
  have hg (j : N) : amplifiedGain 0 u v (fullPowerFactor u W r x) j i q =
      W q / (w + Complex.normSq (u i q) * x i) * Complex.normSq (v i q) *
        Complex.normSq (u j q) := by
    simp only [amplifiedGain, Pi.zero_apply, add_zero, map_mul, Complex.normSq_ofReal, ← hA]
    ring
  have hI : interference (amplifiedGain 0 u v (fullPowerFactor u W r x))
      (amplifiedNoise v (fullPowerFactor u W r x) r s) i q x =
        W q / (w + Complex.normSq (u i q) * x i) * Complex.normSq (v i q) * w + s i q := by
    simp only [interference, amplifiedNoise, hg, hA, w]
    rw [mul_add, Finset.mul_sum, Finset.sum_congr rfl fun j _ => mul_assoc _ _ _]
    ring
  rw [fullPowerRate, interferenceRate, hg, hI]
  have h₁ := hs i q
  have h₂ := hW q
  have h₃ : 0 < W q * Complex.normSq (v i q) * w +
      s i q * (w + Complex.normSq (u i q) * x i) := by positivity
  have h₄ : 0 < (W q * Complex.normSq (v i q) + s i q) * w +
      s i q * Complex.normSq (u i q) * x i := by linarith
  have h₅ : 0 < w + Complex.normSq (u i q) * x i := by positivity
  congr 2
  have h₆ : 0 < W q / (w + Complex.normSq (u i q) * x i) * Complex.normSq (v i q) * w + s i q := by
    positivity
  rw [div_eq_div_iff h₆.ne' h₄.ne']
  field_simp
  ring

/-- **With relays that amplify with their whole power, an equilibrium exists** if there are no
direct links between the users and the receivers.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011),
Theorem 191 (i), for two users. The source says that the direct links are negligible. -/
theorem exists_isNashEquilibrium_fullPower [Fintype Q] {W : Q → ℝ} (hW : ∀ q, 0 ≤ W q)
    (hr : ∀ q, 0 < r q) (hs : ∀ i q, 0 < s i q) (hP : ∀ i, 0 ≤ P i) :
    ∃ σ, (game P (fullPowerRate 0 u v W r s)).toStrategicGame.IsNashEquilibrium σ := by
  have hw (i : N) (q : Q) {x : N → ℝ} (hx : 0 ≤ x) :
      0 < r q + ∑ j ∈ Finset.univ.erase i, Complex.normSq (u j q) * x j :=
    add_pos_of_pos_of_nonneg (hr q)
      (Finset.sum_nonneg fun j _ => mul_nonneg (Complex.normSq_nonneg _) (hx j))
  have hv (i : N) (q : Q) := Complex.normSq_nonneg (v i q)
  have hu (i : N) (q : Q) := Complex.normSq_nonneg (u i q)
  refine exists_isNashEquilibrium hP (fun i q => ?_) fun i q x hx => ?_
  · refine ContinuousOn.congr ?_ fun x hx => fullPowerRate_eq hW hr hs i q hx
    have hden {x : N → ℝ} (hx : x ∈ Set.Ici 0) : 0 < (W q * Complex.normSq (v i q) + s i q) *
        (r q + ∑ j ∈ Finset.univ.erase i, Complex.normSq (u j q) * x j) +
          s i q * Complex.normSq (u i q) * x i :=
      add_pos_of_pos_of_nonneg
        (mul_pos (add_pos_of_nonneg_of_pos (mul_nonneg (hW q) (hv i q)) (hs i q)) (hw i q hx))
        (mul_nonneg (mul_nonneg (hs i q).le (hu i q)) (hx i))
    refine ContinuousOn.log (continuousOn_const.add
      (ContinuousOn.div (by fun_prop) (by fun_prop) fun x hx => (hden hx).ne')) fun x hx => ?_
    exact (add_pos_of_pos_of_nonneg one_pos (div_nonneg
      (mul_nonneg (mul_nonneg (mul_nonneg (hW q) (hv i q)) (hu i q)) (hx i)) (hden hx).le)).ne'
  · have hsum (t : ℝ) : ∑ j ∈ Finset.univ.erase i, Complex.normSq (u j q) * update x i t j =
        ∑ j ∈ Finset.univ.erase i, Complex.normSq (u j q) * x j :=
      Finset.sum_congr rfl fun j hj => by rw [update_of_ne (Finset.ne_of_mem_erase hj)]
    have hc := concaveOn_log_one_add_div (I := 1) (concaveOn_mul_div
      (mul_nonneg (mul_nonneg (hW q) (hv i q)) (hu i q))
      (mul_pos (add_pos_of_nonneg_of_pos (mul_nonneg (hW q) (hv i q)) (hs i q)) (hw i q hx))
      (mul_nonneg (hs i q).le (hu i q))) (fun t ht => div_nonneg
        (mul_nonneg (mul_nonneg (mul_nonneg (hW q) (hv i q)) (hu i q)) ht)
        (add_nonneg (mul_pos (add_pos_of_nonneg_of_pos (mul_nonneg (hW q) (hv i q)) (hs i q))
          (hw i q hx)).le (mul_nonneg (mul_nonneg (hs i q).le (hu i q)) ht))) one_pos
    refine hc.congr fun t ht => ?_
    have hx' : 0 ≤ update x i t := by
      intro j
      rcases eq_or_ne j i with rfl | hj
      · simpa using ht
      · simpa [hj] using hx j
    rw [fullPowerRate_eq hW hr hs i q hx']
    simp only [hsum, update_self, div_one]

end

end GameTheoryLib.Examples.ParallelChannels
