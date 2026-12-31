module

public import GameTheoryLib.Examples.NormalForm.ParallelChannels
public import Mathlib.Basic.Complex.Basic

import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Order.Lattice

/-!
# Parallel channels with relays

Every user splits a power budget over finitely many channels, and each channel has a relay that
helps. The gains are complex numbers: `h j i q` is the gain from user `j` to the receiver of user
`i`, `u j q` is the gain from user `j` to the relay, and `v i q` is the gain from the relay to the
receiver of user `i`. We show that an equilibrium exists for two kinds of relays.

- A relay that amplifies its input by a constant factor only changes the gains and the noise. So
  this is a game with interference.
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

end

end GameTheoryLib.Examples.ParallelChannels
