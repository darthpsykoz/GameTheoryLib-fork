module

public import GameTheoryLib.NormalForm.TwoPlayer
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

import GameTheoryLib.NormalForm.ZeroSum.Separable
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# An antenna array and a jammer

A receiver has `m + 1` antennas with the weights `c`. It chooses a direction `u` in which it
listens. A jammer chooses a direction `w` from which it disturbs the receiver. The directions are
points on the unit circle, and the disturbance depends on the angle between them. The receiver wants
a small disturbance, and the jammer wants a large one.

Both can choose between infinitely many directions. If all directions are possible, then both should
choose between `m + 1` directions at equal distances. The value is the sum of the powers of the
weights. If only some directions are possible, then `2 m + 1` of them are enough for each player.
-/

namespace GameTheoryLib.Examples.AntennaArray

public section

open Module ComplexConjugate

variable {m : ℕ}

/-- The power that the receiver hears if the jammer is at the angle `x` from its direction. -/
@[expose]
noncomputable def gain (c : Fin (m + 1) → ℂ) (x : Circle) : ℝ :=
  ‖∑ k : Fin (m + 1), c k * (x : ℂ) ^ (k : ℕ)‖ ^ 2

/-- The receiver chooses a direction in `T`, and the jammer chooses one in `S`. -/
@[expose]
noncomputable def game (c : Fin (m + 1) → ℂ) (T S : Set Circle) : ZeroSumGame T S ℝ where
  cost u w := gain c (w * (u : Circle)⁻¹)

/-- One of `m + 1` directions at equal distances. -/
@[expose]
noncomputable def direction (j : Fin (m + 1)) : Circle :=
  Circle.exp (2 * Real.pi * j / (m + 1))

private theorem norm_sum_sq (a : Fin (m + 1) → ℂ) :
    ‖∑ k, a k‖ ^ 2 = ∑ k, ∑ l, (a k * conj (a l)).re := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.ofReal_re (Complex.normSq _), ← Complex.mul_conj,
    map_sum, Finset.sum_mul_sum]
  simp only [Complex.re_sum]

/-- The average over the powers of a primitive root of unity. -/
private theorem sum_gain {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (m + 1)) (a : Fin (m + 1) → ℂ) :
    ∑ j : Fin (m + 1), ‖∑ k : Fin (m + 1), a k * (ζ ^ (j : ℕ)) ^ (k : ℕ)‖ ^ 2 =
      (m + 1) * ∑ k, ‖a k‖ ^ 2 := by
  have hn : ‖ζ‖ = 1 := hζ.norm'_eq_one (by omega)
  have hconj : conj ζ = ζ⁻¹ := by
    rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hn]
    simp
  have h₀ : ζ ≠ 0 := by
    rintro rfl
    simp at hn
  have horth (k l : Fin (m + 1)) :
      ∑ j : Fin (m + 1), (ζ ^ (j : ℕ)) ^ (k : ℕ) * conj ((ζ ^ (j : ℕ)) ^ (l : ℕ)) =
        if k = l then ((m + 1 : ℕ) : ℂ) else 0 := by
    have hterm (j : Fin (m + 1)) : (ζ ^ (j : ℕ)) ^ (k : ℕ) * conj ((ζ ^ (j : ℕ)) ^ (l : ℕ)) =
        (ζ ^ (k : ℕ) * (ζ ^ (l : ℕ))⁻¹) ^ (j : ℕ) := by
      simp only [map_pow, hconj, mul_pow, inv_pow, ← pow_mul, mul_comm (j : ℕ)]
    simp only [hterm]
    rw [Fin.sum_univ_eq_sum_range fun j => (ζ ^ (k : ℕ) * (ζ ^ (l : ℕ))⁻¹) ^ j]
    split_ifs with h
    · subst h
      simp [mul_inv_cancel₀ (pow_ne_zero _ h₀)]
    · have hne : ζ ^ (k : ℕ) * (ζ ^ (l : ℕ))⁻¹ ≠ 1 := by
        rw [Ne, mul_inv_eq_one₀ (pow_ne_zero _ h₀)]
        exact fun h' => h (Fin.ext (hζ.pow_inj k.2 l.2 h'))
      rw [geom_sum_eq hne, mul_pow, inv_pow, ← pow_mul, ← pow_mul, mul_comm (k : ℕ),
        mul_comm (l : ℕ), pow_mul, pow_mul, hζ.pow_eq_one]
      simp
  simp only [norm_sum_sq]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm]
  have hl (l : Fin (m + 1)) :
      ∑ j : Fin (m + 1), (a k * (ζ ^ (j : ℕ)) ^ (k : ℕ) *
        conj (a l * (ζ ^ (j : ℕ)) ^ (l : ℕ))).re =
      (a k * conj (a l) * if k = l then ((m + 1 : ℕ) : ℂ) else 0).re := by
    rw [← horth, Finset.mul_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => congrArg Complex.re ?_
    rw [map_mul]
    ring
  simp only [hl, mul_ite, mul_zero, apply_ite Complex.re, Complex.zero_re, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
    Complex.ofReal_re]
  push_cast
  ring

private theorem coe_direction (j : Fin (m + 1)) :
    (direction j : ℂ) = Complex.exp (2 * Real.pi * Complex.I / (m + 1 : ℕ)) ^ (j : ℕ) := by
  rw [direction, Circle.coe_exp, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- **The jammer.** If the jammer chooses between the `m + 1` directions with equal probabilities,
then the receiver hears the same average power in each direction. -/
theorem average_jammer (c : Fin (m + 1) → ℂ) (u : Circle) :
    ∑ j : Fin (m + 1), (1 / (m + 1) : ℝ) * gain c (direction j * u⁻¹) = ∑ k, ‖c k‖ ^ 2 := by
  have h := sum_gain (Complex.isPrimitiveRoot_exp (m + 1) (by omega))
    fun k => c k * ((u⁻¹ : Circle) : ℂ) ^ (k : ℕ)
  simp only [norm_mul, norm_pow, Circle.norm_coe, one_pow, mul_one] at h
  rw [← Finset.mul_sum, one_div, inv_mul_eq_iff_eq_mul₀ (by positivity), ← h]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [gain, Circle.coe_mul, coe_direction, mul_pow]
  congr 2
  exact Finset.sum_congr rfl fun k _ => by ring

/-- **The receiver.** If the receiver chooses between the `m + 1` directions with equal
probabilities, then each direction of the jammer gives the same average power. -/
theorem average_receiver (c : Fin (m + 1) → ℂ) (w : Circle) :
    ∑ j : Fin (m + 1), (1 / (m + 1) : ℝ) * gain c (w * (direction j)⁻¹) = ∑ k, ‖c k‖ ^ 2 := by
  have h := sum_gain (Complex.isPrimitiveRoot_exp (m + 1) (by omega)).inv
    fun k => c k * (w : ℂ) ^ (k : ℕ)
  simp only [norm_mul, norm_pow, Circle.norm_coe, one_pow, mul_one] at h
  rw [← Finset.mul_sum, one_div, inv_mul_eq_iff_eq_mul₀ (by positivity), ← h]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [gain, Circle.coe_mul, Circle.coe_inv, coe_direction, mul_pow, inv_pow]
  congr 2
  exact Finset.sum_congr rfl fun k _ => by ring

/-- The product of two powers of a point on the circle, as an affine function of its first `m`
powers. -/
private noncomputable def powers (k l : Fin (m + 1)) : (Fin m → ℂ) →ᵃ[ℝ] ℂ :=
  if h : (l : ℕ) < k then (LinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℂ)
      ⟨k - l - 1, by omega⟩).toAffineMap
  else if h : (k : ℕ) < l then (Complex.conjAe.toLinearMap ∘ₗ LinearMap.proj (R := ℝ)
      (φ := fun _ : Fin m => ℂ) ⟨l - k - 1, by omega⟩).toAffineMap
  else AffineMap.const ℝ _ 1

private theorem powers_apply (k l : Fin (m + 1)) {z : ℂ} (hz : z * conj z = 1) :
    powers k l (fun i => z ^ ((i : ℕ) + 1)) = z ^ (k : ℕ) * conj (z ^ (l : ℕ)) := by
  have hpow (n : ℕ) : z ^ n * conj z ^ n = 1 := by rw [← mul_pow, hz, one_pow]
  rw [map_pow]
  unfold powers
  split_ifs with h₁ h₂
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt h₁
    have : (k : ℕ) - l - 1 + 1 = d + 1 := by omega
    simp only [LinearMap.coe_toAffineMap, LinearMap.proj_apply, this]
    rw [hd]
    linear_combination -z ^ (d + 1) * hpow l
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt h₂
    have : (l : ℕ) - k - 1 + 1 = d + 1 := by omega
    simp only [LinearMap.coe_toAffineMap, LinearMap.comp_apply, LinearMap.proj_apply, this,
      AlgEquiv.toLinearMap_apply, Complex.conjAe_coe, map_pow]
    rw [hd]
    linear_combination -conj z ^ (d + 1) * hpow k
  · rw [show (l : ℕ) = k by omega, hpow, AffineMap.const_apply]

private theorem sum_apply {ι F : Type*} [AddCommGroup F] [Module ℝ F] (s : Finset ι)
    (f : ι → F →ᵃ[ℝ] ℝ) (y : F) : (∑ i ∈ s, f i) y = ∑ i ∈ s, f i y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [Finset.sum_insert hi, ih]

/-- **Few directions are enough.** Only the directions in the compact sets `T` and `S` are possible
for the receiver and the jammer. Then each of them has an optimal random choice between `2 m + 1`
directions. -/
theorem exists_directions (c : Fin (m + 1) → ℂ) {T S : Set Circle} (hT : IsCompact T)
    (hS : IsCompact S) (hT₀ : T.Nonempty) (hS₀ : S.Nonempty) :
    ∃ (v : ℝ) (b : Fin (2 * m + 1) → T) (p : Fin (2 * m + 1) → ℝ) (a : Fin (2 * m + 1) → S)
      (q : Fin (2 * m + 1) → ℝ),
      ((∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1) ∧ ((∀ i, 0 ≤ q i) ∧ ∑ i, q i = 1) ∧
      (∀ w, ∑ i, p i * (game c T S).cost (b i) w ≤ v) ∧
      ∀ u, v ≤ ∑ i, q i * (game c T S).cost u (a i) := by
  have : CompactSpace T := isCompact_iff_compactSpace.1 hT
  have : CompactSpace S := isCompact_iff_compactSpace.1 hS
  have : Nonempty T := hT₀.to_subtype
  have : Nonempty S := hS₀.to_subtype
  let L (w : S) : (Fin m → ℂ) →ᵃ[ℝ] ℝ := ∑ k, ∑ l,
    (Complex.reLm ∘ₗ LinearMap.mulLeft ℝ (c k * (w : ℂ) ^ (k : ℕ) *
      conj (c l * (w : ℂ) ^ (l : ℕ)))).toAffineMap.comp (powers k l)
  have h := (game c T S).exists_optimal_mixtures
    (φ := fun u (i : Fin m) => (((u : Circle)⁻¹ : Circle) : ℂ) ^ ((i : ℕ) + 1)) (by fun_prop) L
    (fun u w => by
      have hL (y : Fin m → ℂ) : L w y = ∑ k, ∑ l, (c k * (w : ℂ) ^ (k : ℕ) *
          conj (c l * (w : ℂ) ^ (l : ℕ)) * powers k l y).re := by
        simp only [L, sum_apply]
        rfl
      rw [hL]
      have hz : (((u : Circle)⁻¹ : Circle) : ℂ) * conj (((u : Circle)⁻¹ : Circle) : ℂ) = 1 := by
        rw [Complex.mul_conj, Circle.normSq_coe, Complex.ofReal_one]
      simp only [powers_apply _ _ hz, game, gain, norm_sum_sq, Circle.coe_mul, mul_pow, map_mul]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
      congr 1
      ring)
    (fun u => by
      simp only [game, gain]
      fun_prop)
  have hd : finrank ℝ (Fin m → ℂ) = 2 * m := by
    rw [finrank_pi_fintype]
    simp [Complex.finrank_real_complex, mul_comm]
  rwa [hd] at h

end

end GameTheoryLib.Examples.AntennaArray
