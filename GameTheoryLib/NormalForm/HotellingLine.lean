module

public import GameTheoryLib.NormalForm.LocationGame

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Two sellers on a line, with linear costs

This is the model of Hotelling. The customers are spread evenly over the interval `[0, 1]`, and the
two sellers have the places `x < y`. The way over the distance `d` costs `t * d`.

Here a seller who asks a very low price gets all customers at once, also those behind the other
seller. So an equilibrium of the prices needs places that are far enough from each other. The
theorem of d'Aspremont, Gabszewicz and Thisse says exactly when there is one. If there is one, then
it is the only one.

If both sellers have the same distance `a` to their ends of the line, then there is an equilibrium
if and only if `a ≤ 1 / 4`.
-/

namespace GameTheoryLib

open MeasureTheory Set

public section

/-- The market share for linear costs if the first seller is on the left. If the prices are too
different, then one seller gets everything.

Reference: Gabszewicz and Thisse, *Location*, in *Handbook of Game Theory* 1 (1992), §2.1.1. -/
theorem marketShare_linear {t x y : ℝ} (ht : 0 < t) (hx : 0 ≤ x) (hxy : x < y) (hy : y ≤ 1)
    (p q : ℝ) :
    marketShare (fun d => t * d) x y p q =
      if p < q - t * (y - x) then 1 else if q + t * (y - x) < p then 0 else
        (t * (x + y) + q - p) / (2 * t) := by
  have ht2 : 0 < 2 * t := by linarith
  have hd : 0 < t * (y - x) := mul_pos ht (by linarith)
  -- The difference of the distances is at least `x - y` and at most `y - x`.
  have habs (z : ℝ) : |z - x| ≤ |z - y| + (y - x) ∧ |z - y| ≤ |z - x| + (y - x) := by
    have h1 := abs_sub_abs_le_abs_sub (z - x) (z - y)
    have h2 := abs_sub_abs_le_abs_sub (z - y) (z - x)
    rw [show z - x - (z - y) = y - x by ring, abs_of_pos (sub_pos.2 hxy)] at h1
    rw [show z - y - (z - x) = -(y - x) by ring, abs_neg, abs_of_pos (sub_pos.2 hxy)] at h2
    constructor <;> linarith
  split_ifs with h1 h2
  · rw [marketShare, volume_real_eq_of_forall (m := 1)]
    · simp
    · intro z _ _
      have := mul_le_mul_of_nonneg_left (habs z).1 ht.le
      exact Or.inl (by linarith)
    · exact fun z hz hz' => absurd hz.2 (not_le.2 hz')
  · rw [marketShare, volume_real_eq_of_forall (m := 0)]
    · simp
    · exact fun z hz hz' => absurd hz.1 (not_le.2 hz')
    · intro z _ _
      have := mul_le_mul_of_nonneg_left (habs z).2 ht.le
      rintro (h' | h') <;> linarith [h']
  · have hm1 : x ≤ (t * (x + y) + q - p) / (2 * t) := by
      rw [le_div_iff₀ ht2]
      linarith
    have hm2 : (t * (x + y) + q - p) / (2 * t) ≤ y := by
      rw [div_le_iff₀ ht2]
      linarith
    rw [marketShare, volume_real_eq_of_forall (m := (t * (x + y) + q - p) / (2 * t)),
      min_eq_right (hm2.trans hy), max_eq_right (hx.trans hm1)]
    · intro z _ hz
      have hzy : z < y := hz.trans_le hm2
      rw [lt_div_iff₀ ht2] at hz
      rcases le_total z x with hzx | hzx
      · rw [abs_of_nonpos (by linarith), abs_of_neg (by linarith)]
        rcases (not_lt.1 h2).lt_or_eq with h | h
        · exact Or.inl (by linarith)
        · exact Or.inr ⟨by linarith, by linarith⟩
      · rw [abs_of_nonneg (by linarith), abs_of_neg (by linarith)]
        exact Or.inl (by linarith)
    · intro z _ hz
      have hzx : x < z := hm1.trans_lt hz
      rw [div_lt_iff₀ ht2] at hz
      rcases le_total z y with hzy | hzy
      · rw [abs_of_pos (by linarith), abs_of_nonpos (by linarith)]
        rintro (h' | h') <;> linarith [h']
      · rw [abs_of_pos (by linarith), abs_of_nonneg (by linarith)]
        rintro (h' | ⟨-, h'⟩) <;> linarith

/-- The share of the second seller is the share of a first seller on the turned line. -/
theorem one_sub_marketShare_linear {t x y : ℝ} (ht : 0 < t) (hx : 0 ≤ x) (hxy : x < y)
    (hy : y ≤ 1) (p q : ℝ) :
    1 - marketShare (fun d => t * d) x y p q =
      marketShare (fun d => t * d) (1 - y) (1 - x) q p := by
  have hd : 0 < t * (y - x) := mul_pos ht (by linarith)
  rw [marketShare_linear ht hx hxy hy, marketShare_linear ht (by linarith) (by linarith)
    (by linarith), show 1 - x - (1 - y) = y - x by ring]
  rcases lt_or_ge p (q - t * (y - x)) with h | h
  · rw [ite_eq_left h, ite_eq_right (by linarith), ite_eq_left (by linarith), sub_self]
  · rcases lt_or_ge (q + t * (y - x)) p with h' | h'
    · rw [ite_eq_right (by linarith), ite_eq_left h', ite_eq_left (by linarith), sub_zero]
    · rw [ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_right (by linarith),
        ite_eq_right (by linarith)]
      field_simp
      ring

/-- What the first seller gets from a price that is best for it. -/
private theorem best_linear {t x y p q : ℝ} (ht : 0 < t) (hx : 0 ≤ x) (hxy : x < y) (hy : y ≤ 1)
    (hq : 0 ≤ q)
    (h : ∀ p', 0 ≤ p' → p' * marketShare (fun d => t * d) x y p' q ≤
      p * marketShare (fun d => t * d) x y p q) :
    0 < p * marketShare (fun d => t * d) x y p q ∧
      q - t * (y - x) ≤ p * marketShare (fun d => t * d) x y p q := by
  have hd : 0 < t * (y - x) := mul_pos ht (by linarith)
  have hsx : 0 ≤ t * x := mul_nonneg ht.le hx
  have hpos : 0 < p * marketShare (fun d => t * d) x y p q := by
    refine lt_of_lt_of_le ?_ (h (q + t * (y - x) / 2) (by linarith))
    rw [marketShare_linear ht hx hxy hy, ite_eq_right (by linarith), ite_eq_right (by linarith)]
    exact mul_pos (by linarith) (div_pos (by linarith) (by linarith))
  refine ⟨hpos, le_of_forall_lt fun r hr => ?_⟩
  rcases lt_or_ge r 0 with h0 | h0
  · exact h0.trans hpos
  · -- A price just below `q - t * (y - x)` gets all customers.
    have := h ((r + (q - t * (y - x))) / 2) (by linarith)
    rw [marketShare_linear ht hx hxy hy, ite_eq_left (by linarith)] at this
    linarith

/-- If both sellers have customers on both sides, then the price is at the top of a parabola. -/
private theorem best_linear_eq {t x y p q : ℝ} (ht : 0 < t) (hx : 0 ≤ x) (hxy : x < y)
    (hy : y ≤ 1) (hq : 0 ≤ q) (h1 : q - t * (y - x) < p) (h2 : p < q + t * (y - x))
    (h : ∀ p', 0 ≤ p' → p' * marketShare (fun d => t * d) x y p' q ≤
      p * marketShare (fun d => t * d) x y p q) :
    p = (t * (x + y) + q) / 2 := by
  have hA : 0 < t * (x + y) + q := add_pos_of_pos_of_nonneg (mul_pos ht (by linarith)) hq
  have key (p' : ℝ) (hp' : 0 ≤ p') (h1' : q - t * (y - x) ≤ p') (h2' : p' ≤ q + t * (y - x)) :
      p' * (t * (x + y) + q - p') ≤ p * (t * (x + y) + q - p) := by
    have := h p' hp'
    rw [marketShare_linear ht hx hxy hy, marketShare_linear ht hx hxy hy,
      ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_right (by linarith),
      ite_eq_right (by linarith), ← mul_div_assoc, ← mul_div_assoc,
      div_le_div_iff_of_pos_right (by linarith)] at this
    exact this
  rcases lt_trichotomy p ((t * (x + y) + q) / 2) with hlt | heq | hlt
  · have hlt' : p < min ((t * (x + y) + q) / 2) (q + t * (y - x)) := lt_min hlt h2
    have hle := min_le_left ((t * (x + y) + q) / 2) (q + t * (y - x))
    have hge : 0 ≤ min ((t * (x + y) + q) / 2) (q + t * (y - x)) :=
      le_min (by linarith) (by linarith [mul_pos ht (sub_pos.2 hxy)])
    have := key _ hge (by linarith) (min_le_right _ _)
    nlinarith
  · exact heq
  · have hlt' : max ((t * (x + y) + q) / 2) (q - t * (y - x)) < p := max_lt hlt h1
    have hle := le_max_left ((t * (x + y) + q) / 2) (q - t * (y - x))
    have := key _ (by linarith) (le_max_right _ _) (by linarith)
    nlinarith

/-- If the price is at the top of the parabola, and if it is not good to take all customers, then
the price is best. -/
private theorem best_linear_of_eq {t x y p q : ℝ} (ht : 0 < t) (hx : 0 ≤ x) (hxy : x < y)
    (hy : y ≤ 1) (h1 : q - t * (y - x) ≤ p) (h2 : p ≤ q + t * (y - x))
    (hp : p = (t * (x + y) + q) / 2) (hall : q - t * (y - x) ≤ p ^ 2 / (2 * t)) (p' : ℝ) :
    p' * marketShare (fun d => t * d) x y p' q ≤ p * marketShare (fun d => t * d) x y p q := by
  have ht2 : 0 < 2 * t := by linarith
  have hS : p * marketShare (fun d => t * d) x y p q = p ^ 2 / (2 * t) := by
    rw [marketShare_linear ht hx hxy hy, ite_eq_right (by linarith), ite_eq_right (by linarith),
      show t * (x + y) + q - p = p by linarith]
    ring
  rw [hS, marketShare_linear ht hx hxy hy]
  split_ifs with h h'
  · linarith
  · rw [mul_zero]
    positivity
  · rw [← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ ht2.le
    rw [show t * (x + y) + q - p' = 2 * p - p' by linarith]
    linarith [sq_nonneg (p - p')]

/-- **When Hotelling's sellers have an equilibrium.** The two sellers have the places `x < y` on the
line, and the way over the distance `d` costs `t * d`. The prices `p` and `q` are an equilibrium if
and only if they have the values below, and if the places are far enough from each other.

Reference: Gabszewicz and Thisse, *Location*, in *Handbook of Game Theory* 1 (1992), Proposition 1
(d'Aspremont, Gabszewicz and Thisse). There, the places are `a = x` and `b = 1 - y`. -/
theorem isPriceEquilibrium_linear_iff {t x y : ℝ} (ht : 0 < t) (hx : 0 ≤ x) (hxy : x < y)
    (hy : y ≤ 1) (p q : ℝ) :
    IsPriceEquilibrium (marketShare (fun d => t * d) x y) p q ↔
      (p = t * (1 + (x - (1 - y)) / 3) ∧ q = t * (1 + ((1 - y) - x) / 3)) ∧
        4 / 3 * (x + 2 * (1 - y)) ≤ (1 + (x - (1 - y)) / 3) ^ 2 ∧
        4 / 3 * ((1 - y) + 2 * x) ≤ (1 + ((1 - y) - x) / 3) ^ 2 := by
  have ht2 : 0 < 2 * t := by linarith
  have hx' : 0 ≤ 1 - y := by linarith
  have hxy' : 1 - y < 1 - x := by linarith
  have hy' : 1 - x ≤ 1 := by linarith
  have hd : 1 - x - (1 - y) = y - x := by ring
  have hs := one_sub_marketShare_linear ht hx hxy hy
  have hsq (r : ℝ) : (t * r) ^ 2 / (2 * t) = t * (r ^ 2 / 2) := by
    field_simp
  simp only [IsPriceEquilibrium, hs]
  constructor
  · rintro ⟨hp, hq, h1, h2⟩
    obtain ⟨hpos1, hall1⟩ := best_linear ht hx hxy hy hq h1
    obtain ⟨hpos2, hall2⟩ := best_linear ht hx' hxy' hy' hp h2
    rw [hd] at hall2
    have hs1 := pos_of_mul_pos_right hpos1 hp
    have hs2 := pos_of_mul_pos_right hpos2 hq
    have hp0 : 0 < p := hp.lt_of_ne fun h => by simp [← h] at hpos1
    have hq0 : 0 < q := hq.lt_of_ne fun h => by simp [← h] at hpos2
    rw [← hs] at hs2
    have hlt1 : q - t * (y - x) < p :=
      hall1.trans_lt (mul_lt_of_lt_one_right hp0 (by linarith))
    have hlt2 : p - t * (y - x) < q :=
      hall2.trans_lt (mul_lt_of_lt_one_right hq0 (by rw [← hs]; linarith))
    have e1 := best_linear_eq ht hx hxy hy hq hlt1 (by linarith) h1
    have e2 := best_linear_eq ht hx' hxy' hy' hp (by rwa [hd]) (by rw [hd]; linarith) h2
    have hpe : p = t * (1 + (x - (1 - y)) / 3) := by linarith
    have hqe : q = t * (1 + ((1 - y) - x) / 3) := by linarith
    refine ⟨⟨hpe, hqe⟩, ?_, ?_⟩
    · rw [marketShare_linear ht hx hxy hy, ite_eq_right (by linarith), ite_eq_right (by linarith),
        show t * (x + y) + q - p = p by linarith, ← mul_div_assoc, ← sq, hpe, hqe, hsq] at hall1
      nlinarith [le_of_mul_le_mul_left (a := t) (b := 1 + ((1 - y) - x) / 3 - (y - x))
        (c := (1 + (x - (1 - y)) / 3) ^ 2 / 2) (by linarith) ht]
    · rw [marketShare_linear ht hx' hxy' hy', hd, ite_eq_right (by linarith),
        ite_eq_right (by linarith), show t * (1 - y + (1 - x)) + p - q = q by linarith,
        ← mul_div_assoc, ← sq, hpe, hqe, hsq] at hall2
      nlinarith [le_of_mul_le_mul_left (a := t) (b := 1 + (x - (1 - y)) / 3 - (y - x))
        (c := (1 + ((1 - y) - x) / 3) ^ 2 / 2) (by linarith) ht]
  · rintro ⟨⟨hp, hq⟩, h1, h2⟩
    -- The prices are not too different.
    have hn1 : (1 + ((1 - y) - x) / 3) - (y - x) ≤ 1 + (x - (1 - y)) / 3 := by
      by_contra! h
      nlinarith
    have hn2 : (1 + (x - (1 - y)) / 3) - (y - x) ≤ 1 + ((1 - y) - x) / 3 := by
      by_contra! h
      nlinarith
    have hn1' := mul_le_mul_of_nonneg_left hn1 ht.le
    have hn2' := mul_le_mul_of_nonneg_left hn2 ht.le
    have ha1 := mul_le_mul_of_nonneg_left h1 ht.le
    have ha2 := mul_le_mul_of_nonneg_left h2 ht.le
    refine ⟨?_, ?_, fun p' _ => ?_, fun q' _ => ?_⟩
    · rw [hp]
      exact mul_nonneg ht.le (by linarith)
    · rw [hq]
      exact mul_nonneg ht.le (by linarith)
    · refine best_linear_of_eq ht hx hxy hy (by linarith) (by linarith) (by linarith) ?_ p'
      rw [hp, hq, hsq]
      linarith
    · refine best_linear_of_eq ht hx' hxy' hy' ?_ ?_ (by linarith) ?_ q'
      · rw [hd]
        linarith
      · rw [hd]
        linarith
      · rw [hd, hp, hq, hsq]
        linarith

/-- For linear costs, there is an equilibrium of the prices if and only if the places are far enough
from each other.

Reference: Gabszewicz and Thisse, *Location*, in *Handbook of Game Theory* 1 (1992),
Proposition 1. -/
theorem exists_isPriceEquilibrium_linear_iff {t x y : ℝ} (ht : 0 < t) (hx : 0 ≤ x) (hxy : x < y)
    (hy : y ≤ 1) :
    (∃ p q, IsPriceEquilibrium (marketShare (fun d => t * d) x y) p q) ↔
      4 / 3 * (x + 2 * (1 - y)) ≤ (1 + (x - (1 - y)) / 3) ^ 2 ∧
        4 / 3 * ((1 - y) + 2 * x) ≤ (1 + ((1 - y) - x) / 3) ^ 2 := by
  simp only [isPriceEquilibrium_linear_iff ht hx hxy hy]
  exact ⟨fun ⟨_, _, h⟩ => h.2, fun h => ⟨_, _, ⟨rfl, rfl⟩, h⟩⟩

/-- **One quarter.** If both sellers have the same distance `a` to their ends of the line, then
there is an equilibrium of the prices if and only if `a` is at most one quarter.

Reference: Gabszewicz and Thisse, *Location*, in *Handbook of Game Theory* 1 (1992), after
Proposition 1. -/
theorem exists_isPriceEquilibrium_symmetric_iff {t a : ℝ} (ht : 0 < t) (ha : 0 ≤ a)
    (ha' : a < 1 / 2) :
    (∃ p q, IsPriceEquilibrium (marketShare (fun d => t * d) a (1 - a)) p q) ↔ a ≤ 1 / 4 := by
  rw [exists_isPriceEquilibrium_linear_iff ht ha (by linarith) (by linarith)]
  constructor
  · intro h
    linarith [h.1]
  · intro h
    constructor <;> linarith

/-- **A step towards the other seller pays.** With linear costs, the first seller earns more at a
place that is nearer to the other one, as long as there is still an equilibrium of the prices. With
quadratic costs, it is the other way round: see `places_with_prices_are_ends_iff`.

Reference: this follows from Gabszewicz and Thisse, *Location*, in *Handbook of Game Theory* 1
(1992), Proposition 1. -/
theorem profit_lt_of_nearer {t x x' y p q p' q' : ℝ} (ht : 0 < t) (hx : 0 ≤ x) (hxx' : x < x')
    (hxy : x' < y) (hy : y ≤ 1)
    (h : IsPriceEquilibrium (marketShare (fun d => t * d) x y) p q)
    (h' : IsPriceEquilibrium (marketShare (fun d => t * d) x' y) p' q') :
    p * marketShare (fun d => t * d) x y p q < p' * marketShare (fun d => t * d) x' y p' q' := by
  have key {x p q : ℝ} (hx : 0 ≤ x) (hxy : x < y)
      (h : IsPriceEquilibrium (marketShare (fun d => t * d) x y) p q) :
      p * marketShare (fun d => t * d) x y p q = t * (2 + x + y) ^ 2 / 18 := by
    have hpos := best_linear ht hx hxy hy h.2.1 h.2.2.1
    obtain ⟨⟨hp, hq⟩, h1, -⟩ := (isPriceEquilibrium_linear_iff ht hx hxy hy p q).1 h
    have hall := hpos.1
    rw [marketShare_linear ht hx hxy hy] at hall ⊢
    split_ifs at hall ⊢ with h2 h3
    · exfalso
      rw [hp, hq] at h2
      have := lt_of_mul_lt_mul_left (a := t) (b := 1 + (x - (1 - y)) / 3)
        (c := 1 + ((1 - y) - x) / 3 - (y - x)) (by linarith) ht.le
      nlinarith
    · simp at hall
    · rw [hp, hq]
      field_simp
      ring
  rw [key hx (hxx'.trans hxy) h, key (hx.trans hxx'.le) hxy h']
  have : (2 + x + y) ^ 2 < (2 + x' + y) ^ 2 := by nlinarith
  linarith [mul_lt_mul_of_pos_left this ht]

end

end GameTheoryLib
