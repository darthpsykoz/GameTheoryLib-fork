module

public import GameTheoryLib.NormalForm.TwoPlayer
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Two sellers on a line

The customers are spread evenly over the interval `[0, 1]`. Two sellers have places on this line,
for example two providers with a base station each. Each seller asks a price, and each customer also
has a cost that depends on the distance to the seller. A customer buys from the seller with the
lower total cost.

- If both sellers have the same place, then the only equilibrium prices are zero.
- If the cost is quadratic in the distance, then there is exactly one equilibrium of the prices for
  all places.
- Let the sellers first choose their places, and then their prices. With quadratic costs, they
  choose the two ends of the line. So they are as far from each other as possible, because this
  makes the competition weaker.

The file `HotellingLine` treats costs that are linear in the distance.
-/

namespace GameTheoryLib

open MeasureTheory Set

public section

/-! ### The model -/

/-- The share of the customers who buy from the first seller. The sellers have the places `x` and
`y` and ask the prices `p` and `q`. The way over the distance `d` costs `c d`. If both sellers are
equally good for a customer, then the customer goes to the nearer one.

Reference: Gabszewicz and Thisse, *Location*, in *Handbook of Game Theory* 1 (1992), §2.1.1. -/
@[expose]
noncomputable def marketShare (c : ℝ → ℝ) (x y p q : ℝ) : ℝ :=
  volume.real {z | z ∈ Icc (0 : ℝ) 1 ∧ (p + c |z - x| < q + c |z - y| ∨
    p + c |z - x| = q + c |z - y| ∧ |z - x| ≤ |z - y|)}

/-- The prices `p` and `q` are an equilibrium if the first seller has the market share `S p q` and
the second one has the rest. Prices are not negative.

Reference: Gabszewicz and Thisse, *Location*, in *Handbook of Game Theory* 1 (1992), §2.1.1. -/
@[expose]
def IsPriceEquilibrium (S : ℝ → ℝ → ℝ) (p q : ℝ) : Prop :=
  0 ≤ p ∧ 0 ≤ q ∧ (∀ p', 0 ≤ p' → p' * S p' q ≤ p * S p q) ∧
    ∀ q', 0 ≤ q' → q' * (1 - S p q') ≤ q * (1 - S p q)

/-- The game in which the sellers choose their prices. -/
@[expose]
noncomputable def priceGame (S : ℝ → ℝ → ℝ) : TwoPlayerGame (Ici (0 : ℝ)) (Ici (0 : ℝ)) ℝ where
  payoff₁ p q := p * S p q
  payoff₂ p q := q * (1 - S p q)

/-- The equilibria of the prices are the Nash equilibria of the game. -/
theorem isNashEquilibrium_priceGame_iff {S : ℝ → ℝ → ℝ} (p q : Ici (0 : ℝ)) :
    (priceGame S).toStrategicGame.IsNashEquilibrium ((priceGame S).profile p q) ↔
      IsPriceEquilibrium S p q := by
  rw [TwoPlayerGame.isNashEquilibrium_iff]
  exact ⟨fun h => ⟨p.2, q.2, fun p' hp' => h.1 ⟨p', hp'⟩, fun q' hq' => h.2 ⟨q', hq'⟩⟩,
    fun h => ⟨fun p' => h.2.2.1 p' p'.2, fun q' => h.2.2.2 q' q'.2⟩⟩

/-- If exactly the customers to the left of `m` buy from the first seller, then the market share is
`m`, or the nearest number in `[0, 1]`. The customer at `m` does not matter. -/
theorem volume_real_eq_of_forall {P : ℝ → Prop} {m : ℝ}
    (h1 : ∀ z ∈ Icc (0 : ℝ) 1, z < m → P z) (h2 : ∀ z ∈ Icc (0 : ℝ) 1, m < z → ¬ P z) :
    volume.real {z | z ∈ Icc (0 : ℝ) 1 ∧ P z} = max 0 (min 1 m) := by
  have hae : {z | z ∈ Icc (0 : ℝ) 1 ∧ P z} =ᵐ[volume] Icc (0 : ℝ) (min 1 m) := by
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (μ := volume) m)] with z hz
    refine ⟨fun h => ⟨h.1.1, le_min h.1.2 ?_⟩, fun h => ?_⟩
    · by_contra! hlt
      exact h2 z h.1 hlt h.2
    · have hz1 : z ∈ Icc (0 : ℝ) 1 := ⟨h.1, h.2.trans (min_le_left _ _)⟩
      exact ⟨hz1, h1 z hz1 ((h.2.trans (min_le_right _ _)).lt_of_ne hz)⟩
  rw [measureReal_congr hae, Real.volume_real_Icc, sub_zero, max_comm]

/-- The line looks the same from both ends. -/
theorem marketShare_one_sub (c : ℝ → ℝ) (x y p q : ℝ) :
    marketShare c (1 - x) (1 - y) p q = marketShare c x y p q := by
  have habs (z w : ℝ) : |1 - z - (1 - w)| = |z - w| := by
    rw [show 1 - z - (1 - w) = -(z - w) by ring, abs_neg]
  have hpre : (fun z : ℝ => 1 - z) ⁻¹' {z | z ∈ Icc (0 : ℝ) 1 ∧
      (p + c |z - (1 - x)| < q + c |z - (1 - y)| ∨
        p + c |z - (1 - x)| = q + c |z - (1 - y)| ∧ |z - (1 - x)| ≤ |z - (1 - y)|)} =
      {z | z ∈ Icc (0 : ℝ) 1 ∧ (p + c |z - x| < q + c |z - y| ∨
        p + c |z - x| = q + c |z - y| ∧ |z - x| ≤ |z - y|)} := by
    ext z
    simp only [mem_preimage, mem_ofPred_eq, habs, mem_Icc]
    refine and_congr_left fun _ => ⟨fun h => ⟨?_, ?_⟩, fun h => ⟨?_, ?_⟩⟩ <;> linarith [h.1, h.2]
  have hmp := (Measure.measurePreserving_sub_left volume (1 : ℝ))
  rw [marketShare, marketShare, ← hpre]
  exact congrArg ENNReal.toReal
    (hmp.measure_preimage_equiv (f := MeasurableEquiv.subLeft (1 : ℝ)) _).symm

/-! ### The same place -/

/-- At the same place, only the price matters. -/
theorem marketShare_self (c : ℝ → ℝ) (x p q : ℝ) :
    marketShare c x x p q = if p ≤ q then 1 else 0 := by
  split_ifs with h
  · rw [marketShare, volume_real_eq_of_forall (m := 1)]
    · simp
    · intro z _ _
      rcases h.lt_or_eq with h | h
      · exact Or.inl (by linarith)
      · exact Or.inr ⟨by rw [h], le_rfl⟩
    · exact fun z hz hz' => absurd hz.2 (not_le.2 hz')
  · rw [marketShare, volume_real_eq_of_forall (m := 0)]
    · simp
    · exact fun z hz hz' => absurd hz.1 (not_le.2 hz')
    · rintro z _ _ (h' | h') <;> exact h (by linarith [h'])

/-- **At the same place, both sellers earn nothing.** The only equilibrium prices are zero.

Reference: Gabszewicz and Thisse, *Location*, in *Handbook of Game Theory* 1 (1992), Proposition 1
(for linear costs). -/
theorem isPriceEquilibrium_self_iff (c : ℝ → ℝ) (x p q : ℝ) :
    IsPriceEquilibrium (marketShare c x x) p q ↔ p = 0 ∧ q = 0 := by
  simp only [IsPriceEquilibrium, marketShare_self]
  constructor
  · rintro ⟨hp, hq, h1, h2⟩
    rcases lt_trichotomy p q with h | h | h
    · -- The first seller can ask a higher price.
      have := h1 q hq
      simp only [le_refl, h.le, ite_true, mul_one] at this
      linarith
    · subst h
      by_contra hne
      have hp' : 0 < p := hp.lt_of_ne fun h => hne ⟨h.symm, h.symm⟩
      have := h2 (p / 2) (by linarith)
      rw [ite_eq_right (by linarith), ite_eq_left le_rfl] at this
      linarith
    · by_cases hq' : q = 0
      · have := h2 (p / 2) (by linarith)
        rw [ite_eq_right (by linarith), ite_eq_right (by linarith), hq'] at this
        linarith
      · have := h1 q hq
        rw [ite_eq_left le_rfl, ite_eq_right (by linarith)] at this
        exact absurd (by linarith) (hq.lt_of_ne' hq').not_ge
  · rintro ⟨rfl, rfl⟩
    refine ⟨le_rfl, le_rfl, fun p' hp' => ?_, fun q' hq' => ?_⟩
    · rw [zero_mul]
      split_ifs with h
      · linarith
      · simp
    · simp [hq']

/-! ### Quadratic costs -/

/-- A seller with the demand `(A - p) / D`, but at least `0` and at most `1`, has exactly one best
price. -/
private theorem best_price_iff {A D p : ℝ} (hA : 0 < A) (hD : 0 < D) (hp : 0 ≤ p) :
    (∀ p', 0 ≤ p' → p' * max 0 (min 1 ((A - p') / D)) ≤ p * max 0 (min 1 ((A - p) / D))) ↔
      p = max (A / 2) (A - D) := by
  have hle (p : ℝ) (hp : 0 ≤ p) (h : p ≤ A) :
      p * max 0 (min 1 ((A - p) / D)) ≤ p * ((A - p) / D) :=
    mul_le_mul_of_nonneg_left (max_le (div_nonneg (by linarith) hD.le) (min_le_right _ _)) hp
  have hle1 (p : ℝ) (hp : 0 ≤ p) : p * max 0 (min 1 ((A - p) / D)) ≤ p :=
    mul_le_of_le_one_right hp (max_le zero_le_one (min_le_left _ _))
  have hzero (p : ℝ) (h : A ≤ p) : max 0 (min 1 ((A - p) / D)) = 0 :=
    max_eq_left ((min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith) hD.le))
  rcases lt_or_ge A (2 * D) with hAD | hAD
  · -- The best price is in the middle, and both sellers have customers.
    have hm : max (A / 2) (A - D) = A / 2 := max_eq_left (by linarith)
    rw [hm]
    have hhalf : A / 2 * max 0 (min 1 ((A - A / 2) / D)) = A ^ 2 / 4 / D := by
      rw [min_eq_right ((div_le_one hD).2 (by linarith)),
        max_eq_right (div_nonneg (by linarith) hD.le)]
      field_simp
      ring
    have hbound (p : ℝ) (hp : 0 ≤ p) (h : p ≤ A) :
        p * max 0 (min 1 ((A - p) / D)) ≤ (A ^ 2 / 4 - (p - A / 2) ^ 2) / D := by
      refine (hle p hp h).trans_eq ?_
      field_simp
      ring
    constructor
    · intro h
      have h1 := h (A / 2) (by linarith)
      rw [hhalf] at h1
      have hpA : p ≤ A := by
        by_contra! hlt
        rw [hzero p hlt.le, mul_zero] at h1
        have : 0 < A ^ 2 / 4 / D := by positivity
        linarith
      have h2 := (div_le_div_iff_of_pos_right hD).1 (h1.trans (hbound p hp hpA))
      have h3 : (p - A / 2) ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
      linarith [pow_eq_zero_iff (two_ne_zero) |>.1 h3]
    · rintro rfl p' hp'
      rw [hhalf]
      rcases le_total p' A with h | h
      · refine (hbound p' hp' h).trans (div_le_div_of_nonneg_right ?_ hD.le)
        linarith [sq_nonneg (p' - A / 2)]
      · rw [hzero p' h, mul_zero]
        positivity
  · -- The seller serves all customers.
    have hm : max (A / 2) (A - D) = A - D := max_eq_right (by linarith)
    rw [hm]
    have hall : (A - D) * max 0 (min 1 ((A - (A - D)) / D)) = A - D := by
      rw [sub_sub_cancel, div_self hD.ne']
      simp
    have hbound (p : ℝ) (hp : A - D < p) : p * max 0 (min 1 ((A - p) / D)) < A - D := by
      rcases le_total p A with h | h
      · refine (hle p (by linarith) h).trans_lt ?_
        rw [← mul_div_assoc, div_lt_iff₀ hD]
        nlinarith [mul_pos (sub_pos.2 hp) (show 0 < p - D by linarith)]
      · rw [hzero p h, mul_zero]
        linarith
    constructor
    · intro h
      have h1 := h (A - D) (by linarith)
      rw [hall] at h1
      refine le_antisymm (not_lt.1 fun hlt => ?_) (h1.trans (hle1 p hp))
      exact (h1.trans_lt (hbound p hlt)).false
    · rintro rfl p' hp'
      rw [hall]
      rcases le_or_gt p' (A - D) with h | h
      · exact (hle1 p' hp').trans h
      · exact (hbound p' h).le

/-- The market share for quadratic costs if the first seller is on the left.

Reference: Gabszewicz and Thisse, *Location*, in *Handbook of Game Theory* 1 (1992), §2.1.1. -/
theorem marketShare_quadratic {s x y : ℝ} (hs : 0 < s) (hxy : x < y) (p q : ℝ) :
    marketShare (fun d => s * d ^ 2) x y p q =
      max 0 (min 1 ((s * (y ^ 2 - x ^ 2) + q - p) / (2 * s * (y - x)))) := by
  have hD : 0 < 2 * s * (y - x) := mul_pos (by linarith) (by linarith)
  refine volume_real_eq_of_forall (fun z _ hz => Or.inl ?_) fun z _ hz => ?_
  · rw [lt_div_iff₀ hD] at hz
    simp only [sq_abs]
    linear_combination hz
  · rw [div_lt_iff₀ hD] at hz
    simp only [sq_abs, not_or, not_and_or]
    refine ⟨not_lt.2 ?_, Or.inl (ne_of_gt ?_)⟩ <;> linear_combination hz

/-- **One equilibrium for quadratic costs.** Let the way over the distance `d` cost `s * d ^ 2`, and
let the first seller be on the left. Then there is exactly one equilibrium of the prices.

Reference: Gabszewicz and Thisse, *Location*, in *Handbook of Game Theory* 1 (1992), equation (1)
(d'Aspremont, Gabszewicz and Thisse). -/
theorem isPriceEquilibrium_quadratic_iff {s x y : ℝ} (hs : 0 < s) (hx : 0 ≤ x) (hxy : x < y)
    (hy : y ≤ 1) (p q : ℝ) :
    IsPriceEquilibrium (marketShare (fun d => s * d ^ 2) x y) p q ↔
      p = s * (y - x) * (2 + x + y) / 3 ∧ q = s * (y - x) * (4 - x - y) / 3 := by
  have hsd : 0 < s * (y - x) := mul_pos hs (by linarith)
  have hD : 0 < 2 * s * (y - x) := by linarith
  -- The first seller has the demand `(A - p) / D`, and the second one has `(B - q) / D`.
  have h1 (p q : ℝ) : marketShare (fun d => s * d ^ 2) x y p q =
      max 0 (min 1 ((s * (y - x) * (x + y) + q - p) / (2 * s * (y - x)))) := by
    rw [marketShare_quadratic hs hxy]
    congr 4
    ring
  have h2 (p q : ℝ) : 1 - marketShare (fun d => s * d ^ 2) x y p q =
      max 0 (min 1 ((s * (y - x) * (2 - x - y) + p - q) / (2 * s * (y - x)))) := by
    rw [h1, show (s * (y - x) * (2 - x - y) + p - q) / (2 * s * (y - x)) =
      1 - (s * (y - x) * (x + y) + q - p) / (2 * s * (y - x)) by field_simp; ring]
    generalize (s * (y - x) * (x + y) + q - p) / (2 * s * (y - x)) = m
    rcases le_total m 0 with h | h
    · rw [max_eq_left ((min_le_right _ _).trans h), min_eq_left (by linarith)]
      norm_num
    · rcases le_total m 1 with h' | h'
      · rw [min_eq_right h', max_eq_right h, min_eq_right (by linarith), max_eq_right (by linarith)]
      · rw [min_eq_left h', min_eq_right (by linarith), max_eq_left (by linarith : 1 - m ≤ 0)]
        norm_num
  have hbest (hp : 0 ≤ p) (hq : 0 ≤ q) :
      IsPriceEquilibrium (marketShare (fun d => s * d ^ 2) x y) p q ↔
        p = max ((s * (y - x) * (x + y) + q) / 2) (s * (y - x) * (x + y) + q - 2 * s * (y - x)) ∧
        q = max ((s * (y - x) * (2 - x - y) + p) / 2)
          (s * (y - x) * (2 - x - y) + p - 2 * s * (y - x)) := by
    have hA : 0 < s * (y - x) * (x + y) + q :=
      add_pos_of_pos_of_nonneg (mul_pos hsd (by linarith)) hq
    have hB : 0 < s * (y - x) * (2 - x - y) + p :=
      add_pos_of_pos_of_nonneg (mul_pos hsd (by linarith)) hp
    rw [← best_price_iff hA hD hp, ← best_price_iff hB hD hq]
    simp only [IsPriceEquilibrium, h2]
    simp only [h1, hp, hq, true_and]
  have hsx : 0 < s * (y - x) * (x + y) := mul_pos hsd (by linarith)
  have hsx' : 0 < s * (y - x) * (2 - x - y) := mul_pos hsd (by linarith)
  constructor
  · intro h
    obtain ⟨hp', hq'⟩ := (hbest h.1 h.2.1).1 h
    rcases max_cases ((s * (y - x) * (x + y) + q) / 2)
      (s * (y - x) * (x + y) + q - 2 * s * (y - x)) with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;>
    rcases max_cases ((s * (y - x) * (2 - x - y) + p) / 2)
      (s * (y - x) * (2 - x - y) + p - 2 * s * (y - x)) with ⟨e3, e4⟩ | ⟨e3, e4⟩ <;>
    rw [e1] at hp' <;> rw [e3] at hq'
    · exact ⟨by linear_combination (4 / 3 : ℝ) * hp' + (2 / 3 : ℝ) * hq',
        by linear_combination (2 / 3 : ℝ) * hp' + (4 / 3 : ℝ) * hq'⟩
    all_goals exfalso; nlinarith
  · rintro ⟨rfl, rfl⟩
    have hp : 0 < s * (y - x) * (2 + x + y) / 3 := by
      have := mul_pos hsd (show 0 < 2 + x + y by linarith)
      linarith
    have hq : 0 < s * (y - x) * (4 - x - y) / 3 := by
      have := mul_pos hsd (show 0 < 4 - x - y by linarith)
      linarith
    refine (hbest hp.le hq.le).2 ⟨?_, ?_⟩
    · rw [max_eq_left (by nlinarith)]
      ring
    · rw [max_eq_left (by nlinarith)]
      ring

/-! ### The choice of the places -/

/-- The profit of the first seller at the places `x` and `y` for quadratic costs, if the prices are
the equilibrium. -/
@[expose]
noncomputable def placeProfit (s x y : ℝ) : ℝ :=
  if x ≤ y then s * (y - x) * (2 + x + y) ^ 2 / 18 else s * (x - y) * (4 - x - y) ^ 2 / 18

/-- For quadratic costs, there is exactly one equilibrium of the prices for all places on the
line. -/
theorem existsUnique_isPriceEquilibrium_quadratic {s x y : ℝ} (hs : 0 < s)
    (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    ∃! P : ℝ × ℝ, IsPriceEquilibrium (marketShare (fun d => s * d ^ 2) x y) P.1 P.2 := by
  rcases lt_trichotomy x y with h | rfl | h
  · simp only [isPriceEquilibrium_quadratic_iff hs hx.1 h hy.2, ← Prod.ext_iff (y := (_, _))]
    exact existsUnique_eq
  · simp only [isPriceEquilibrium_self_iff]
    exact ⟨(0, 0), ⟨rfl, rfl⟩, fun P hP => Prod.ext hP.1 hP.2⟩
  · have : marketShare (fun d => s * d ^ 2) x y =
        marketShare (fun d => s * d ^ 2) (1 - x) (1 - y) :=
      funext₂ fun p q => (marketShare_one_sub _ x y p q).symm
    have key := isPriceEquilibrium_quadratic_iff hs (by linarith [hx.2] : 0 ≤ 1 - x)
      (by linarith : 1 - x < 1 - y) (by linarith [hy.1])
    simp only [this, key, ← Prod.ext_iff (y := (_, _))]
    exact existsUnique_eq

/-- The profits of both sellers if the prices are the equilibrium. -/
theorem IsPriceEquilibrium.profit_eq {s x y p q : ℝ} (hs : 0 < s) (hx : x ∈ Icc (0 : ℝ) 1)
    (hy : y ∈ Icc (0 : ℝ) 1)
    (h : IsPriceEquilibrium (marketShare (fun d => s * d ^ 2) x y) p q) :
    p * marketShare (fun d => s * d ^ 2) x y p q = placeProfit s x y ∧
      q * (1 - marketShare (fun d => s * d ^ 2) x y p q) = placeProfit s y x := by
  -- First let the first seller be on the left.
  have key {x y p q : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) (hxy : x < y)
      (h : IsPriceEquilibrium (marketShare (fun d => s * d ^ 2) x y) p q) :
      p * marketShare (fun d => s * d ^ 2) x y p q = s * (y - x) * (2 + x + y) ^ 2 / 18 ∧
        q * (1 - marketShare (fun d => s * d ^ 2) x y p q) =
          s * (y - x) * (4 - x - y) ^ 2 / 18 := by
    obtain ⟨rfl, rfl⟩ := (isPriceEquilibrium_quadratic_iff hs hx.1 hxy hy.2 p q).1 h
    have hd : y - x ≠ 0 := by linarith
    have hm : marketShare (fun d => s * d ^ 2) x y (s * (y - x) * (2 + x + y) / 3)
        (s * (y - x) * (4 - x - y) / 3) = (2 + x + y) / 6 := by
      rw [marketShare_quadratic hs hxy, show (s * (y ^ 2 - x ^ 2) + s * (y - x) * (4 - x - y) / 3 -
        s * (y - x) * (2 + x + y) / 3) / (2 * s * (y - x)) = (2 + x + y) / 6 by field_simp; ring,
        min_eq_right (by linarith [hx.2, hy.2]), max_eq_right (by linarith [hx.1, hy.1])]
    rw [hm]
    constructor <;> ring
  rcases lt_trichotomy x y with hxy | rfl | hxy
  · rw [placeProfit, placeProfit, ite_eq_left hxy.le, ite_eq_right (not_le.2 hxy)]
    refine (key hx hy hxy h).imp id fun h => h.trans (by ring)
  · obtain ⟨rfl, rfl⟩ := (isPriceEquilibrium_self_iff _ x p q).1 h
    simp [placeProfit]
  · rw [placeProfit, placeProfit, ite_eq_right (not_le.2 hxy), ite_eq_left hxy.le]
    have he := marketShare_one_sub (fun d => s * d ^ 2) x y
    have h' : IsPriceEquilibrium (marketShare (fun d => s * d ^ 2) (1 - x) (1 - y)) p q := by
      rwa [funext₂ he]
    have := key ⟨by linarith [hx.2], by linarith [hx.1]⟩ ⟨by linarith [hy.2], by linarith [hy.1]⟩
      (by linarith) h'
    rw [he] at this
    exact ⟨this.1.trans (by ring), this.2.trans (by ring)⟩

/-- For the profits `placeProfit`, no seller gains by another place if and only if the places are
the two ends of the line. -/
theorem places_are_ends_iff {s x y : ℝ} (hs : 0 < s) (hx : x ∈ Icc (0 : ℝ) 1)
    (hy : y ∈ Icc (0 : ℝ) 1) :
    ((∀ x' ∈ Icc (0 : ℝ) 1, placeProfit s x' y ≤ placeProfit s x y) ∧
      ∀ y' ∈ Icc (0 : ℝ) 1, placeProfit s y' x ≤ placeProfit s y x) ↔
        x = 0 ∧ y = 1 ∨ x = 1 ∧ y = 0 := by
  -- A seller on the left gains by a step to the left. On the right, it is the other way round.
  have hleft {a b c : ℝ} (ha : 0 ≤ a) (hab : a < b) (hbc : b ≤ c) (hc : c ≤ 1) :
      placeProfit s b c < placeProfit s a c := by
    rw [placeProfit, placeProfit, ite_eq_left hbc, ite_eq_left (hab.le.trans hbc)]
    have : (c - b) * (2 + b + c) ^ 2 < (c - a) * (2 + a + c) ^ 2 := by
      nlinarith [mul_pos (sub_pos.2 hab) (show 0 < 4 + 3 * a - c by linarith),
        mul_nonneg ha (sub_nonneg.2 hbc), mul_pos (sub_pos.2 hab) (show 0 < 2 + a + c by linarith),
        mul_nonneg (sub_nonneg.2 hab.le) ha, mul_nonneg (sub_nonneg.2 hab.le) (sub_nonneg.2 hbc),
        mul_nonneg (mul_nonneg (sub_nonneg.2 hab.le) ha) ha,
        mul_nonneg (mul_nonneg (sub_nonneg.2 hab.le) (ha.trans hab.le)) (sub_nonneg.2 hbc)]
    nlinarith [mul_lt_mul_of_pos_left this hs]
  have hsymm (a b : ℝ) : placeProfit s (1 - a) (1 - b) = placeProfit s a b := by
    rcases lt_trichotomy a b with h | rfl | h
    · rw [placeProfit, placeProfit, ite_eq_left h.le, ite_eq_right (by linarith)]
      ring
    · simp [placeProfit]
    · rw [placeProfit, placeProfit, ite_eq_right (not_le.2 h), ite_eq_left (by linarith)]
      ring
  have hright {a b c : ℝ} (ha : a ≤ 1) (hab : b < a) (hbc : c ≤ b) (hc : 0 ≤ c) :
      placeProfit s b c < placeProfit s a c := by
    rw [← hsymm b c, ← hsymm a c]
    exact hleft (by linarith) (by linarith) (by linarith) (by linarith)
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  constructor
  · rintro ⟨hx', hy'⟩
    rcases le_total x y with hxy | hxy
    · have hx0 : x = 0 := by
        by_contra hne
        exact (hx' 0 h0).not_gt (hleft le_rfl (hx.1.lt_of_ne' hne) hxy hy.2)
      have hy1 : y = 1 := by
        by_contra hne
        exact (hy' 1 h1).not_gt (hright le_rfl (hy.2.lt_of_ne hne) hxy hx.1)
      exact Or.inl ⟨hx0, hy1⟩
    · have hx1 : x = 1 := by
        by_contra hne
        exact (hx' 1 h1).not_gt (hright le_rfl (hx.2.lt_of_ne hne) hxy hy.1)
      have hy0 : y = 0 := by
        by_contra hne
        exact (hy' 0 h0).not_gt (hleft le_rfl (hy.1.lt_of_ne' hne) hxy hx.2)
      exact Or.inr ⟨hx1, hy0⟩
  · have hends0 (a : ℝ) (ha : a ∈ Icc (0 : ℝ) 1) : placeProfit s a 0 ≤ placeProfit s 1 0 := by
      rcases ha.2.lt_or_eq with h | rfl
      · exact (hright le_rfl h ha.1 le_rfl).le
      · exact le_rfl
    have hends1 (a : ℝ) (ha : a ∈ Icc (0 : ℝ) 1) : placeProfit s a 1 ≤ placeProfit s 0 1 := by
      rcases ha.1.lt_or_eq with h | rfl
      · exact (hleft le_rfl h ha.2 le_rfl).le
      · exact le_rfl
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨hends1, hends0⟩
    · exact ⟨hends0, hends1⟩

/-- **The sellers go to the ends of the line.** The sellers first choose places in `[0, 1]`. Then
they choose the prices. Let `p x y` and `q x y` be the equilibrium of the prices for the places `x`
and `y`. The costs are quadratic in the distance. Then no seller gains by another place if and only
if the places are the two ends of the line.

Reference: Gabszewicz and Thisse, *Location*, in *Handbook of Game Theory* 1 (1992), §2.2.2
(d'Aspremont, Gabszewicz and Thisse). -/
theorem places_with_prices_are_ends_iff {s x y : ℝ} (hs : 0 < s) (hx : x ∈ Icc (0 : ℝ) 1)
    (hy : y ∈ Icc (0 : ℝ) 1) {p q : ℝ → ℝ → ℝ}
    (h : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
      IsPriceEquilibrium (marketShare (fun d => s * d ^ 2) x y) (p x y) (q x y)) :
    ((∀ x' ∈ Icc (0 : ℝ) 1,
        p x' y * marketShare (fun d => s * d ^ 2) x' y (p x' y) (q x' y) ≤
          p x y * marketShare (fun d => s * d ^ 2) x y (p x y) (q x y)) ∧
      ∀ y' ∈ Icc (0 : ℝ) 1,
        q x y' * (1 - marketShare (fun d => s * d ^ 2) x y' (p x y') (q x y')) ≤
          q x y * (1 - marketShare (fun d => s * d ^ 2) x y (p x y) (q x y))) ↔
        x = 0 ∧ y = 1 ∨ x = 1 ∧ y = 0 := by
  rw [← places_are_ends_iff hs hx hy, ((h x hx y hy).profit_eq hs hx hy).1,
    ((h x hx y hy).profit_eq hs hx hy).2]
  refine and_congr (forall₂_congr fun x' hx' => ?_) (forall₂_congr fun y' hy' => ?_)
  · rw [((h x' hx' y hy).profit_eq hs hx' hy).1]
  · rw [((h x hx y' hy').profit_eq hs hx hy').2]

end

end GameTheoryLib
