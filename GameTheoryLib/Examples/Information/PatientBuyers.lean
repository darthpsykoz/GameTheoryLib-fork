module

public import GameTheoryLib.Examples.Information.UniformAuction
public import GameTheoryLib.Information.Trade.FixedPrice
public import GameTheoryLib.Information.Trade.RepeatedOffers

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Patient buyers wait for a lower price

The value of the buyer is uniform on `[0, 1]`. A seller with one fixed price gets at most `1 / 4`,
and no other fixed offer is better (`integral_payment_le_quarter`).

Now let the seller name a new price at each date, and let `δ < 1` be the discount factor. For
`s = √(1 - δ)`, there is a simple equilibrium (`isStationaryEquilibrium`):

- A buyer with the value `v` accepts each price up to `s * v`.
- If all higher values are excluded, then the seller names the price `s / (1 + s) * w`.
- The profit is `s / (2 * (1 + s))`.

If the time between two offers is short, then `δ` is close to `1`. In the limit, the first price and
the profit are zero (`tendsto_firstPrice`, `tendsto_profit`), and the mean gain of both players is
as large as possible (`tendsto_gain`). This is the conjecture of Coase for this equilibrium. A
seller who can change the price loses all power.

## References

* `[ACD02]`, §4.1, the linear example of Stokey, and of Sobel and Takahashi
-/

namespace GameTheoryLib.Examples.PatientBuyers

public section

open Filter MeasureTheory Set UniformAuction
open scoped Topology

/-! ### Fixed offers -/

private theorem uniform_real_Ioc {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    uniform.real (Ioc x y) = y - x := by
  have h₁ : Ioc x y ∩ Icc 0 1 = Ioc x y :=
    inter_eq_left.2 fun t ht => ⟨hx.trans ht.1.le, ht.2.trans hy⟩
  rw [uniform, measureReal_restrict_apply measurableSet_Ioc, h₁, measureReal_def, Real.volume_Ioc,
    ENNReal.toReal_ofReal (sub_nonneg.2 hxy)]

private theorem uniform_real_Ici {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    uniform.real (Ici t) = 1 - t := by
  have h₁ : Ici t ∩ Icc 0 1 = Icc t 1 := by
    ext z
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, ht.1.trans h.1, h.2⟩⟩
  rw [uniform, measureReal_restrict_apply measurableSet_Ici, h₁, measureReal_def, Real.volume_Icc,
    ENNReal.toReal_ofReal (sub_nonneg.2 ht.2)]

/-- The price `1 / 2` gives the profit `1 / 4`. -/
theorem profit_half : 1 / 2 * uniform.real (Ici (1 / 2)) = 1 / 4 := by
  rw [uniform_real_Ici ⟨by norm_num, by norm_num⟩]
  norm_num

/-- No offer that the seller fixes in advance gives more than `1 / 4`. -/
theorem integral_payment_le_quarter {p x : ℝ → ℝ} (h : IsPossibleOffer 0 1 p x) :
    ∫ v, x v ∂uniform ≤ 1 / 4 := by
  refine h.integral_le (ν := uniform) le_rfl (ae_restrict_mem measurableSet_Icc) fun t ht => ?_
  rw [uniform_real_Ici ht]
  linarith [sq_nonneg (t - 1 / 2)]

/-! ### The equilibrium with new offers -/

/-- The highest price that a buyer with the value `v` accepts. -/
@[expose]
def accept (s v : ℝ) : ℝ :=
  s * v

/-- The next price if the value is at most `w`. -/
@[expose]
noncomputable def price (s w : ℝ) : ℝ :=
  s / (1 + s) * w

/-- The discounted profit if the value is at most `w`. -/
@[expose]
noncomputable def profit (s w : ℝ) : ℝ :=
  s / (2 * (1 + s)) * w ^ 2

variable {s : ℝ}

private theorem nextState_eq (hs : 0 < s) {w p : ℝ} (hw : 0 ≤ w) :
    nextState (accept s) w p = min w (max 0 (p / s)) := by
  refine le_antisymm (csSup_le ⟨0, mem_insert _ _⟩ ?_) ?_
  · rintro v (rfl | hv)
    · exact le_min hw (le_max_left _ _)
    · exact le_min hv.1.2 (((le_div_iff₀' hs).2 hv.2.le).trans (le_max_right _ _))
  · refine le_of_forall_lt fun v hv => ?_
    rcases lt_or_ge v 0 with h₀ | h₀
    · exact h₀.trans_le (nextState_mem hw).1
    · obtain ⟨z, hvz, hz⟩ := exists_between hv
      have h₁ : accept s z < p := by
        have h₂ := (lt_max_iff.1 (hz.trans_le (min_le_right _ _))).resolve_left
          (h₀.trans hvz.le).not_gt
        exact (lt_div_iff₀' hs).1 h₂
      exact hvz.trans_le (le_nextState ⟨h₀.trans hvz.le, (hz.trans_le (min_le_left _ _)).le⟩ h₁)

private theorem nextState_price (hs : 0 < s) {w : ℝ} (hw : 0 ≤ w) :
    nextState (accept s) w (price s w) = w / (1 + s) := by
  have h₁ : price s w / s = w / (1 + s) := by
    unfold price
    field_simp
  rw [nextState_eq hs hw, h₁, max_eq_right (by positivity), min_eq_right]
  exact div_le_self hw (by linarith)

/-- In the equilibrium, the state shrinks by the same factor at each date. -/
theorem ownState_eq (hs : 0 < s) {w : ℝ} (hw : 0 ≤ w) (n : ℕ) :
    ownState (accept s) (price s) w n = w / (1 + s) ^ n := by
  induction n with
  | zero => simp [ownState]
  | succ n ih =>
    rw [ownState, ih, nextState_price hs (by positivity), div_div, ← pow_succ]

/-- No single price is better. -/
private theorem step_le (hs : 0 < s) {w : ℝ} (hw : w ∈ Icc (0 : ℝ) 1) (p : ℝ) :
    p * uniform.real (Ioc (nextState (accept s) w p) w) +
      (1 - s ^ 2) * profit s (nextState (accept s) w p) ≤ profit s w := by
  have hmem := nextState_mem (accept := accept s) (p := p) hw.1
  have h₁ := nextState_eq hs (p := p) hw.1
  set z := nextState (accept s) w p
  rw [uniform_real_Ioc hmem.1 hmem.2 hw.2]
  have h₂ : p * (w - z) ≤ s * z * (w - z) := by
    rcases hmem.2.eq_or_lt with h₃ | h₃
    · rw [h₃, sub_self, mul_zero, mul_zero]
    · refine mul_le_mul_of_nonneg_right ?_ (sub_nonneg.2 h₃.le)
      have h₄ : z = max 0 (p / s) := by
        rcases min_choice w (max 0 (p / s)) with h | h
        · exact absurd (h₁.trans h) h₃.ne
        · exact h₁.trans h
      rw [h₄, ← div_le_iff₀' hs]
      exact le_max_right _ _
  have h₃ : profit s w - (s * z * (w - z) + (1 - s ^ 2) * profit s z) =
      s / (2 * (1 + s)) * (w - (1 + s) * z) ^ 2 := by
    unfold profit
    field_simp
    ring
  have h₄ : 0 ≤ s / (2 * (1 + s)) * (w - (1 + s) * z) ^ 2 := by positivity
  linarith

/-- The own prices give the profit. -/
private theorem hasSum_profit (hs : 0 < s) (hs₁ : s ≤ 1) {w : ℝ} (hw : w ∈ Icc (0 : ℝ) 1) :
    HasSum (fun k => (1 - s ^ 2) ^ k * (price s (ownState (accept s) (price s) w k) *
      uniform.real (Ioc (ownState (accept s) (price s) w (k + 1))
        (ownState (accept s) (price s) w k)))) (profit s w) := by
  have hpos : 0 < 1 + s := by linarith
  have h₁ (k : ℕ) : (1 - s ^ 2) ^ k * (price s (ownState (accept s) (price s) w k) *
      uniform.real (Ioc (ownState (accept s) (price s) w (k + 1))
        (ownState (accept s) (price s) w k))) =
      s ^ 2 / (1 + s) ^ 2 * w ^ 2 * ((1 - s) / (1 + s)) ^ k := by
    have h₂ : w / (1 + s) ^ (k + 1) ≤ w / (1 + s) ^ k :=
      div_le_div_of_nonneg_left hw.1 (by positivity)
        (pow_le_pow_right₀ (by linarith) (Nat.le_succ k))
    have h₃ : w / (1 + s) ^ k ≤ 1 :=
      (div_le_self hw.1 (one_le_pow₀ (by linarith))).trans hw.2
    rw [ownState_eq hs hw.1, ownState_eq hs hw.1,
      uniform_real_Ioc (div_nonneg hw.1 (by positivity)) h₂ h₃, price]
    have h₄ : (1 - s ^ 2) = (1 - s) * (1 + s) := by ring
    rw [h₄, mul_pow, div_pow (1 - s)]
    field_simp
    ring
  simp only [h₁]
  have h₂ := (hasSum_geometric_of_lt_one (r := (1 - s) / (1 + s))
    (div_nonneg (by linarith) hpos.le) ((div_lt_one hpos).2 (by linarith))).mul_left
      (s ^ 2 / (1 + s) ^ 2 * w ^ 2)
  convert h₂ using 1
  have h₃ : 1 - (1 - s) / (1 + s) = 2 * s / (1 + s) := by
    field_simp
    ring
  rw [h₃, profit]
  field_simp

private theorem pow_le (hs : 0 < s) (hs₁ : s ≤ 1) (n : ℕ) :
    (1 - s ^ 2) ^ (n + 1) ≤ 1 - s + s * (1 - s) ^ (n + 1) := by
  induction n with
  | zero => exact le_of_eq (by ring)
  | succ n ih =>
    have h₀ : 0 ≤ 1 - s ^ 2 := by nlinarith
    have h₁ := mul_le_mul_of_nonneg_left ih h₀
    have h₂ : (1 - s) ^ (n + 1) ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    have h₃ : 0 ≤ s ^ 2 * (1 - s) * (1 - (1 - s) ^ (n + 1)) :=
      mul_nonneg (mul_nonneg (sq_nonneg s) (by linarith)) (by linarith)
    rw [pow_succ' (1 - s ^ 2)]
    refine h₁.trans (sub_nonneg.1 (h₃.trans_eq ?_))
    ring

/-- What the buyer gets if the state is `z` and the buyer takes the price after `n` more dates. -/
private theorem later_eq (hs : 0 < s) {z : ℝ} (hz : 0 ≤ z) (v : ℝ) (n : ℕ) :
    (1 - s ^ 2) ^ (n + 1) * (v - price s (ownState (accept s) (price s) z n)) =
      (1 - s ^ 2) ^ (n + 1) * v - s * z * (1 - s) ^ (n + 1) := by
  have h₁ : (1 - s ^ 2) = (1 - s) * (1 + s) := by ring
  rw [ownState_eq hs hz, price, h₁, mul_pow]
  field_simp
  ring

/-- **A simple equilibrium.** The price falls by the same factor at each date.

Reference: Ausubel, Cramton & Deneckere (2002), §4.1, the equations (12)–(17), which refer to
Stokey (1981) and to Gul, Sonnenschein and Wilson (1986). -/
theorem isStationaryEquilibrium_sq (hs : 0 < s) (hs₁ : s ≤ 1) :
    IsStationaryEquilibrium uniform 1 (1 - s ^ 2) (accept s) (price s) (profit s) where
  seller_le w hw q n := by
    refine sum_le_of_forall_nextState (b := 1) (by nlinarith) (fun w _ => ?_)
      (fun w hw p => step_le hs hw p) hw q n
    unfold profit
    positivity
  seller_eq w hw := hasSum_profit hs hs₁ hw
  buyer_accept w hw v hv p hp := by
    have hp' : p ≤ s * v := hp
    have hsv : s * v ≤ v := mul_le_of_le_one_left hv.1 hs₁
    refine ⟨by linarith, fun n => ?_⟩
    have hz := nextState_mem (accept := accept s) (p := p) hw.1
    rw [later_eq hs hz.1]
    have h₁ : p ≤ s * nextState (accept s) w p := by
      rw [nextState_eq hs hw.1, ← div_le_iff₀' hs]
      exact le_min (((div_le_iff₀' hs).2 hp').trans hv.2) (le_max_right _ _)
    have h₂ : nextState (accept s) w p ≤ v := by
      rw [nextState_eq hs hw.1]
      exact (min_le_right _ _).trans (max_le hv.1 ((div_le_iff₀' hs).2 hp'))
    have hr₀ : 0 ≤ (1 - s) ^ (n + 1) := pow_nonneg (by linarith) _
    have hr₁ : (1 - s) ^ (n + 1) ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    have h₃ := mul_le_mul_of_nonneg_right (pow_le hs hs₁ n) hv.1
    have h₄ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₂ hs.le)
      (sub_nonneg.2 hr₁)
    linarith
  buyer_wait w hw v hv p hp := by
    refine .inr ⟨0, ?_⟩
    have hz := nextState_mem (accept := accept s) (p := p) hw.1
    rw [later_eq hs hz.1]
    have h₁ : v ≤ nextState (accept s) w p := le_nextState hv hp
    have hp₀ : 0 < p := (mul_nonneg hs.le hv.1).trans_lt hp
    have h₂ : s * nextState (accept s) w p ≤ p := by
      rw [nextState_eq hs hw.1, ← le_div_iff₀' hs]
      exact (min_le_right _ _).trans (max_le (div_nonneg hp₀.le hs.le) le_rfl)
    have h₃ := mul_le_mul_of_nonneg_left h₁ (sq_nonneg s)
    have h₄ : (1 - s ^ 2) ^ (0 + 1) * v - s * nextState (accept s) w p * (1 - s) ^ (0 + 1) -
        (v - p) = (p - s * nextState (accept s) w p) +
          (s ^ 2 * nextState (accept s) w p - s ^ 2 * v) := by
      ring
    linarith

/-- The equilibrium for each discount factor below `1`. -/
theorem isStationaryEquilibrium {δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ₁ : δ < 1) :
    IsStationaryEquilibrium uniform 1 δ (accept √(1 - δ)) (price √(1 - δ)) (profit √(1 - δ)) := by
  have h₁ := isStationaryEquilibrium_sq (s := √(1 - δ)) (Real.sqrt_pos.2 (by linarith))
    (Real.sqrt_le_one.2 (by linarith))
  rwa [Real.sq_sqrt (by linarith), sub_sub_cancel] at h₁

/-! ### Very patient players -/

/-- A seller who can change the price gets less than a seller with the best fixed price. -/
theorem profit_lt_quarter (hs : 0 < s) (hs₁ : s < 1) : profit s 1 < 1 / 4 := by
  rw [profit, one_pow, mul_one, div_lt_div_iff₀ (by linarith) (by norm_num)]
  linarith

private theorem integral_Ioc_uniform {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    ∫ v in Ioc x y, v ∂uniform = (y ^ 2 - x ^ 2) / 2 := by
  have h₁ : Ioc x y ∩ Icc 0 1 = Ioc x y :=
    inter_eq_left.2 fun t ht => ⟨hx.trans ht.1.le, ht.2.trans hy⟩
  rw [uniform, Measure.restrict_restrict measurableSet_Ioc, h₁,
    ← intervalIntegral.integral_of_le hxy, integral_id]

/-- The discounted mean gain of both players. At each date, the good goes to the values between the
new and the old state. -/
theorem hasSum_gain (hs : 0 < s) (hs₁ : s ≤ 1) :
    HasSum (fun k => (1 - s ^ 2) ^ k * ∫ v in Ioc (ownState (accept s) (price s) 1 (k + 1))
      (ownState (accept s) (price s) 1 k), v ∂uniform) ((2 + s) / (4 * (1 + s))) := by
  have hpos : 0 < 1 + s := by linarith
  have h₁ (k : ℕ) : (1 - s ^ 2) ^ k * ∫ v in Ioc (ownState (accept s) (price s) 1 (k + 1))
      (ownState (accept s) (price s) 1 k), v ∂uniform =
      s * (2 + s) / (2 * (1 + s) ^ 2) * ((1 - s) / (1 + s)) ^ k := by
    have h₂ : 1 / (1 + s) ^ (k + 1) ≤ 1 / (1 + s) ^ k :=
      div_le_div_of_nonneg_left zero_le_one (by positivity)
        (pow_le_pow_right₀ (by linarith) (Nat.le_succ k))
    have h₃ : 1 / (1 + s) ^ k ≤ 1 := div_le_self zero_le_one (one_le_pow₀ (by linarith))
    rw [ownState_eq hs zero_le_one, ownState_eq hs zero_le_one,
      integral_Ioc_uniform (by positivity) h₂ h₃]
    have h₄ : (1 - s ^ 2) = (1 - s) * (1 + s) := by ring
    rw [h₄, mul_pow, div_pow (1 - s)]
    field_simp
    ring
  simp only [h₁]
  have h₂ := (hasSum_geometric_of_lt_one (r := (1 - s) / (1 + s))
    (div_nonneg (by linarith) hpos.le) ((div_lt_one hpos).2 (by linarith))).mul_left
      (s * (2 + s) / (2 * (1 + s) ^ 2))
  convert h₂ using 1
  have h₃ : 1 - (1 - s) / (1 + s) = 2 * s / (1 + s) := by
    field_simp
    ring
  rw [h₃]
  field_simp
  ring

/-- The largest possible mean gain is `1 / 2`. -/
theorem integral_value : ∫ v, v ∂uniform = 1 / 2 := by
  rw [uniform, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    integral_id]
  norm_num

private theorem tendsto_of_continuousAt {g : ℝ → ℝ} (hg : ContinuousAt g 0) :
    Tendsto (fun δ : ℝ => g √(1 - δ)) (𝓝 1) (𝓝 (g 0)) := by
  have h₁ : Tendsto (fun δ : ℝ => √(1 - δ)) (𝓝 1) (𝓝 √(1 - 1)) :=
    Continuous.tendsto (by fun_prop) 1
  rw [sub_self, Real.sqrt_zero] at h₁
  exact hg.tendsto.comp h₁

/-- **The first price goes to zero** if the players become very patient.

Reference: Ausubel, Cramton & Deneckere (2002), §4.1, the Coase conjecture for this example. -/
theorem tendsto_firstPrice : Tendsto (fun δ : ℝ => price √(1 - δ) 1) (𝓝 1) (𝓝 0) := by
  have h₁ := tendsto_of_continuousAt (g := fun s => price s 1) (by
    unfold price
    exact (continuousAt_id.div (by fun_prop) (by norm_num)).mul continuousAt_const)
  simpa [price] using h₁

/-- **The profit goes to zero** if the players become very patient. -/
theorem tendsto_profit : Tendsto (fun δ : ℝ => profit √(1 - δ) 1) (𝓝 1) (𝓝 0) := by
  have h₁ := tendsto_of_continuousAt (g := fun s => profit s 1) (by
    unfold profit
    exact (continuousAt_id.div (by fun_prop) (by norm_num)).mul continuousAt_const)
  simpa [profit] using h₁

/-- **Nothing is lost in the limit.** The discounted mean gain of both players goes to the largest
possible gain. -/
theorem tendsto_gain :
    Tendsto (fun δ : ℝ => ∑' k, δ ^ k *
      ∫ v in Ioc (ownState (accept √(1 - δ)) (price √(1 - δ)) 1 (k + 1))
        (ownState (accept √(1 - δ)) (price √(1 - δ)) 1 k), v ∂uniform)
      (𝓝[<] 1) (𝓝 (∫ v, v ∂uniform)) := by
  have h₁ := (tendsto_of_continuousAt (g := fun s => (2 + s) / (4 * (1 + s)))
    (ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num))).mono_left
      (nhdsWithin_le_nhds (s := Iio 1))
  have h₂ : (2 + (0 : ℝ)) / (4 * (1 + 0)) = ∫ v, v ∂uniform := by
    rw [integral_value]
    norm_num
  rw [h₂] at h₁
  refine h₁.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one (α := ℝ))] with δ hδ
  have h₃ := hasSum_gain (s := √(1 - δ)) (Real.sqrt_pos.2 (by linarith [hδ.2]))
    (Real.sqrt_le_one.2 (by linarith [hδ.1]))
  rw [Real.sq_sqrt (by linarith [hδ.2]), sub_sub_cancel] at h₃
  exact h₃.tsum_eq.symm

end

end GameTheoryLib.Examples.PatientBuyers
