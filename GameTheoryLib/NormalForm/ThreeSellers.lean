module

public import GameTheoryLib.NormalForm.PlacesOnLineMixed
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import GameTheoryLib.MathlibExtras.ProductMeasure
import GameTheoryLib.NormalForm.PlacesOnLine
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Three sellers with random places

Three sellers choose places on the line `[0, 1]`, and each customer goes to the nearest seller. No
places are stable. But there is a simple equilibrium with random places: each seller takes a random
place in the middle half `[1 / 4, 3 / 4]`, and all places there have the same probability
(`isNashEquilibrium_three_middleHalf`).

Against two sellers who do this, a seller gets on average `1 / 3` of the customers at each place in
the middle half (`integral_share_middleHalf`), and less at all other places
(`integral_share_middleHalf_lt`).

Reference: Gabszewicz and Thisse, *Location*, in *Handbook of Game Theory* 1 (1992), §4.1, who
report the result of Shaked (1982).
-/

namespace GameTheoryLib

open Function MathlibExtras MeasureTheory Set

/-! ### The share for two other sellers -/

section Share

variable {a u v : ℝ}

private theorem share_eq (ha : a ∈ Icc (0 : ℝ) 1) (hu : u ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1)
    (hua : u ≠ a) (hva : v ≠ a) {l r : ℝ}
    (hl : (l = a ∧ a < u ∧ a < v) ∨ (l = (a - u) / 2 ∧ u < a ∧ (a < v ∨ v ≤ u)) ∨
      (l = (a - v) / 2 ∧ v < a ∧ (a < u ∨ u ≤ v)))
    (hr : (r = 1 - a ∧ u < a ∧ v < a) ∨ (r = (u - a) / 2 ∧ a < u ∧ (v < a ∨ u ≤ v)) ∨
      (r = (v - a) / 2 ∧ a < v ∧ (u < a ∨ v ≤ u))) :
    nearestShare ![a, u, v] 0 = l + r := by
  have hx : ∀ j, ![a, u, v] j ∈ Icc (0 : ℝ) 1 := by
    intro j
    fin_cases j <;> assumption
  rw [nearestShare_of_alone (by
    intro j hj
    fin_cases j
    · rfl
    · exact absurd hj hua
    · exact absurd hj hva)]
  congr 1
  · refine le_antisymm ((leftMarket_le_iff hx 0 l).2 ?_) ((le_leftMarket_iff hx 0 l).2 ?_)
    · rcases hl with ⟨rfl, h⟩ | ⟨rfl, h, _⟩ | ⟨rfl, h, _⟩
      · exact Or.inl le_rfl
      · exact Or.inr ⟨1, h, le_rfl⟩
      · exact Or.inr ⟨2, h, le_rfl⟩
    · have hu₀ := hu.1
      have hv₀ := hv.1
      have ha₀ := ha.1
      constructor
      · change l ≤ a
        rcases hl with ⟨rfl, h⟩ | ⟨rfl, h, _⟩ | ⟨rfl, h, _⟩ <;> linarith
      · intro j hj
        fin_cases j
        · exact absurd hj (lt_irrefl _)
        · change u < a at hj
          change l ≤ (a - u) / 2
          rcases hl with ⟨rfl, h, _⟩ | ⟨rfl, h, _⟩ | ⟨rfl, h, h' | h'⟩ <;> linarith
        · change v < a at hj
          change l ≤ (a - v) / 2
          rcases hl with ⟨rfl, _, h⟩ | ⟨rfl, h, h' | h'⟩ | ⟨rfl, h, _⟩ <;> linarith
  · refine le_antisymm ((rightMarket_le_iff hx 0 r).2 ?_) ((le_rightMarket_iff hx 0 r).2 ?_)
    · rcases hr with ⟨rfl, h⟩ | ⟨rfl, h, _⟩ | ⟨rfl, h, _⟩
      · exact Or.inl le_rfl
      · exact Or.inr ⟨1, h, le_rfl⟩
      · exact Or.inr ⟨2, h, le_rfl⟩
    · have hu₀ := hu.2
      have hv₀ := hv.2
      have ha₀ := ha.2
      constructor
      · change r ≤ 1 - a
        rcases hr with ⟨rfl, h⟩ | ⟨rfl, h, _⟩ | ⟨rfl, h, _⟩ <;> linarith
      · intro j hj
        fin_cases j
        · exact absurd hj (lt_irrefl _)
        · change a < u at hj
          change r ≤ (u - a) / 2
          rcases hr with ⟨rfl, h, _⟩ | ⟨rfl, h, _⟩ | ⟨rfl, h, h' | h'⟩ <;> linarith
        · change a < v at hj
          change r ≤ (v - a) / 2
          rcases hr with ⟨rfl, _, h⟩ | ⟨rfl, h, h' | h'⟩ | ⟨rfl, h, _⟩ <;> linarith

variable (ha : a ∈ Icc (0 : ℝ) 1) (hu : u ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1)
include ha hu hv

private theorem share_left (hvu : v < u) (h : u < a) :
    nearestShare ![a, u, v] 0 = 1 - a / 2 - u / 2 := by
  rw [share_eq ha hu hv h.ne (by linarith) (Or.inr (Or.inl ⟨rfl, h, Or.inr hvu.le⟩))
    (Or.inl ⟨rfl, h, by linarith⟩)]
  ring

private theorem share_left' (huv : u < v) (h : v < a) :
    nearestShare ![a, u, v] 0 = 1 - a / 2 - v / 2 := by
  rw [share_eq ha hu hv (by linarith) h.ne (Or.inr (Or.inr ⟨rfl, h, Or.inr huv.le⟩))
    (Or.inl ⟨rfl, by linarith, h⟩)]
  ring

private theorem share_between (h : u < a) (h' : a < v) :
    nearestShare ![a, u, v] 0 = v / 2 - u / 2 := by
  rw [share_eq ha hu hv h.ne h'.ne' (Or.inr (Or.inl ⟨rfl, h, Or.inl h'⟩))
    (Or.inr (Or.inr ⟨rfl, h', Or.inl h⟩))]
  ring

private theorem share_between' (h : v < a) (h' : a < u) :
    nearestShare ![a, u, v] 0 = u / 2 - v / 2 := by
  rw [share_eq ha hu hv h'.ne' h.ne (Or.inr (Or.inr ⟨rfl, h, Or.inl h'⟩))
    (Or.inr (Or.inl ⟨rfl, h', Or.inl h⟩))]
  ring

private theorem share_right (h : a < v) (h' : v < u) :
    nearestShare ![a, u, v] 0 = a / 2 + v / 2 := by
  rw [share_eq ha hu hv (by linarith) h.ne' (Or.inl ⟨rfl, by linarith, h⟩)
    (Or.inr (Or.inr ⟨rfl, h, Or.inr h'.le⟩))]
  ring

private theorem share_right' (h : a < u) (h' : u < v) :
    nearestShare ![a, u, v] 0 = a / 2 + u / 2 := by
  rw [share_eq ha hu hv h.ne' (by linarith) (Or.inl ⟨rfl, h, by linarith⟩)
    (Or.inr (Or.inl ⟨rfl, h, Or.inr h'.le⟩))]
  ring

end Share

/-! ### Integrals of quadratic pieces -/

/-- A function that is a quadratic polynomial inside of an interval. -/
private theorem piece {f : ℝ → ℝ} {p q : ℝ} (hpq : p ≤ q) (m n k : ℝ)
    (h : ∀ t ∈ Ioo p q, f t = m + n * t + k * t ^ 2) : IntervalIntegrable f volume p q ∧
      ∫ t in p..q, f t = m * (q - p) + n * ((q ^ 2 - p ^ 2) / 2) + k * ((q ^ 3 - p ^ 3) / 3) := by
  have hae : ∀ᵐ t ∂volume.restrict (Ioc p q), m + n * t + k * t ^ 2 = f t := by
    rw [← restrict_Ioo_eq_restrict_Ioc]
    exact (ae_restrict_iff' measurableSet_Ioo).2 (.of_forall fun t ht => (h t ht).symm)
  have hc : IntervalIntegrable (fun t : ℝ => m + n * t + k * t ^ 2) volume p q :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  refine ⟨hc.congr_ae (by rwa [uIoc_of_le hpq]), ?_⟩
  rw [intervalIntegral.integral_of_le hpq, ← integral_congr_ae hae,
    ← intervalIntegral.integral_of_le hpq, intervalIntegral.integral_add
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_add
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
  have h₁ : ∫ t in p..q, n * t = n * ((q ^ 2 - p ^ 2) / 2) := by
    rw [intervalIntegral.integral_const_mul, integral_id]
  have h₂ : ∫ t in p..q, k * t ^ 2 = k * ((q ^ 3 - p ^ 3) / 3) := by
    rw [intervalIntegral.integral_const_mul, integral_pow]
    norm_num
  rw [h₁, h₂, intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- The average share at `a` if the places of the others are `u` and random. -/
private noncomputable def inner (a u : ℝ) : ℝ :=
  2 * ∫ v in (1 / 4 : ℝ)..3 / 4, nearestShare ![a, u, v] 0

private theorem mem_unit {t p q : ℝ} (hp : 1 / 4 ≤ p) (hq : q ≤ 3 / 4) (ht : t ∈ Ioo p q) :
    t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩

section Inner

variable {a u : ℝ}

private theorem inner_left (h₁ : 1 / 4 < u) (h₂ : u < a) (h₃ : a ≤ 3 / 4) :
    inner a u = 2 * (-7 / 64 + 9 * a / 8 - a ^ 2) + 2 * (-1 / 4 + a / 2) * u + -1 / 2 * u ^ 2 := by
  have ha : a ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hu : u ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  obtain ⟨i₁, e₁⟩ := piece (f := fun v => nearestShare ![a, u, v] 0) h₁.le (1 - a / 2 - u / 2) 0 0
    fun t ht => by
      rw [share_left ha hu (mem_unit le_rfl (by linarith) ht) ht.2 h₂]
      ring
  obtain ⟨i₂, e₂⟩ := piece (f := fun v => nearestShare ![a, u, v] 0) h₂.le (1 - a / 2) (-1 / 2) 0
    fun t ht => by
      rw [share_left' ha hu (mem_unit h₁.le h₃ ht) ht.1 ht.2]
      ring
  obtain ⟨i₃, e₃⟩ := piece (f := fun v => nearestShare ![a, u, v] 0) h₃ (-u / 2) (1 / 2) 0
    fun t ht => by
      rw [share_between ha hu (mem_unit (by linarith) le_rfl ht) h₂ ht.1]
      ring
  rw [inner, ← intervalIntegral.integral_add_adjacent_intervals (i₁.trans i₂) i₃,
    ← intervalIntegral.integral_add_adjacent_intervals i₁ i₂, e₁, e₂, e₃]
  ring

private theorem inner_right (h₁ : 1 / 4 ≤ a) (h₂ : a < u) (h₃ : u < 3 / 4) :
    inner a u = 2 * (1 / 64 + 3 * a / 8 - a ^ 2) + 2 * (1 / 4 + a / 2) * u + -1 / 2 * u ^ 2 := by
  have ha : a ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hu : u ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  obtain ⟨i₁, e₁⟩ := piece (f := fun v => nearestShare ![a, u, v] 0) h₁ (u / 2) (-1 / 2) 0
    fun t ht => by
      rw [share_between' ha hu (mem_unit le_rfl (by linarith) ht) ht.2 h₂]
      ring
  obtain ⟨i₂, e₂⟩ := piece (f := fun v => nearestShare ![a, u, v] 0) h₂.le (a / 2) (1 / 2) 0
    fun t ht => by
      rw [share_right ha hu (mem_unit h₁ h₃.le ht) ht.1 ht.2]
      ring
  obtain ⟨i₃, e₃⟩ := piece (f := fun v => nearestShare ![a, u, v] 0) h₃.le (a / 2 + u / 2) 0 0
    fun t ht => by
      rw [share_right' ha hu (mem_unit (by linarith) le_rfl ht) h₂ ht.1]
      ring
  rw [inner, ← intervalIntegral.integral_add_adjacent_intervals (i₁.trans i₂) i₃,
    ← intervalIntegral.integral_add_adjacent_intervals i₁ i₂, e₁, e₂, e₃]
  ring

private theorem inner_low (h₀ : 0 ≤ a) (h₁ : a < 1 / 4) (h₂ : 1 / 4 < u) (h₃ : u < 3 / 4) :
    inner a u = 2 * (a / 4 - 1 / 64) + 3 / 4 * u + -1 / 2 * u ^ 2 := by
  have ha : a ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hu : u ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  obtain ⟨i₁, e₁⟩ := piece (f := fun v => nearestShare ![a, u, v] 0) h₂.le (a / 2) (1 / 2) 0
    fun t ht => by
      rw [share_right ha hu (mem_unit le_rfl h₃.le ht) (h₁.trans ht.1) ht.2]
      ring
  obtain ⟨i₂, e₂⟩ := piece (f := fun v => nearestShare ![a, u, v] 0) h₃.le (a / 2 + u / 2) 0 0
    fun t ht => by
      rw [share_right' ha hu (mem_unit h₂.le le_rfl ht) (h₁.trans h₂) ht.1]
      ring
  rw [inner, ← intervalIntegral.integral_add_adjacent_intervals i₁ i₂, e₁, e₂]
  ring

private theorem inner_high (h₀ : a ≤ 1) (h₁ : 3 / 4 < a) (h₂ : 1 / 4 < u) (h₃ : u < 3 / 4) :
    inner a u = 2 * (23 / 64 - a / 4) + 1 / 4 * u + -1 / 2 * u ^ 2 := by
  have ha : a ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hu : u ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  obtain ⟨i₁, e₁⟩ := piece (f := fun v => nearestShare ![a, u, v] 0) h₂.le (1 - a / 2 - u / 2) 0 0
    fun t ht => by
      rw [share_left ha hu (mem_unit le_rfl h₃.le ht) ht.2 (h₃.trans h₁)]
      ring
  obtain ⟨i₂, e₂⟩ := piece (f := fun v => nearestShare ![a, u, v] 0) h₃.le (1 - a / 2) (-1 / 2) 0
    fun t ht => by
      rw [share_left' ha hu (mem_unit h₂.le le_rfl ht) ht.1 (ht.2.trans h₁)]
      ring
  rw [inner, ← intervalIntegral.integral_add_adjacent_intervals i₁ i₂, e₁, e₂]
  ring

private theorem outer_middle (h₁ : 1 / 4 ≤ a) (h₂ : a ≤ 3 / 4) :
    2 * ∫ u in (1 / 4 : ℝ)..3 / 4, inner a u = 1 / 3 := by
  obtain ⟨i₁, e₁⟩ := piece (f := inner a) h₁ _ _ _ fun t ht => inner_left ht.1 ht.2 h₂
  obtain ⟨i₂, e₂⟩ := piece (f := inner a) h₂ _ _ _ fun t ht => inner_right h₁ ht.1 ht.2
  rw [← intervalIntegral.integral_add_adjacent_intervals i₁ i₂, e₁, e₂]
  ring

private theorem outer_low (h₀ : 0 ≤ a) (h₁ : a < 1 / 4) :
    2 * ∫ u in (1 / 4 : ℝ)..3 / 4, inner a u < 1 / 3 := by
  rw [(piece (f := inner a) (by norm_num) _ _ _ fun t ht => inner_low h₀ h₁ ht.1 ht.2).2]
  linarith

private theorem outer_high (h₀ : a ≤ 1) (h₁ : 3 / 4 < a) :
    2 * ∫ u in (1 / 4 : ℝ)..3 / 4, inner a u < 1 / 3 := by
  rw [(piece (f := inner a) (by norm_num) _ _ _ fun t ht => inner_high h₀ h₁ ht.1 ht.2).2]
  linarith

end Inner

public section

/-! ### The equilibrium -/

/-- A random place in the middle half of the line. All places from `1 / 4` to `3 / 4` have the same
probability. -/
noncomputable def middleHalf : ProbabilityMeasure (Icc (0 : ℝ) 1) :=
  ⟨((2 : ENNReal) • volume.restrict (Ioc (1 / 4 : ℝ) (3 / 4))).map (projIcc 0 1 zero_le_one), by
    refine (Measure.isProbabilityMeasure_map_iff
      continuous_projIcc.measurable.aemeasurable).2 ⟨?_⟩
    rw [smul_apply, Measure.restrict_apply_univ, Real.volume_Ioc, smul_eq_mul,
      ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]
    norm_num⟩

/-- The average of a function over the middle half. -/
theorem integral_middleHalf {f : ℝ → ℝ} (hf : Measurable f) :
    ∫ b : Icc (0 : ℝ) 1, f b ∂(middleHalf : Measure (Icc (0 : ℝ) 1)) =
      2 * ∫ t in (1 / 4 : ℝ)..3 / 4, f t := by
  have h : (middleHalf : Measure (Icc (0 : ℝ) 1)) = ((2 : ENNReal) •
    volume.restrict (Ioc (1 / 4 : ℝ) (3 / 4))).map (projIcc 0 1 zero_le_one) := rfl
  rw [h, integral_map (f := fun b : Icc (0 : ℝ) 1 => f b)
    continuous_projIcc.measurable.aemeasurable
    (hf.comp measurable_subtype_coe).aestronglyMeasurable, integral_smul_measure,
    intervalIntegral.integral_of_le (by norm_num)]
  simp only [ENNReal.toReal_ofNat, smul_eq_mul]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
  change f (projIcc 0 1 zero_le_one t : ℝ) = f t
  rw [projIcc_of_mem zero_le_one ⟨by linarith [ht.1], by linarith [ht.2]⟩]

private theorem measurable_vec (a : ℝ) :
    Measurable fun p : ℝ × ℝ => nearestShare ![a, p.1, p.2] 0 := by
  refine (measurable_nearestShare 0).comp (measurable_pi_iff.2 fun j => ?_)
  fin_cases j
  · exact measurable_const
  · exact measurable_fst
  · exact measurable_snd

/-- The three sellers draw their places independently. -/
private noncomputable abbrev draws : Measure (Fin 3 → Icc (0 : ℝ) 1) :=
  Measure.pi fun _ => (middleHalf : Measure (Icc (0 : ℝ) 1))

private theorem abs_share_le (x : Fin 3 → ℝ) (j : Fin 3) : |nearestShare x j| ≤ 1 := by
  rw [abs_of_nonneg (nearestShare_nonneg x j)]
  exact nearestShare_le_one x j

private theorem integrable_draws {f : (Fin 3 → Icc (0 : ℝ) 1) → ℝ} (hf : Measurable f)
    (hb : ∀ b, |f b| ≤ 1) : Integrable f draws :=
  .of_bound hf.aestronglyMeasurable 1 (.of_forall hb)

/-- Draw the place of seller `j` first. -/
private theorem integral_draws (j : Fin 3) {f : (Fin 3 → Icc (0 : ℝ) 1) → ℝ} (hf : Measurable f)
    (hb : ∀ b, |f b| ≤ 1) : ∫ b, f b ∂draws =
      ∫ u, ∫ b, f (update b j u) ∂draws ∂(middleHalf : Measure (Icc (0 : ℝ) 1)) := by
  have hself : draws = Measure.pi (update (fun _ : Fin 3 =>
      (middleHalf : Measure (Icc (0 : ℝ) 1))) j middleHalf) := by
    rw [update_eq_self_iff.2 rfl]
  have h := integrable_draws hf hb
  rw [hself] at h
  exact (congrArg (fun m => ∫ b, f b ∂m) hself).trans (integral_pi_update h)

private theorem share_update (i : Fin 3) (a : ℝ) (x : Fin 3 → ℝ) :
    nearestShare (update x i a) i =
      nearestShare ![a, x (Equiv.swap 0 i 1), x (Equiv.swap 0 i 2)] 0 := by
  have he₀ : Equiv.swap 0 i 0 = i := Equiv.swap_apply_left 0 i
  have hne (k : Fin 3) (hk : k ≠ 0) : Equiv.swap 0 i k ≠ i := fun h =>
    hk ((Equiv.swap 0 i).injective (h.trans he₀.symm))
  have h := nearestShare_comp_equiv (update x i a) (Equiv.swap 0 i) 0
  rw [he₀] at h
  rw [← h]
  congr 1
  funext j
  fin_cases j
  · change update x i a (Equiv.swap 0 i 0) = a
    rw [he₀, update_self]
  · exact update_of_ne (hne 1 (by decide)) _ _
  · exact update_of_ne (hne 2 (by decide)) _ _

/-- The average share at `a` as two integrals. -/
private theorem integral_share (i : Fin 3) (a : Icc (0 : ℝ) 1) :
    ∫ b, nearestShare (update (fun j => (b j : ℝ)) i a) i ∂draws =
      2 * ∫ u in (1 / 4 : ℝ)..3 / 4, inner a u := by
  simp only [share_update]
  generalize hk : Equiv.swap 0 i 1 = k
  generalize hl : Equiv.swap 0 i 2 = l
  have hne : l ≠ k := by
    rw [← hk, ← hl]
    exact fun h => absurd ((Equiv.swap 0 i).injective h) (by decide)
  have hm : Measurable fun b : Fin 3 → Icc (0 : ℝ) 1 => nearestShare ![(a : ℝ), b k, b l] 0 :=
    (measurable_vec a).comp (f := fun b : Fin 3 → Icc (0 : ℝ) 1 => ((b k : ℝ), (b l : ℝ)))
      (by fun_prop)
  rw [integral_draws k hm fun b => abs_share_le _ _]
  simp only [update_self, update_of_ne hne]
  have h (u : Icc (0 : ℝ) 1) : ∫ b, nearestShare ![(a : ℝ), u, b l] 0 ∂draws = inner a u := by
    have hm' : Measurable fun v : ℝ => nearestShare ![(a : ℝ), (u : ℝ), v] 0 :=
      (measurable_vec a).comp (f := fun v : ℝ => ((u : ℝ), v)) (by fun_prop)
    have hm'' : Measurable fun b : Fin 3 → Icc (0 : ℝ) 1 =>
        nearestShare ![(a : ℝ), u, b l] 0 :=
      hm'.comp (f := fun b : Fin 3 → Icc (0 : ℝ) 1 => (b l : ℝ)) (by fun_prop)
    rw [integral_draws l hm'' fun b => abs_share_le _ _]
    simp only [update_self, integral_const, probReal_univ, one_smul]
    exact integral_middleHalf hm'
  simp only [h]
  refine integral_middleHalf (f := inner a) (Measurable.const_mul ?_ 2)
  simp only [intervalIntegral.integral_of_le (show (1 / 4 : ℝ) ≤ 3 / 4 by norm_num)]
  exact (measurable_vec a).stronglyMeasurable.integral_prod_right'.measurable

/-- **All places in the middle are equally good.** Two sellers take random places in the middle
half. Then the third one gets on average one third of the customers at each place from `1 / 4` to
`3 / 4`. -/
theorem integral_share_middleHalf (i : Fin 3) {a : Icc (0 : ℝ) 1} (h₁ : 1 / 4 ≤ (a : ℝ))
    (h₂ : (a : ℝ) ≤ 3 / 4) : ∫ b, nearestShare (update (fun j => (b j : ℝ)) i a) i
      ∂Measure.pi (fun _ : Fin 3 => (middleHalf : Measure (Icc (0 : ℝ) 1))) = 1 / 3 :=
  (integral_share i a).trans (outer_middle h₁ h₂)

/-- Places outside of the middle half are worse. -/
theorem integral_share_middleHalf_lt (i : Fin 3) {a : Icc (0 : ℝ) 1}
    (h : (a : ℝ) < 1 / 4 ∨ 3 / 4 < (a : ℝ)) :
    ∫ b, nearestShare (update (fun j => (b j : ℝ)) i a) i
      ∂Measure.pi (fun _ : Fin 3 => (middleHalf : Measure (Icc (0 : ℝ) 1))) < 1 / 3 := by
  rw [integral_share]
  exact h.elim (outer_low a.2.1) (outer_high a.2.2)

private theorem payoff_deviate_eq (b : Fin 3 → Icc (0 : ℝ) 1) (i : Fin 3) (a : Icc (0 : ℝ) 1) :
    (placesGame (Fin 3)).payoff (StrategicGame.deviate (G := placesGame (Fin 3)) b i a) i =
      nearestShare (update (fun j => (b j : ℝ)) i a) i := by
  change nearestShare (fun j => ((update b i a : Fin 3 → Icc (0 : ℝ) 1) j : ℝ)) i = _
  refine congrArg (fun z : Fin 3 → ℝ => nearestShare z i) (funext fun j => ?_)
  exact apply_update (fun _ (r : Icc (0 : ℝ) 1) => (r : ℝ)) b i a j

private theorem measurable_share (i : Fin 3) :
    Measurable fun b : Fin 3 → Icc (0 : ℝ) 1 => nearestShare (fun j => (b j : ℝ)) i :=
  (measurable_nearestShare i).comp (f := fun (b : Fin 3 → Icc (0 : ℝ) 1) j => (b j : ℝ))
    (by fun_prop)

private theorem ae_middleHalf : ∀ᵐ a : Icc (0 : ℝ) 1 ∂(middleHalf : Measure (Icc (0 : ℝ) 1)),
    1 / 4 ≤ (a : ℝ) ∧ (a : ℝ) ≤ 3 / 4 := by
  change ∀ᵐ a : Icc (0 : ℝ) 1 ∂((2 : ENNReal) • volume.restrict (Ioc (1 / 4 : ℝ) (3 / 4))).map
    (projIcc 0 1 zero_le_one), 1 / 4 ≤ (a : ℝ) ∧ (a : ℝ) ≤ 3 / 4
  refine (ae_map_iff continuous_projIcc.measurable.aemeasurable
    ((measurableSet_Icc (a := (1 / 4 : ℝ)) (b := 3 / 4)).preimage measurable_subtype_coe)).2 ?_
  refine Measure.ae_smul_measure ((ae_restrict_iff' measurableSet_Ioc).2 (.of_forall
    fun t ht => ?_)) _
  rw [projIcc_of_mem zero_le_one ⟨by linarith [ht.1], by linarith [ht.2]⟩]
  exact ⟨ht.1.le, ht.2⟩

/-- Each seller gets on average one third of the customers. -/
theorem payoff_three_middleHalf (i : Fin 3) :
    (placesGame (Fin 3)).measureExtension.payoff (fun _ => middleHalf) i = 1 / 3 := by
  change ∫ b : Fin 3 → Icc (0 : ℝ) 1, nearestShare (fun j => (b j : ℝ)) i ∂draws = 1 / 3
  rw [integral_draws i (measurable_share i) fun b => abs_share_le _ _]
  have h : ∀ᵐ a : Icc (0 : ℝ) 1 ∂(middleHalf : Measure (Icc (0 : ℝ) 1)),
      ∫ b : Fin 3 → Icc (0 : ℝ) 1, nearestShare (fun j => (update b i a j : ℝ)) i ∂draws =
        1 / 3 := by
    filter_upwards [ae_middleHalf] with a ha
    refine Eq.trans (integral_congr_ae (.of_forall fun b => ?_))
      (integral_share_middleHalf i ha.1 ha.2)
    exact payoff_deviate_eq b i a
  rw [integral_congr_ae h]
  simp

/-- **The equilibrium of three sellers.** If each seller takes a random place in the middle half
`[1 / 4, 3 / 4]` of the line, then this is a Nash equilibrium in mixed strategies.

Reference: Gabszewicz and Thisse, *Location*, in *Handbook of Game Theory* 1 (1992), §4.1, after
Shaked (1982). -/
theorem isNashEquilibrium_three_middleHalf :
    (placesGame (Fin 3)).measureExtension.IsNashEquilibrium fun _ => middleHalf := by
  refine (StrategicGame.isNashEquilibrium_measureExtension_iff measurable_share
    fun i => ⟨1, fun b : Fin 3 → Icc (0 : ℝ) 1 =>
      abs_share_le (fun j => (b j : ℝ)) i⟩).2 fun i (a : Icc (0 : ℝ) 1) => ?_
  refine le_of_le_of_eq ?_ (payoff_three_middleHalf i).symm
  have hf : (fun b : Fin 3 → Icc (0 : ℝ) 1 => (placesGame (Fin 3)).payoff
      (StrategicGame.deviate (G := placesGame (Fin 3)) b i a) i) =
      fun b => nearestShare (update (fun j => (b j : ℝ)) i a) i :=
    funext fun b => payoff_deviate_eq b i a
  refine (congrArg (fun f => ∫ b, f b ∂draws) hf).trans_le ?_
  by_cases h : 1 / 4 ≤ (a : ℝ) ∧ (a : ℝ) ≤ 3 / 4
  · exact (integral_share_middleHalf i h.1 h.2).le
  · refine (integral_share_middleHalf_lt i ?_).le
    rwa [not_and_or, not_le, not_le] at h

end

end GameTheoryLib
