module

public import GameTheoryLib.Coalitional.PriceGap
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Typeclasses.NoAtoms

import GameTheoryLib.MathlibExtras.DivisibleMeasure
import GameTheoryLib.MathlibExtras.OrthantSeparation
import Mathlib.Algebra.Order.Pi
import Mathlib.Analysis.Convex.Combination
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A continuum of traders

In a large market, one trader alone cannot change the prices. In this file, this is exactly true:
the traders form a measure space `(T, μ)` without atoms, so each single trader has the weight zero.
A coalition is a set of traders with a positive measure, and sums over traders become integrals.

**Aumann's theorem** (`PreferenceEconomy.isStableOn_iff_exists_isCompetitiveOn`): an allocation is
stable if and only if it is a competitive equilibrium for some prices. We do not need many copies of
the same trader, as in the theorem of Debreu and Scarf, and there is no error, as in Anderson's
theorem. The preferences do not need to be convex.

For the proof, consider changes of the own goods by rational amounts. There are only countably many
of them. So we can ignore all changes that are good only for a set of traders of measure zero. If a
mixture of the other changes needs less of every good, then small groups of traders with the right
proportions can do better together. So all these changes are on one side of a hyperplane, which
gives the prices.

Reference: Anderson, *The Core in Perfectly Competitive Economies*, in: *Handbook of Game Theory*
1 (1992), ch. 14, §6, with a sketch of Aumann's proof (1964). The details are our own.
-/

namespace GameTheoryLib

public section

open Finset MeasureTheory Filter
open scoped Topology

namespace PreferenceEconomy

variable {T L : Type*} [MeasurableSpace T] (E : PreferenceEconomy T L) (μ : Measure T)

/-- The goods of all traders together are shared. The bundle of each trader is not negative.

Reference: Anderson, *The Core in Perfectly Competitive Economies*, in: *Handbook of Game Theory*
1 (1992), ch. 14, Definition 6.1. -/
@[expose] def IsAllocationOn [Fintype L] (f : T → L → ℝ) : Prop :=
  (∀ t, 0 ≤ f t) ∧ Integrable f μ ∧ ∫ t, f t ∂μ = ∫ t, E.endowment t ∂μ

/-- **A stable allocation of a continuum economy.** No set of traders with a positive measure can
share its own goods such that almost all of its members do better.

Reference: Anderson, *The Core in Perfectly Competitive Economies*, in: *Handbook of Game Theory*
1 (1992), ch. 14, Definition 6.1. -/
@[expose] def IsStableOn [Fintype L] (f : T → L → ℝ) : Prop :=
  E.IsAllocationOn μ f ∧ ∀ S, MeasurableSet S → 0 < μ S → ∀ g : T → L → ℝ, (∀ t, 0 ≤ g t) →
    IntegrableOn g S μ → ∫ t in S, g t ∂μ = ∫ t in S, E.endowment t ∂μ →
      ¬∀ᵐ t ∂μ.restrict S, E.Prefers t (g t) (f t)

/-- **A competitive equilibrium of a continuum economy** with the prices `p`. Almost every trader
can pay the own bundle, and each better bundle costs more than the own goods.

Reference: Anderson, *The Core in Perfectly Competitive Economies*, in: *Handbook of Game Theory*
1 (1992), ch. 14, Definition 6.1. -/
@[expose] def IsCompetitiveOn [Fintype L] (p : L → ℝ) (f : T → L → ℝ) : Prop :=
  E.IsAllocationOn μ f ∧ ∀ᵐ t ∂μ, p ⬝ᵥ f t ≤ p ⬝ᵥ E.endowment t ∧
    ∀ x, 0 ≤ x → E.Prefers t x (f t) → p ⬝ᵥ E.endowment t < p ⬝ᵥ x

/-- **A quasi-equilibrium of a continuum economy** with the prices `p`. Almost every trader can pay
the own bundle, and no better bundle is cheaper than the own goods.

Reference: Anderson, *The Core in Perfectly Competitive Economies*, in: *Handbook of Game Theory*
1 (1992), ch. 14, Definition 6.1. -/
@[expose] def IsQuasiCompetitiveOn [Fintype L] (p : L → ℝ) (f : T → L → ℝ) : Prop :=
  E.IsAllocationOn μ f ∧ ∀ᵐ t ∂μ, p ⬝ᵥ f t ≤ p ⬝ᵥ E.endowment t ∧
    ∀ x, 0 ≤ x → E.Prefers t x (f t) → p ⬝ᵥ E.endowment t ≤ p ⬝ᵥ x

/-- The preferences depend on the trader in a measurable way: for two measurable plans, the traders
who like the first plan better form a measurable set. -/
@[expose] def HasMeasurablePreferences [Finite L] : Prop :=
  ∀ f g : T → L → ℝ, AEMeasurable f μ → AEMeasurable g μ →
    NullMeasurableSet {t | E.Prefers t (f t) (g t)} μ

/-- The usual assumptions for a competitive equilibrium: more of some good and not less of the
others is better, no bundle is better than itself, and a bundle that is a little smaller than a
better bundle is still better.

Reference: Anderson, *The Core in Perfectly Competitive Economies*, in: *Handbook of Game Theory*
1 (1992), ch. 14, §3, assumption M4, and the continuity of preferences in §2. -/
structure IsRegular : Prop where
  /-- More goods are better. -/
  prefers_of_lt : ∀ t x y, 0 ≤ y → y < x → E.Prefers t x y
  /-- No bundle is better than itself. -/
  irrefl : ∀ t x, ¬E.Prefers t x x
  /-- If `x` is better than `y`, then `c • x` is also better for some `c < 1`. -/
  exists_smul : ∀ t x y, 0 ≤ x → 0 ≤ y → E.Prefers t x y →
    ∃ c : ℝ, 0 ≤ c ∧ c < 1 ∧ E.Prefers t (c • x) y

variable {E μ} [Fintype L] {p : L → ℝ} {f : T → L → ℝ}

omit [Fintype L] in
/-- If the utilities depend on the trader and the bundle in a measurable way, then the preferences
are measurable. -/
theorem hasMeasurablePreferences_of_measurable [Finite L] {u : T → (L → ℝ) → ℝ}
    (hu : Measurable fun q : T × (L → ℝ) => u q.1 q.2)
    (h : ∀ t x y, E.Prefers t x y ↔ u t y < u t x) : E.HasMeasurablePreferences μ := by
  intro f g hf hg
  simp only [h]
  exact nullMeasurableSet_lt (hu.comp_aemeasurable (aemeasurable_id.prodMk hg))
    (hu.comp_aemeasurable (aemeasurable_id.prodMk hf))

/-- The value of bundles as a continuous linear function. -/
private noncomputable def valueMap (p : L → ℝ) : (L → ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => p ⬝ᵥ x
      map_add' := dotProduct_add p
      map_smul' := fun c x => dotProduct_smul c p x }

private theorem integrable_dotProduct {ν : Measure T} {g : T → L → ℝ} (hg : Integrable g ν)
    (p : L → ℝ) : Integrable (fun t => p ⬝ᵥ g t) ν :=
  (valueMap p).integrable_comp hg

private theorem integral_dotProduct {ν : Measure T} {g : T → L → ℝ} (hg : Integrable g ν)
    (p : L → ℝ) : ∫ t, p ⬝ᵥ g t ∂ν = p ⬝ᵥ ∫ t, g t ∂ν :=
  (valueMap p).integral_comp_comm hg

/-- **Market prices are stable.** A coalition of traders who all do better needs more than its own
goods are worth.

Reference: Anderson, *The Core in Perfectly Competitive Economies*, in: *Handbook of Game Theory*
1 (1992), ch. 14, §6. -/
theorem IsCompetitiveOn.isStableOn (he : Integrable E.endowment μ) (h : E.IsCompetitiveOn μ p f) :
    E.IsStableOn μ f := by
  refine ⟨h.1, fun S hS hpos g hg₀ hg hsum hbetter => ?_⟩
  have h₁ : ∀ᵐ t ∂μ.restrict S, 0 < p ⬝ᵥ g t - p ⬝ᵥ E.endowment t := by
    filter_upwards [hbetter, ae_restrict_of_ae h.2] with t ht ht'
    exact sub_pos.2 (ht'.2 _ (hg₀ t) ht)
  have h₂ : ∫ t in S, (p ⬝ᵥ g t - p ⬝ᵥ E.endowment t) ∂μ = 0 := by
    rw [integral_sub (integrable_dotProduct hg p) (integrable_dotProduct he.integrableOn p),
      integral_dotProduct hg, integral_dotProduct he.integrableOn, hsum, sub_self]
  rw [integral_eq_zero_iff_of_nonneg_ae (h₁.mono fun _ h => h.le)
    ((integrable_dotProduct hg p).sub (integrable_dotProduct he.integrableOn p))] at h₂
  have h₃ : ∀ᵐ _t ∂μ.restrict S, False := by
    filter_upwards [h₁, h₂] with t ht ht'
    exact ht.ne' ht'
  rw [eventually_false_iff_eq_bot, ae_eq_bot, Measure.restrict_eq_zero] at h₃
  exact hpos.ne' h₃

/-- The traders for whom the change `v` of the own goods is good. -/
private def gainers (E : PreferenceEconomy T L) (f : T → L → ℝ) (v : L → ℝ) : Set T :=
  {t | 0 ≤ E.endowment t + v ∧ E.Prefers t (E.endowment t + v) (f t)}

/-- The main step. If each change of a list is good for many traders, then no mixture of these
changes leaves over some of each good. -/
private theorem IsStableOn.exists_nonneg [IsFiniteMeasure μ] [NoAtoms μ] [Nonempty L]
    (hE : E.IsMonotone) (he : Integrable E.endowment μ) (hmeas : E.HasMeasurablePreferences μ)
    (hf : E.IsStableOn μ f) {v : L → ℝ}
    (hv : v ∈ convexHull ℝ {v | 0 < μ (gainers E f v)}) : ∃ l, 0 ≤ v l := by
  classical
  by_contra! hneg
  obtain ⟨ι, _, w, r, hw₀, hw₁, hr, hsum⟩ := mem_convexHull_iff_exists_fintype.1 hv
  have hnull (j : ι) : NullMeasurableSet (gainers E f (r j)) μ := by
    have h₁ : AEMeasurable (fun t => E.endowment t + r j) μ := he.aemeasurable.add_const _
    have h₂ : {t | 0 ≤ E.endowment t + r j} = ⋂ l, {t | 0 ≤ (E.endowment t + r j) l} := by
      ext t
      simp [Pi.le_def]
    refine NullMeasurableSet.inter (s := {t | 0 ≤ E.endowment t + r j}) ?_
      (hmeas _ _ h₁ hf.1.2.1.aemeasurable)
    rw [h₂]
    exact .iInter fun l => nullMeasurableSet_le aemeasurable_const
      ((measurable_pi_apply l).comp_aemeasurable h₁)
  choose A hA hAm hAe using fun j => (hnull j).exists_measurable_subset_ae_eq
  have hApos (j : ι) : 0 < μ.real (A j) :=
    ENNReal.toReal_pos (by rw [measure_congr (hAe j)]; exact (hr j).ne') (measure_ne_top _ _)
  obtain ⟨δ, hδ, S, hSA, hSm, hdisj, hSδ⟩ :=
    MathlibExtras.exists_disjoint_subsets_measureReal_eq hAm hApos hw₀ hw₁
  let U := ⋃ j, S j
  have hU : MeasurableSet U := .iUnion hSm
  -- Trader `t` in `S j` gets the change `r j` and an equal part of what is left over.
  let h (t : T) : L → ℝ := ∑ j, (S j).indicator (fun _ => r j - v) t
  have hin {j : ι} {t : T} (ht : t ∈ S j) : h t = r j - v := by
    have h₁ : ∀ i ∈ univ, i ≠ j → (S i).indicator (fun _ => r i - v) t = 0 := fun i _ hij =>
      Set.indicator_of_notMem (fun hi => Set.disjoint_left.1 (hdisj hij) hi ht) _
    simp only [h]
    rw [sum_eq_single j h₁ (by simp), Set.indicator_of_mem ht]
  have hout {t : T} (ht : t ∉ U) : h t = 0 :=
    sum_eq_zero fun j _ => Set.indicator_of_notMem (fun hj => ht (Set.mem_iUnion.2 ⟨j, hj⟩)) _
  have hint (j : ι) : Integrable ((S j).indicator fun _ => r j - v) μ :=
    (integrable_const _).indicator (hSm j)
  have hh : Integrable h μ := integrable_finsetSum _ fun j _ => hint j
  have hzero : ∫ t in U, h t ∂μ = 0 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => hout ht]
    simp only [h]
    rw [integral_finsetSum _ fun j _ => hint j]
    have h₁ (j : ι) : ∫ t, (S j).indicator (fun _ => r j - v) t ∂μ =
        δ • (w j • r j) - (δ * w j) • v := by
      rw [integral_indicator (hSm j), setIntegral_const, hSδ, smul_sub, mul_smul]
    rw [sum_congr rfl fun j _ => h₁ j, sum_sub_distrib, ← smul_sum, hsum, ← sum_smul, ← mul_sum,
      hw₁, mul_one, sub_self]
  have hgood {j : ι} {t : T} (ht : t ∈ S j) :
      0 ≤ E.endowment t + h t ∧ E.Prefers t (E.endowment t + h t) (f t) := by
    obtain ⟨h₁, h₂⟩ := hA j (hSA j ht)
    have h₃ (l : L) : (E.endowment t + r j) l < (E.endowment t + h t) l := by
      rw [hin ht]
      simp only [Pi.add_apply, Pi.sub_apply]
      linarith [hneg l]
    exact ⟨h₁.trans fun l => (h₃ l).le, (hE t).2 _ _ _ h₁ (hf.1.1 t) h₃ h₂⟩
  refine hf.2 U hU ?_ (fun t => E.endowment t + h t) (fun t => ?_) (he.add hh).integrableOn ?_ ?_
  · obtain ⟨j, -, hj⟩ : ∃ j ∈ univ, 0 < w j := by
      by_contra! hall
      have := sum_nonpos hall
      linarith
    have h₁ : 0 < μ.real (S j) := by rw [hSδ]; positivity
    exact (ENNReal.toReal_pos_iff.1 h₁).1.trans_le (measure_mono (Set.subset_iUnion S j))
  · by_cases ht : t ∈ U
    · obtain ⟨j, hj⟩ := Set.mem_iUnion.1 ht
      exact (hgood hj).1
    · rw [hout ht, add_zero]
      exact E.endowment_nonneg t
  · rw [integral_add he.integrableOn hh.integrableOn, hzero, add_zero]
  · refine (ae_restrict_iff' hU).2 (.of_forall fun t ht => ?_)
    obtain ⟨j, hj⟩ := Set.mem_iUnion.1 ht
    exact (hgood hj).2

/-- **Aumann's theorem, first part.** Let the preferences be monotone and measurable. Then each
stable allocation of a continuum economy is a quasi-equilibrium for some prices. The prices are not
negative, and their sum is one.

Reference: Anderson, *The Core in Perfectly Competitive Economies*, in: *Handbook of Game Theory*
1 (1992), ch. 14, Theorem 6.2 (Aumann). -/
theorem IsStableOn.exists_isQuasiCompetitiveOn [IsFiniteMeasure μ] [NoAtoms μ] [Nonempty L]
    (hE : E.IsMonotone) (he : Integrable E.endowment μ) (hmeas : E.HasMeasurablePreferences μ)
    (hf : E.IsStableOn μ f) :
    ∃ p : L → ℝ, 0 ≤ p ∧ ∑ l, p l = 1 ∧ E.IsQuasiCompetitiveOn μ p f := by
  rcases eq_or_ne μ 0 with rfl | hμ
  · classical
    obtain ⟨l⟩ := ‹Nonempty L›
    exact ⟨Pi.single l 1, Pi.single_nonneg.2 zero_le_one, by simp, hf.1, by simp⟩
  -- Almost every trader only likes rational changes that many traders like.
  let cast (r : L → ℚ) : L → ℝ := fun l => r l
  have hgen : ∀ᵐ t ∂μ, ∀ r : L → ℚ, t ∈ gainers E f (cast r) → 0 < μ (gainers E f (cast r)) := by
    refine ae_all_iff.2 fun r => ?_
    rcases eq_or_ne (μ (gainers E f (cast r))) 0 with h₀ | h₀
    · exact (measure_eq_zero_iff_ae_notMem.1 h₀).mono fun t ht ht' => absurd ht' ht
    · exact .of_forall fun t _ => pos_iff_ne_zero.2 h₀
  -- A better bundle has a slightly larger one that is a rational change.
  have hrat {t : T} {x : L → ℝ} (hx : 0 ≤ x) (hxf : E.Prefers t x (f t)) {δ : ℝ} (hδ : 0 < δ) :
      ∃ r : L → ℚ, t ∈ gainers E f (cast r) ∧ ∀ l, cast r l < x l - E.endowment t l + δ := by
    choose r hr hr' using fun l => exists_rat_btwn (lt_add_of_pos_right (x l - E.endowment t l) hδ)
    have h₁ (l : L) : x l < (E.endowment t + cast r) l := by
      simp only [Pi.add_apply, cast]
      linarith [hr l]
    exact ⟨r, ⟨hx.trans fun l => (h₁ l).le, (hE t).2 _ _ _ hx (hf.1.1 t) h₁ hxf⟩, hr'⟩
  have hmore (t : T) {ε : ℝ} (hε : 0 < ε) : E.Prefers t (f t + ε • 1) (f t) :=
    (hE t).1 _ _ (hf.1.1 t) fun l => by simpa using hε
  have hmore₀ (t : T) {ε : ℝ} (hε : 0 < ε) : 0 ≤ f t + ε • 1 :=
    add_nonneg (hf.1.1 t) (smul_nonneg hε.le zero_le_one)
  have hne : {v | 0 < μ (gainers E f v)}.Nonempty := by
    have : (ae μ).NeBot := ae_neBot.2 hμ
    obtain ⟨t, ht⟩ := hgen.exists
    obtain ⟨r, hr, -⟩ := hrat (hmore₀ t one_pos) (hmore t one_pos) one_pos
    exact ⟨_, ht r hr⟩
  obtain ⟨p, hp₀, hp₁, hp⟩ := MathlibExtras.exists_weights_of_convexHull (C := 0) hne fun v hv => by
    simpa using hf.exists_nonneg hE he hmeas hv
  -- So better bundles are not cheaper than the own goods.
  have hquasi : ∀ᵐ t ∂μ, ∀ x, 0 ≤ x → E.Prefers t x (f t) → p ⬝ᵥ E.endowment t ≤ p ⬝ᵥ x := by
    filter_upwards [hgen] with t ht x hx hxf
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    obtain ⟨r, hr, hr'⟩ := hrat hx hxf hδ
    have h₁ := hp _ (ht r hr)
    have h₂ : p ⬝ᵥ cast r ≤ p ⬝ᵥ (x - E.endowment t + δ • 1) :=
      dotProduct_le_dotProduct_of_nonneg_left (fun l => by simpa using (hr' l).le) hp₀
    rw [dotProduct_add, dotProduct_sub, dotProduct_smul, dotProduct_one, hp₁, smul_eq_mul,
      mul_one] at h₂
    linarith
  have hle : ∀ᵐ t ∂μ, p ⬝ᵥ E.endowment t ≤ p ⬝ᵥ f t := by
    filter_upwards [hquasi] with t ht
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    have := ht _ (hmore₀ t hδ) (hmore t hδ)
    rwa [dotProduct_add, dotProduct_smul, dotProduct_one, hp₁, smul_eq_mul, mul_one] at this
  -- The values are equal in the mean, so they are equal for almost all traders.
  have heq : ∀ᵐ t ∂μ, p ⬝ᵥ E.endowment t = p ⬝ᵥ f t := by
    refine (integral_eq_iff_of_ae_le (integrable_dotProduct he p)
      (integrable_dotProduct hf.1.2.1 p) hle).1 ?_
    rw [integral_dotProduct he, integral_dotProduct hf.1.2.1, hf.1.2.2]
  refine ⟨p, hp₀, hp₁, hf.1, ?_⟩
  filter_upwards [hquasi, heq] with t ht ht'
  exact ⟨ht'.ge, ht⟩

omit [MeasurableSpace T] [Fintype L] in
/-- Regular preferences for which more than a better bundle is better are monotone. -/
private theorem IsRegular.isMonotone [Nonempty L] (hE : E.IsRegular)
    (htrans : ∀ t x y z, E.Prefers t x y → E.Prefers t y z → E.Prefers t x z) : E.IsMonotone := by
  have h {x y : L → ℝ} (hxy : ∀ l, y l < x l) : y < x :=
    Pi.lt_def.2 ⟨fun l => (hxy l).le, Classical.arbitrary L, hxy _⟩
  exact fun t => ⟨fun x y hy hxy => hE.prefers_of_lt t x y hy (h hxy), fun x y z hy _ hxy hyz =>
    htrans t x y z (hE.prefers_of_lt t x y hy (h hxy)) hyz⟩

/-- A quasi-equilibrium is a competitive equilibrium with positive prices, if the preferences are
regular and there is some of each good. -/
theorem IsQuasiCompetitiveOn.isCompetitiveOn (hE : E.IsRegular) (he : Integrable E.endowment μ)
    (hpos : ∀ l, 0 < (∫ t, E.endowment t ∂μ) l) (hp₀ : 0 ≤ p) (hp₁ : p ≠ 0)
    (h : E.IsQuasiCompetitiveOn μ p f) : (∀ l, 0 < p l) ∧ E.IsCompetitiveOn μ p f := by
  classical
  -- A trader with some wealth never finds a better bundle for the same price.
  have hrich : ∀ᵐ t ∂μ, 0 < p ⬝ᵥ E.endowment t → ∀ x, 0 ≤ x → E.Prefers t x (f t) →
      p ⬝ᵥ E.endowment t < p ⬝ᵥ x := by
    filter_upwards [h.2] with t ht hpt x hx hxf
    refine (ht.2 x hx hxf).lt_of_ne fun heq => ?_
    obtain ⟨c, hc₀, hc₁, hc⟩ := hE.exists_smul t x _ hx (h.1.1 t) hxf
    have h₁ := ht.2 _ (smul_nonneg hc₀ hx) hc
    rw [dotProduct_smul, smul_eq_mul, ← heq] at h₁
    linarith [mul_lt_of_lt_one_left hpt hc₁]
  -- Some trader has some wealth.
  have hwealth : 0 < ∫ t, p ⬝ᵥ E.endowment t ∂μ := by
    rw [integral_dotProduct he]
    obtain ⟨l, hl⟩ := Function.ne_iff.1 hp₁
    exact sum_pos' (fun l _ => mul_nonneg (hp₀ l) (hpos l).le)
      ⟨l, mem_univ l, mul_pos ((hp₀ l).lt_of_ne (Ne.symm hl)) (hpos l)⟩
  have hfreq : ∃ᵐ t ∂μ, 0 < p ⬝ᵥ E.endowment t := by
    intro hall
    refine hwealth.not_ge (integral_nonpos_of_ae ?_)
    filter_upwards [hall] with t ht
    exact not_lt.1 ht
  have hp (l : L) : 0 < p l := by
    obtain ⟨t, hpt, ht, ht'⟩ := (hfreq.and_eventually (h.2.and hrich)).exists
    refine (hp₀ l).lt_of_ne fun hl => ?_
    have h₁ : f t < f t + Pi.single l 1 := lt_add_of_pos_right _ (Pi.single_pos.2 one_pos)
    have h₂ := ht' hpt _ ((h.1.1 t).trans h₁.le) (hE.prefers_of_lt t _ _ (h.1.1 t) h₁)
    rw [dotProduct_add, dotProduct_single, mul_one, ← hl, Pi.zero_apply, add_zero] at h₂
    exact h₂.not_ge ht.1
  have hzero {x : L → ℝ} (hx : 0 ≤ x) (h₀ : p ⬝ᵥ x ≤ 0) : x = 0 := by
    ext l
    have h₁ := (sum_eq_zero_iff_of_nonneg fun l _ => mul_nonneg (hp₀ l) (hx l)).1
      (h₀.antisymm (dotProduct_nonneg_of_nonneg hp₀ hx)) l (mem_univ l)
    exact (mul_eq_zero.1 h₁).resolve_left (hp l).ne'
  refine ⟨hp, h.1, ?_⟩
  filter_upwards [h.2, hrich] with t ht ht'
  refine ⟨ht.1, fun x hx hxf => ?_⟩
  rcases (dotProduct_nonneg_of_nonneg hp₀ (E.endowment_nonneg t)).eq_or_lt with h₀ | h₀
  · -- A trader without wealth has nothing, and can only buy nothing.
    by_contra! hle
    rw [hzero hx (hle.trans h₀.ge), hzero (h.1.1 t) (ht.1.trans h₀.ge)] at hxf
    exact hE.irrefl t 0 hxf
  · exact ht' h₀ x hx hxf

/-- **Aumann's theorem.** Let `(T, μ)` be a finite measure space without atoms, and let there be
some of each good. Let the preferences be transitive, regular and measurable. Then an allocation is
stable if and only if it is a competitive equilibrium for some positive prices.

Reference: Anderson, *The Core in Perfectly Competitive Economies*, in: *Handbook of Game Theory*
1 (1992), ch. 14, Theorem 6.2 (Aumann). -/
theorem isStableOn_iff_exists_isCompetitiveOn [IsFiniteMeasure μ] [NoAtoms μ] [Nonempty L]
    (hE : E.IsRegular)
    (htrans : ∀ t x y z, E.Prefers t x y → E.Prefers t y z → E.Prefers t x z)
    (hmeas : E.HasMeasurablePreferences μ) (he : Integrable E.endowment μ)
    (hpos : ∀ l, 0 < (∫ t, E.endowment t ∂μ) l) :
    E.IsStableOn μ f ↔ ∃ p : L → ℝ, (∀ l, 0 < p l) ∧ E.IsCompetitiveOn μ p f := by
  constructor
  · intro hf
    obtain ⟨p, hp₀, hp₁, hp⟩ :=
      hf.exists_isQuasiCompetitiveOn (hE.isMonotone htrans) he hmeas
    obtain ⟨h₁, h₂⟩ := hp.isCompetitiveOn hE he hpos hp₀ (by rintro rfl; simp at hp₁)
    exact ⟨p, h₁, h₂⟩
  · rintro ⟨p, -, hp⟩
    exact hp.isStableOn he

end PreferenceEconomy

end

end GameTheoryLib
