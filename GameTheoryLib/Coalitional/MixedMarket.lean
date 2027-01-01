module

public import GameTheoryLib.Coalitional.ContinuumEconomy

import GameTheoryLib.MathlibExtras.DivisibleMeasure
import GameTheoryLib.MathlibExtras.OrthantSeparation
import Mathlib.Analysis.Convex.Combination
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Markets with small and large traders

In a market with a continuum of small traders, an allocation is stable if and only if it is a
competitive equilibrium (`ContinuumEconomy`). Here there are also finitely many large traders. A
large trader `j` has the positive weight `m j`, and only joins a coalition as a whole. Then there
can be more stable allocations.

**Shitovitz's theorem** (`MixedMarket.IsStable.exists_prices`): let the preferences of the large
traders be convex. For each stable allocation there are prices `p` such that

* no trader finds a better bundle that costs less than the own bundle in the allocation;
* almost every small trader gets a bundle that costs at most as much as the own goods.

So the small traders are exploited, or at best come out even. The large traders together gain what
the small traders lose (`MixedMarket.IsStable.exists_prices_and_gain`).

**Proof.** Look at small changes of the allocation. Some small traders get better bundles, a large
trader moves a little towards a better bundle, or some small traders leave the market and take their
own goods with them. If a mixture of such changes needs less of each good, then all other traders
can share what is left over, and the coalition of all traders who stay does better. So all changes
are on one side of a hyperplane, which gives the prices.

Reference: Gabszewicz and Shitovitz, *The Core in Imperfectly Competitive Economies*, in *Handbook
of Game Theory* 1 (1992), ch. 15, §3, Theorem 3.1 (Shitovitz 1973).
-/

namespace GameTheoryLib

public section

open Finset MeasureTheory Filter
open scoped Topology

/-- A market with small traders `T` and large traders `J`. The weight of a large trader is the size
of a group of small traders that has the same influence on the sums.

Reference: Gabszewicz and Shitovitz, *The Core in Imperfectly Competitive Economies* (1992), §2. -/
structure MixedMarket (T J L : Type*) where
  /-- The goods and the preferences of the small traders. -/
  small : PreferenceEconomy T L
  /-- The goods and the preferences of the large traders. -/
  large : PreferenceEconomy J L
  /-- The weights of the large traders. -/
  weight : J → ℝ
  /-- The weights are positive. -/
  weight_pos : ∀ j, 0 < weight j

namespace MixedMarket

variable {T J L : Type*} [MeasurableSpace T] (M : MixedMarket T J L) (μ : Measure T)

/-- All goods are shared, and no bundle is negative. -/
@[expose]
def IsAllocation [Fintype J] [Fintype L] (f : T → L → ℝ) (y : J → L → ℝ) : Prop :=
  (∀ t, 0 ≤ f t) ∧ (∀ j, 0 ≤ y j) ∧ Integrable f μ ∧
    ∫ t, f t ∂μ + ∑ j, M.weight j • y j =
      ∫ t, M.small.endowment t ∂μ + ∑ j, M.weight j • M.large.endowment j

/-- **A stable allocation.** A coalition has a set `S` of small traders and a set `K` of large
traders. One of them is not negligible. No coalition can share its own goods such that almost all
of its members do better. These allocations are the core.

Reference: Gabszewicz and Shitovitz, *The Core in Imperfectly Competitive Economies* (1992), §2. -/
@[expose]
def IsStable [Fintype J] [Fintype L] (f : T → L → ℝ) (y : J → L → ℝ) : Prop :=
  M.IsAllocation μ f y ∧ ∀ (S : Set T) (K : Finset J), MeasurableSet S → (0 < μ S ∨ K.Nonempty) →
    ∀ (g : T → L → ℝ) (z : J → L → ℝ), (∀ t, 0 ≤ g t) → (∀ j, 0 ≤ z j) → IntegrableOn g S μ →
      ∫ t in S, g t ∂μ + ∑ j ∈ K, M.weight j • z j =
        ∫ t in S, M.small.endowment t ∂μ + ∑ j ∈ K, M.weight j • M.large.endowment j →
      ¬((∀ᵐ t ∂μ.restrict S, M.small.Prefers t (g t) (f t)) ∧
        ∀ j ∈ K, M.large.Prefers j (z j) (y j))

/-- **Efficiency prices.** No better bundle costs less than the bundle in the allocation. The source
asks for more: each better bundle costs more than the bundle in the allocation.

Reference: Gabszewicz and Shitovitz, *The Core in Imperfectly Competitive Economies* (1992), §2. -/
@[expose]
def IsEfficiencyPrice [Fintype L] (p : L → ℝ) (f : T → L → ℝ) (y : J → L → ℝ) : Prop :=
  (∀ᵐ t ∂μ, ∀ x, 0 ≤ x → M.small.Prefers t x (f t) → p ⬝ᵥ f t ≤ p ⬝ᵥ x) ∧
    ∀ j x, 0 ≤ x → M.large.Prefers j x (y j) → p ⬝ᵥ y j ≤ p ⬝ᵥ x

/-- **A competitive equilibrium** with the prices `p`. Almost every small trader and each large
trader can pay the own bundle, and each better bundle costs more than the own goods.

Reference: Gabszewicz and Shitovitz, *The Core in Imperfectly Competitive Economies* (1992), §2. -/
@[expose]
def IsCompetitive [Fintype J] [Fintype L] (p : L → ℝ) (f : T → L → ℝ) (y : J → L → ℝ) : Prop :=
  M.IsAllocation μ f y ∧
    (∀ᵐ t ∂μ, p ⬝ᵥ f t ≤ p ⬝ᵥ M.small.endowment t ∧
      ∀ x, 0 ≤ x → M.small.Prefers t x (f t) → p ⬝ᵥ M.small.endowment t < p ⬝ᵥ x) ∧
    ∀ j, p ⬝ᵥ y j ≤ p ⬝ᵥ M.large.endowment j ∧
      ∀ x, 0 ≤ x → M.large.Prefers j x (y j) → p ⬝ᵥ M.large.endowment j < p ⬝ᵥ x

/-- The preferences of the large traders are convex: the better bundles are a convex set. -/
@[expose]
def HasConvexLargePreferences : Prop :=
  ∀ j y, Convex ℝ {x | 0 ≤ x ∧ M.large.Prefers j x y}

variable {M μ} [Fintype L] {f : T → L → ℝ} {y : J → L → ℝ}

/-- The small traders for whom the change `v` of the allocation is good. -/
private def improvers (M : MixedMarket T J L) (f : T → L → ℝ) (v : L → ℝ) : Set T :=
  {t | 0 ≤ f t + v ∧ M.small.Prefers t (f t + v) (f t)}

/-- The small traders who can leave with their own goods if the others get `v` more. -/
private def leavers (M : MixedMarket T J L) (f : T → L → ℝ) (v : L → ℝ) : Set T :=
  {t | ∀ l, M.small.endowment t l - f t l < v l}

/-- Three kinds of changes: small traders improve, small traders leave, or a large trader
improves. -/
private def changes (M : MixedMarket T J L) (μ : Measure T) (f : T → L → ℝ) (y : J → L → ℝ) :
    Bool ⊕ J → Set (L → ℝ)
  | .inl true => {v | 0 < μ (improvers M f v)}
  | .inl false => {v | 0 < μ (leavers M f v)}
  | .inr j => {v | 0 ≤ y j + v ∧ M.large.Prefers j (y j + v) (y j)}

/-- Disjoint subsets of given sets with sizes in given proportions, and as small as we want. -/
private theorem exists_small_disjoint [IsFiniteMeasure μ] [NoAtoms μ] {ι : Type*} [Fintype ι]
    {A : ι → Set T} (hA : ∀ i, MeasurableSet (A i)) (hpos : ∀ i, 0 < μ.real (A i)) {w : ι → ℝ}
    (hw₀ : ∀ i, 0 ≤ w i) (hw₁ : ∑ i, w i = 1) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, δ < η ∧ ∃ S : ι → Set T, (∀ i, S i ⊆ A i) ∧ (∀ i, MeasurableSet (S i)) ∧
      Pairwise (Function.onFun Disjoint S) ∧ ∀ i, μ.real (S i) = δ * w i := by
  obtain ⟨δ, hδ, S, hSA, hSm, hdisj, hSδ⟩ :=
    MathlibExtras.exists_disjoint_subsets_measureReal_eq hA hpos hw₀ hw₁
  let δ' := min δ (η / 2)
  have hδ' : 0 < δ' := lt_min hδ (half_pos hη)
  have h (i : ι) := MathlibExtras.exists_subset_measureReal_eq (hSm i) (c := δ' * w i)
    (mul_nonneg hδ'.le (hw₀ i))
    (by rw [hSδ]; exact mul_le_mul_of_nonneg_right (min_le_left _ _) (hw₀ i))
  choose S' hS' hS'm hS'δ using h
  exact ⟨δ', hδ', (min_le_right _ _).trans_lt (half_lt_self hη), S',
    fun i => (hS' i).trans (hSA i), hS'm,
    fun i j hij => (hdisj hij).mono (hS' i) (hS' j), hS'δ⟩

/-- The main step: no mixture of changes leaves over some of each good. -/
private theorem IsStable.exists_nonneg [Fintype J] [IsFiniteMeasure μ] [NoAtoms μ] [NeZero μ]
    [Nonempty L] (hs : M.small.IsMonotone) (hl : M.large.IsMonotone)
    (hconv : M.HasConvexLargePreferences) (he : Integrable M.small.endowment μ)
    (hmeas : M.small.HasMeasurablePreferences μ) (hf : M.IsStable μ f y) {v : L → ℝ}
    (hv : v ∈ convexHull ℝ (⋃ k, changes M μ f y k)) : ∃ l, 0 ≤ v l := by
  classical
  by_contra! hneg
  obtain ⟨ι, _, w, r, hw₀, hw₁, hr, hsum⟩ := mem_convexHull_iff_exists_fintype.1 hv
  simp only [Set.mem_iUnion] at hr
  choose k hk using hr
  obtain ⟨⟨hf₀, hy₀, hfi, hfeas⟩, hcore⟩ := hf
  -- The small traders who take part in change `i`.
  let B (i : ι) : Set T := match k i with
    | .inl true => improvers M f (r i)
    | .inl false => leavers M f (r i)
    | .inr _ => Set.univ
  have hBnull (i : ι) : NullMeasurableSet (B i) μ := by
    rcases hki : k i with (_ | _) | j <;> simp only [B, hki]
    · have : leavers M f (r i) = ⋂ l, {t | M.small.endowment t l - f t l < r i l} := by
        ext t
        simp [leavers]
      rw [this]
      exact .iInter fun l => nullMeasurableSet_lt
        (((measurable_pi_apply l).comp_aemeasurable he.aemeasurable).sub
          ((measurable_pi_apply l).comp_aemeasurable hfi.aemeasurable)) aemeasurable_const
    · have h₁ : AEMeasurable (fun t => f t + r i) μ := hfi.aemeasurable.add_const _
      refine NullMeasurableSet.inter (s := {t | 0 ≤ f t + r i}) ?_
        (hmeas _ _ h₁ hfi.aemeasurable)
      have h₂ : {t | 0 ≤ f t + r i} = ⋂ l, {t | 0 ≤ (f t + r i) l} := by
        ext t
        simp [Pi.le_def]
      rw [h₂]
      exact .iInter fun l => nullMeasurableSet_le aemeasurable_const
        ((measurable_pi_apply l).comp_aemeasurable h₁)
    · exact MeasurableSet.univ.nullMeasurableSet
  have hBpos (i : ι) : 0 < μ (B i) := by
    have := hk i
    rcases hki : k i with (_ | _) | j <;> simp only [B, hki]
    · rwa [hki] at this
    · rwa [hki] at this
    · exact pos_iff_ne_zero.2 (Measure.measure_univ_ne_zero.2 (NeZero.ne μ))
  choose A hA hAm hAe using fun i => (hBnull i).exists_measurable_subset_ae_eq
  have hApos (i : ι) : 0 < μ.real (A i) :=
    ENNReal.toReal_pos (by rw [measure_congr (hAe i)]; exact (hBpos i).ne') (measure_ne_top _ _)
  have hμ : 0 < μ.real Set.univ :=
    ENNReal.toReal_pos (Measure.measure_univ_ne_zero.2 (NeZero.ne μ)) (measure_ne_top _ _)
  -- The changes are small compared with each large trader and with all small traders.
  obtain ⟨η, hη, hηm, hημ⟩ : ∃ η > 0, (∀ j, η ≤ M.weight j) ∧ η ≤ μ.real Set.univ := by
    rcases isEmpty_or_nonempty J with hJ | hJ
    · exact ⟨_, hμ, fun j => hJ.elim j, le_rfl⟩
    · obtain ⟨j, hj⟩ := Finite.exists_min M.weight
      exact ⟨min (M.weight j) (μ.real Set.univ), lt_min (M.weight_pos j) hμ,
        fun i => (min_le_left _ _).trans (hj i), min_le_right _ _⟩
  obtain ⟨δ, hδ, hδη, S, hSA, hSm, hdisj, hSδ⟩ := exists_small_disjoint hAm hApos hw₀ hw₁ hη
  let I₁ := univ.filter fun i => k i = .inl true
  let I₂ := univ.filter fun i => k i = .inl false
  let I₃ (j : J) := univ.filter fun i => k i = .inr j
  let U : Set T := ⋃ i ∈ I₂, S i
  have hU : MeasurableSet U := .biUnion (Finset.countable_toSet _) fun i _ => hSm i
  have hUδ : μ.real U ≤ δ := by
    refine (measureReal_biUnion_finset_le _ _).trans ?_
    calc ∑ i ∈ I₂, μ.real (S i) ≤ ∑ i, μ.real (S i) :=
          sum_le_univ_sum_of_nonneg fun _ => measureReal_nonneg
      _ = δ := by simp_rw [hSδ, ← mul_sum, hw₁, mul_one]
  -- The sums over the three kinds of changes.
  have hsplit (l : L) : ∑ i ∈ I₁, δ * w i * r i l + ∑ i ∈ I₂, δ * w i * r i l +
      ∑ j, ∑ i ∈ I₃ j, δ * w i * r i l = δ * v l := by
    have h₁ : δ * v l = ∑ i, δ * w i * r i l := by
      rw [← hsum, Finset.sum_apply, mul_sum]
      exact sum_congr rfl fun i _ => by simp [mul_assoc]
    rw [h₁]
    simp only [I₁, I₂, I₃, sum_filter]
    rw [sum_comm (s := (univ : Finset J)), ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rcases k i with (_ | _) | j <;> simp
  -- The leavers take less than the allowed amount.
  have hleave (l : L) : ∫ t in U, (M.small.endowment t l - f t l) ∂μ ≤
      ∑ i ∈ I₂, δ * w i * r i l := by
    have hint : Integrable (fun t => M.small.endowment t l - f t l) μ :=
      (he.eval l).sub (hfi.eval l)
    rw [integral_biUnion_finset _ (fun i _ => hSm i)
      (fun i _ j _ hij => hdisj hij) fun i _ => hint.integrableOn]
    refine sum_le_sum fun i hi => ?_
    have h₁ : ∫ t in S i, (M.small.endowment t l - f t l) ∂μ ≤ ∫ _t in S i, r i l ∂μ := by
      refine setIntegral_mono_on hint.integrableOn (integrable_const _) (hSm i) fun t ht => ?_
      have h₂ := hA i (hSA i ht)
      simp only [B, (mem_filter.1 hi).2] at h₂
      exact (h₂ l).le
    rwa [setIntegral_const, hSδ, smul_eq_mul] at h₁
  -- What is left over is shared by all traders who stay.
  let m := μ.real Uᶜ + ∑ j, M.weight j
  have hUc : 0 < μ.real Uᶜ := by
    rw [measureReal_compl hU]
    linarith
  have hm : 0 < m := add_pos_of_pos_of_nonneg hUc (sum_nonneg fun j _ => (M.weight_pos j).le)
  let s (l : L) : ℝ := (-∫ t in U, (M.small.endowment t l - f t l) ∂μ -
    ∑ i ∈ I₁, δ * w i * r i l - ∑ j, ∑ i ∈ I₃ j, δ * w i * r i l) / m
  have hs₀ (l : L) : 0 < s l := by
    refine div_pos ?_ hm
    have := mul_neg_of_pos_of_neg hδ (hneg l)
    linarith [hsplit l, hleave l]
  let g (t : T) : L → ℝ := f t + ∑ i ∈ I₁, (S i).indicator (fun _ => r i) t + s
  let z (j : J) : L → ℝ := y j + ∑ i ∈ I₃ j, (δ * w i / M.weight j) • r i + s
  have hg {t : T} : 0 ≤ g t ∧ M.small.Prefers t (g t) (f t) := by
    by_cases ht : ∃ i ∈ I₁, t ∈ S i
    · obtain ⟨i, hi, ht⟩ := ht
      have h₁ : g t = f t + r i + s := by
        simp only [g]
        rw [sum_eq_single_of_mem i hi fun j _ hij => Set.indicator_of_notMem
          (fun hj => Set.disjoint_left.1 (hdisj hij) hj ht) _, Set.indicator_of_mem ht]
      have h₂ := hA i (hSA i ht)
      simp only [B, (mem_filter.1 hi).2] at h₂
      have h₃ (l : L) : (f t + r i) l < (g t) l := by
        rw [h₁]
        simpa using hs₀ l
      exact ⟨h₂.1.trans fun l => (h₃ l).le, (hs t).2 _ _ _ h₂.1 (hf₀ t) h₃ h₂.2⟩
    · have h₁ : g t = f t + s := by
        simp only [g]
        rw [sum_eq_zero fun i hi => Set.indicator_of_notMem (fun h => ht ⟨i, hi, h⟩) _, add_zero]
      have h₃ (l : L) : f t l < g t l := by
        rw [h₁]
        simpa using hs₀ l
      exact ⟨(hf₀ t).trans fun l => (h₃ l).le, (hs t).1 _ _ (hf₀ t) h₃⟩
  have hz (j : J) : 0 ≤ z j ∧ M.large.Prefers j (z j) (y j) := by
    have hmj := M.weight_pos j
    have hP := hconv j (y j)
    have h₀ : y j + s ∈ {x | 0 ≤ x ∧ M.large.Prefers j x (y j)} := by
      have h₃ (l : L) : y j l < (y j + s) l := by simpa using hs₀ l
      exact ⟨(hy₀ j).trans fun l => (h₃ l).le, (hl j).1 _ _ (hy₀ j) h₃⟩
    have hmem (i : ι) (hi : i ∈ I₃ j) :
        y j + r i + s ∈ {x | 0 ≤ x ∧ M.large.Prefers j x (y j)} := by
      have h₂ := hk i
      rw [(mem_filter.1 hi).2] at h₂
      have h₃ (l : L) : (y j + r i) l < (y j + r i + s) l := by
        rw [Pi.add_apply (y j + r i)]
        linarith [hs₀ l]
      exact ⟨h₂.1.trans fun l => (h₃ l).le, (hl j).2 _ _ _ h₂.1 (hy₀ j) h₃ h₂.2⟩
    have hc (i : ι) : 0 ≤ δ * w i / M.weight j :=
      div_nonneg (mul_nonneg hδ.le (hw₀ i)) hmj.le
    have hc₁ : ∑ i ∈ I₃ j, δ * w i / M.weight j ≤ 1 := by
      calc ∑ i ∈ I₃ j, δ * w i / M.weight j ≤ ∑ i, δ * w i / M.weight j :=
            sum_le_univ_sum_of_nonneg hc
        _ = δ / M.weight j := by rw [← sum_div, ← mul_sum, hw₁, mul_one]
        _ ≤ 1 := (div_le_one hmj).2 (hδη.le.trans (hηm j))
    have h := hP.sum_mem (t := (univ : Finset (Option (I₃ j))))
      (w := fun o => o.elim (1 - ∑ i ∈ I₃ j, δ * w i / M.weight j)
        fun i => δ * w i / M.weight j)
      (z := fun o => o.elim (y j + s) fun i => y j + r i + s) (fun o _ => by
        cases o with
        | none => exact sub_nonneg.2 hc₁
        | some i => exact hc i) (by
        rw [Fintype.sum_option]
        simp only [Option.elim]
        rw [sum_coe_sort (I₃ j) fun i => δ * w i / M.weight j]
        ring) (fun o _ => by
        cases o with
        | none => exact h₀
        | some i => exact hmem i i.2)
    have heq : z j = ∑ o : Option (I₃ j), (o.elim (1 - ∑ i ∈ I₃ j, δ * w i / M.weight j)
        fun i => δ * w i / M.weight j : ℝ) • (o.elim (y j + s) fun i => y j + r i + s) := by
      rw [Fintype.sum_option]
      simp only [Option.elim]
      rw [sum_coe_sort (I₃ j) fun i => (δ * w i / M.weight j) • (y j + r i + s)]
      ext l
      simp only [z, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_add,
        sum_add_distrib, ← sum_mul]
      ring
    rw [heq]
    exact h
  have hind (i : ι) : Integrable ((S i).indicator fun _ => r i) μ :=
    (integrable_const _).indicator (hSm i)
  have hgi : Integrable g μ :=
    (hfi.add (integrable_finsetSum _ fun i _ => hind i)).add (integrable_const s)
  refine hcore Uᶜ univ hU.compl (.inl (ENNReal.toReal_pos_iff.1 hUc).1) g z (fun t => hg.1)
    (fun j => (hz j).1) hgi.integrableOn ?_ ⟨.of_forall fun t => hg.2, fun j _ => (hz j).2⟩
  -- The coalition only uses its own goods.
  have hg' : ∫ t in Uᶜ, g t ∂μ =
      ∫ t in Uᶜ, f t ∂μ + ∑ i ∈ I₁, (δ * w i) • r i + μ.real Uᶜ • s := by
    have hG : Integrable (fun t => ∑ i ∈ I₁, (S i).indicator (fun _ => r i) t) μ :=
      integrable_finsetSum _ fun i _ => hind i
    have h₁ : ∫ t in Uᶜ, g t ∂μ =
        ∫ t in Uᶜ, (f t + ∑ i ∈ I₁, (S i).indicator (fun _ => r i) t) ∂μ + ∫ _t in Uᶜ, s ∂μ :=
      integral_add (hfi.add hG).integrableOn (integrable_const s)
    rw [h₁, integral_add hfi.integrableOn hG.integrableOn, setIntegral_const,
      integral_finsetSum _ fun i _ => (hind i).integrableOn]
    congr 2
    refine sum_congr rfl fun i hi => ?_
    have h₁ : S i ⊆ Uᶜ := fun t ht htU => by
      obtain ⟨j, hj, htj⟩ := Set.mem_iUnion₂.1 htU
      refine Set.disjoint_left.1 (hdisj (i := i) (j := j) ?_) ht htj
      rintro rfl
      have := (mem_filter.1 hi).2.symm.trans (mem_filter.1 hj).2
      simp at this
    rw [setIntegral_indicator (hSm i), Set.inter_eq_self_of_subset_right h₁, setIntegral_const,
      hSδ]
  have hz' : ∑ j, M.weight j • z j = ∑ j, M.weight j • y j +
      ∑ j, ∑ i ∈ I₃ j, (δ * w i) • r i + (∑ j, M.weight j) • s := by
    rw [sum_smul, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    simp only [z, smul_add, smul_sum, smul_smul]
    congr 2
    refine sum_congr rfl fun i _ => ?_
    rw [mul_div_cancel₀ _ (M.weight_pos j).ne']
  have hef : Integrable (fun t => M.small.endowment t - f t) μ := he.sub hfi
  rw [hg', hz']
  ext l
  have h₁ := congrFun hfeas l
  have h₂ := congrFun (integral_add_compl hU he) l
  have h₃ := congrFun (integral_add_compl hU hfi) l
  have h₄ : ∫ t in U, (M.small.endowment t l - f t l) ∂μ =
      (∫ t in U, M.small.endowment t ∂μ) l - (∫ t in U, f t ∂μ) l := by
    rw [integral_sub (he.eval l).integrableOn (hfi.eval l).integrableOn,
      eval_integral fun l => (he.eval l).integrableOn,
      eval_integral fun l => (hfi.eval l).integrableOn]
  have h₅ : m * s l = -∫ t in U, (M.small.endowment t l - f t l) ∂μ -
      ∑ i ∈ I₁, δ * w i * r i l - ∑ j, ∑ i ∈ I₃ j, δ * w i * r i l :=
    mul_div_cancel₀ _ hm.ne'
  rw [h₄] at h₅
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, m, add_mul]
    at h₁ h₂ h₃ h₅ ⊢
  linarith

/-- **Shitovitz's theorem: the small traders are exploited.** All preferences are monotone, and the
preferences of the large traders are convex. For each stable allocation, there are efficiency prices
such that almost every small trader gets a bundle that costs at most as much as the own goods. The
prices are not negative, and their sum is one.

Reference: Gabszewicz and Shitovitz, *The Core in Imperfectly Competitive Economies* (1992),
Theorem 3.1. There, the number of large traders can be infinite, and each better bundle costs more
than the bundle in the allocation. This needs stronger assumptions on the preferences. -/
theorem IsStable.exists_prices [Fintype J] [IsFiniteMeasure μ] [NoAtoms μ] [NeZero μ] [Nonempty L]
    (hs : M.small.IsMonotone) (hl : M.large.IsMonotone) (hconv : M.HasConvexLargePreferences)
    (he : Integrable M.small.endowment μ) (hmeas : M.small.HasMeasurablePreferences μ)
    (hf : M.IsStable μ f y) :
    ∃ p : L → ℝ, 0 ≤ p ∧ ∑ l, p l = 1 ∧ M.IsEfficiencyPrice μ p f y ∧
      ∀ᵐ t ∂μ, p ⬝ᵥ f t ≤ p ⬝ᵥ M.small.endowment t := by
  obtain ⟨hf₀, hy₀, -, -⟩ := hf.1
  let cast (r : L → ℚ) : L → ℝ := fun l => r l
  have hgen (D : (L → ℝ) → Set T) :
      ∀ᵐ t ∂μ, ∀ r : L → ℚ, t ∈ D (cast r) → 0 < μ (D (cast r)) := by
    refine ae_all_iff.2 fun r => ?_
    rcases eq_or_ne (μ (D (cast r))) 0 with h₀ | h₀
    · exact (measure_eq_zero_iff_ae_notMem.1 h₀).mono fun t ht ht' => absurd ht' ht
    · exact .of_forall fun t _ => pos_iff_ne_zero.2 h₀
  have happrox (x : L → ℝ) {δ : ℝ} (hδ : 0 < δ) :
      ∃ r : L → ℚ, ∀ l, x l < cast r l ∧ cast r l < x l + δ := by
    choose r hr hr' using fun l => exists_rat_btwn (lt_add_of_pos_right (x l) hδ)
    exact ⟨r, fun l => ⟨hr l, hr' l⟩⟩
  have hne : (⋃ k, changes M μ f y k).Nonempty := by
    have : (ae μ).NeBot := ae_neBot.2 (NeZero.ne μ)
    obtain ⟨t, ht⟩ := (hgen (leavers M f)).exists
    obtain ⟨r, hr⟩ := happrox (M.small.endowment t - f t) one_pos
    exact ⟨cast r, Set.mem_iUnion.2 ⟨.inl false, ht r fun l => (hr l).1⟩⟩
  obtain ⟨p, hp₀, hp₁, hp⟩ := MathlibExtras.exists_weights_of_convexHull (C := 0) hne fun v hv => by
    simpa using hf.exists_nonneg hs hl hconv he hmeas hv
  simp only [neg_zero] at hp
  -- The value of a rational change that is a little larger.
  have hvalue {x : L → ℝ} (h : ∀ δ > 0, ∃ r : L → ℝ, 0 ≤ p ⬝ᵥ r ∧ ∀ l, r l < x l + δ) :
      0 ≤ p ⬝ᵥ x := by
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    obtain ⟨r, hr, hr'⟩ := h δ hδ
    have h₂ : p ⬝ᵥ r ≤ p ⬝ᵥ (x + δ • 1) :=
      dotProduct_le_dotProduct_of_nonneg_left (fun l => by simpa using (hr' l).le) hp₀
    rw [dotProduct_add, dotProduct_smul, dotProduct_one, hp₁, smul_eq_mul, mul_one] at h₂
    exact hr.trans h₂
  refine ⟨p, hp₀, hp₁, ⟨?_, fun j x hx hxy => ?_⟩, ?_⟩
  · filter_upwards [hgen (improvers M f)] with t ht x hx hxf
    rw [← sub_nonneg, ← dotProduct_sub]
    refine hvalue fun δ hδ => ?_
    obtain ⟨r, hr⟩ := happrox (x - f t) hδ
    have h₁ (l : L) : x l < (f t + cast r) l := by
      have := (hr l).1
      simp only [Pi.sub_apply, Pi.add_apply] at this ⊢
      linarith
    exact ⟨cast r, hp _ (Set.mem_iUnion.2 ⟨.inl true, ht r ⟨hx.trans fun l => (h₁ l).le,
      (hs t).2 _ _ _ hx (hf₀ t) h₁ hxf⟩⟩), fun l => (hr l).2⟩
  · rw [← sub_nonneg, ← dotProduct_sub]
    refine hp _ (Set.mem_iUnion.2 ⟨.inr j, ?_⟩)
    have : y j + (x - y j) = x := add_sub_cancel _ _
    exact ⟨this.symm ▸ hx, this.symm ▸ hxy⟩
  · filter_upwards [hgen (leavers M f)] with t ht
    rw [← sub_nonneg, ← dotProduct_sub]
    refine hvalue fun δ hδ => ?_
    obtain ⟨r, hr⟩ := happrox (M.small.endowment t - f t) hδ
    exact ⟨cast r, hp _ (Set.mem_iUnion.2 ⟨.inl false, ht r fun l => (hr l).1⟩),
      fun l => (hr l).2⟩

/-- The value of bundles as a continuous linear function. -/
private noncomputable def valueMap (p : L → ℝ) : (L → ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => p ⬝ᵥ x
      map_add' := dotProduct_add p
      map_smul' := fun c x => dotProduct_smul c p x }

private theorem integrable_value {ν : Measure T} {g : T → L → ℝ} (hg : Integrable g ν)
    (p : L → ℝ) :
    Integrable (fun t => p ⬝ᵥ g t) ν ∧ ∫ t, p ⬝ᵥ g t ∂ν = p ⬝ᵥ ∫ t, g t ∂ν :=
  ⟨(valueMap p).integrable_comp hg, (valueMap p).integral_comp_comm hg⟩

/-- **Competitive equilibria are stable**, also with large traders. -/
theorem IsCompetitive.isStable [Fintype J] (he : Integrable M.small.endowment μ) {p : L → ℝ}
    (h : M.IsCompetitive μ p f y) : M.IsStable μ f y := by
  refine ⟨h.1, fun S K hS hpos g z hg₀ hz₀ hg hsum hbetter => ?_⟩
  have h₁ : ∀ᵐ t ∂μ.restrict S, 0 < p ⬝ᵥ g t - p ⬝ᵥ M.small.endowment t := by
    filter_upwards [hbetter.1, ae_restrict_of_ae h.2.1] with t ht ht'
    exact sub_pos.2 (ht'.2 _ (hg₀ t) ht)
  have h₂ (j : J) (hj : j ∈ K) :
      0 < M.weight j * (p ⬝ᵥ z j - p ⬝ᵥ M.large.endowment j) :=
    mul_pos (M.weight_pos j) (sub_pos.2 ((h.2.2 j).2 _ (hz₀ j) (hbetter.2 j hj)))
  have hint := (integrable_value hg p).1.sub (integrable_value he.integrableOn p).1
  have h₃ : ∫ t in S, (p ⬝ᵥ g t - p ⬝ᵥ M.small.endowment t) ∂μ +
      ∑ j ∈ K, M.weight j * (p ⬝ᵥ z j - p ⬝ᵥ M.large.endowment j) = 0 := by
    rw [integral_sub (integrable_value hg p).1 (integrable_value he.integrableOn p).1,
      (integrable_value hg p).2, (integrable_value he.integrableOn p).2]
    have h₄ := congrArg (fun x => p ⬝ᵥ x) hsum
    simp only [dotProduct_add, dotProduct_sum, dotProduct_smul, smul_eq_mul] at h₄
    simp only [mul_sub, sum_sub_distrib]
    linarith
  have h₄ : 0 ≤ ∫ t in S, (p ⬝ᵥ g t - p ⬝ᵥ M.small.endowment t) ∂μ :=
    integral_nonneg_of_ae (h₁.mono fun _ h => h.le)
  rcases K.eq_empty_or_nonempty with rfl | hK
  · rw [sum_empty, add_zero, integral_eq_zero_iff_of_nonneg_ae (h₁.mono fun _ h => h.le) hint]
      at h₃
    have h₅ : ∀ᵐ _t ∂μ.restrict S, False := by
      filter_upwards [h₁, h₃] with t ht ht'
      exact ht.ne' ht'
    rw [eventually_false_iff_eq_bot, ae_eq_bot, Measure.restrict_eq_zero] at h₅
    exact (hpos.resolve_right Finset.not_nonempty_empty).ne' h₅
  · linarith [sum_pos h₂ hK]

/-- For all prices, the large traders together gain exactly what the small traders lose. -/
theorem IsAllocation.sum_gain_eq [Fintype J] (he : Integrable M.small.endowment μ)
    (h : M.IsAllocation μ f y) (p : L → ℝ) :
    ∑ j, M.weight j * (p ⬝ᵥ y j - p ⬝ᵥ M.large.endowment j) =
      ∫ t, (p ⬝ᵥ M.small.endowment t - p ⬝ᵥ f t) ∂μ := by
  have hint {g : T → L → ℝ} (hg : Integrable g μ) := integrable_value hg p
  rw [integral_sub (hint he).1 (hint h.2.2.1).1, (hint he).2, (hint h.2.2.1).2]
  have h₁ := congrArg (fun x => p ⬝ᵥ x) h.2.2.2
  simp only [dotProduct_add, dotProduct_sum, dotProduct_smul, smul_eq_mul] at h₁
  simp only [mul_sub, sum_sub_distrib]
  linarith

/-- **The gain of the large traders.** With the prices of Shitovitz's theorem, the large traders
together do not lose. If there are no large traders, then almost every small trader comes out even,
as in Aumann's theorem.

Reference: Gabszewicz and Shitovitz, *The Core in Imperfectly Competitive Economies* (1992),
§3.1. -/
theorem IsStable.exists_prices_and_gain [Fintype J] [IsFiniteMeasure μ] [NoAtoms μ] [NeZero μ]
    [Nonempty L] (hs : M.small.IsMonotone) (hl : M.large.IsMonotone)
    (hconv : M.HasConvexLargePreferences) (he : Integrable M.small.endowment μ)
    (hmeas : M.small.HasMeasurablePreferences μ) (hf : M.IsStable μ f y) :
    ∃ p : L → ℝ, 0 ≤ p ∧ ∑ l, p l = 1 ∧ M.IsEfficiencyPrice μ p f y ∧
      (∀ᵐ t ∂μ, p ⬝ᵥ f t ≤ p ⬝ᵥ M.small.endowment t) ∧
      0 ≤ ∑ j, M.weight j * (p ⬝ᵥ y j - p ⬝ᵥ M.large.endowment j) ∧
      (IsEmpty J → ∀ᵐ t ∂μ, p ⬝ᵥ f t = p ⬝ᵥ M.small.endowment t) := by
  obtain ⟨p, hp₀, hp₁, hp, hle⟩ := hf.exists_prices hs hl hconv he hmeas
  have hgain := hf.1.sum_gain_eq he p
  refine ⟨p, hp₀, hp₁, hp, hle, ?_, fun hJ => ?_⟩
  · rw [hgain]
    exact integral_nonneg_of_ae (hle.mono fun t ht => sub_nonneg.2 ht)
  · rw [univ_eq_empty, sum_empty] at hgain
    have h₁ := (integral_eq_zero_iff_of_nonneg_ae (hle.mono fun t ht => sub_nonneg.2 ht)
      (((valueMap p).integrable_comp he).sub ((valueMap p).integrable_comp hf.1.2.2.1))).1
      hgain.symm
    filter_upwards [h₁] with t ht
    exact (sub_eq_zero.1 ht).symm

end MixedMarket

end

end GameTheoryLib
