module

public import GameTheoryLib.NormalForm.ContinuousGames
public import GameTheoryLib.NormalForm.PlacesOnLineMarkets

import GameTheoryLib.NormalForm.DiscontinuousMixed
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Random places on a line

Sellers choose places on the line `[0, 1]`, and each customer goes to the nearest seller. Three
sellers have no equilibrium in this game (see `PlacesOnLineCount`): the shares jump if two sellers
meet. This file shows that there is always an equilibrium with random places
(`exists_isNashEquilibrium_measureExtension_placesGame`).

The shares are measurable and add up to `1`. A seller who wants the place `a` has a safe reply: go a
little to the left or a little to the right of `a`, each with probability `1 / 2`. This is almost as
good, because a seller who shares the place `a` gets at most half of the customers there. So the
theorem of `DiscontinuousMixed` applies.
-/

namespace GameTheoryLib

open Finset Filter Function MeasureTheory Topology

variable {N : Type*} [Fintype N]

/-! ### The shares -/

private theorem one_le_card (x : N → ℝ) (i : N) : (1 : ℝ) ≤ #{j | x j = x i} := by
  exact_mod_cast card_pos.2 ⟨i, by simp⟩

public section

/-- The places are real numbers, with the usual topology. -/
instance (i : N) : TopologicalSpace ((placesGame N).strategy i) :=
  inferInstanceAs (TopologicalSpace (Set.Icc (0 : ℝ) 1))

/-- The measurable sets of places are the usual ones. -/
instance (i : N) : MeasurableSpace ((placesGame N).strategy i) :=
  inferInstanceAs (MeasurableSpace (Set.Icc (0 : ℝ) 1))

instance (i : N) : BorelSpace ((placesGame N).strategy i) :=
  inferInstanceAs (BorelSpace (Set.Icc (0 : ℝ) 1))

instance (i : N) : CompactSpace ((placesGame N).strategy i) :=
  inferInstanceAs (CompactSpace (Set.Icc (0 : ℝ) 1))

instance (i : N) : TopologicalSpace.MetrizableSpace ((placesGame N).strategy i) :=
  inferInstanceAs (TopologicalSpace.MetrizableSpace (Set.Icc (0 : ℝ) 1))

instance (i : N) : Nonempty ((placesGame N).strategy i) :=
  inferInstanceAs (Nonempty (Set.Icc (0 : ℝ) 1))

/-- A share is not negative. -/
theorem nearestShare_nonneg (x : N → ℝ) (i : N) : 0 ≤ nearestShare x i :=
  div_nonneg measureReal_nonneg (Nat.cast_nonneg _)

/-- A share is at most `1`. -/
theorem nearestShare_le_one (x : N → ℝ) (i : N) : nearestShare x i ≤ 1 := by
  refine (div_le_self measureReal_nonneg (one_le_card x i)).trans ?_
  have h : {z | z ∈ Set.Icc (0 : ℝ) 1 ∧ ∀ j, |z - x i| ≤ |z - x j|} ⊆ Set.Icc 0 1 :=
    fun _ hz => hz.1
  simpa using measureReal_mono (μ := volume) h (by simp : volume (Set.Icc (0 : ℝ) 1) ≠ ⊤)

/-- The share of a seller is a measurable function of all places. -/
theorem measurable_nearestShare (i : N) : Measurable fun x : N → ℝ => nearestShare x i := by
  classical
  refine Measurable.div ?_ ?_
  · have hs : MeasurableSet {p : (N → ℝ) × ℝ | p.2 ∈ Set.Icc (0 : ℝ) 1 ∧
        ∀ j, |p.2 - p.1 i| ≤ |p.2 - p.1 j|} := by
      simp only [Set.ofPred_and, Set.ofPred_forall]
      refine .inter (measurable_snd (measurableSet_Icc (a := (0 : ℝ)) (b := 1))) ?_
      exact .iInter fun j => measurableSet_le (f := fun p : (N → ℝ) × ℝ => |p.2 - p.1 i|)
        (g := fun p : (N → ℝ) × ℝ => |p.2 - p.1 j|) (by fun_prop) (by fun_prop)
    exact (measurable_measure_prodMk_left (ν := volume) hs).ennreal_toReal
  · have h (x : N → ℝ) : ((#{j | x j = x i} : ℕ) : ℝ) = ∑ j, if x j = x i then 1 else 0 := by
      simp
    simp only [h]
    exact Finset.measurable_sum _ fun j _ => Measurable.ite
      (measurableSet_eq_fun (by fun_prop) (by fun_prop)) measurable_const measurable_const

/-- Each customer goes to some seller: the shares add up to `1`. -/
theorem sum_nearestShare [Nonempty N] (x : N → ℝ) : ∑ i, nearestShare x i = 1 := by
  classical
  let S (i : N) : Set ℝ := {z | z ∈ Set.Icc (0 : ℝ) 1 ∧ ∀ j, |z - x i| ≤ |z - x j|}
  have hS (i : N) : MeasurableSet (S i) := by
    simp only [S, Set.ofPred_and, Set.ofPred_forall]
    refine .inter (measurableSet_Icc (a := (0 : ℝ)) (b := 1)) ?_
    exact .iInter fun j => measurableSet_le (f := fun z : ℝ => |z - x i|)
      (g := fun z : ℝ => |z - x j|) (by fun_prop) (by fun_prop)
  have hfin (i : N) : volume (S i) ≠ ⊤ :=
    measure_ne_top_of_subset (fun _ hz => hz.1) (by simp : volume (Set.Icc (0 : ℝ) 1) ≠ ⊤)
  have h₁ (i : N) : nearestShare x i =
      ∫ z, (S i).indicator (fun _ => (1 : ℝ) / #{j | x j = x i}) z := by
    rw [integral_indicator_const _ (hS i), smul_eq_mul, mul_one_div]
    rfl
  -- Leave out the customers in the middle between two places.
  have hae : ∀ᵐ z : ℝ, ∀ i j, z ≠ (x i + x j) / 2 := by
    rw [ae_all_iff]
    intro i
    rw [ae_all_iff]
    intro j
    exact compl_mem_ae_iff.2 (measure_singleton _)
  have h₂ : (fun z => ∑ i, (S i).indicator (fun _ => (1 : ℝ) / #{j | x j = x i}) z) =ᵐ[volume]
      (Set.Icc (0 : ℝ) 1).indicator fun _ => 1 := by
    filter_upwards [hae] with z hz
    by_cases h01 : z ∈ Set.Icc (0 : ℝ) 1
    · obtain ⟨k, hk⟩ := Finite.exists_min fun j => |z - x j|
      have hiff (i : N) : z ∈ S i ↔ x i = x k := by
        refine ⟨fun h => ?_, fun h => ⟨h01, fun j => by rw [h]; exact hk j⟩⟩
        rcases abs_eq_abs.1 ((h.2 k).antisymm (hk i)) with h' | h'
        · linarith
        · exact absurd (by linarith) (hz i k)
      have hterm (i : N) : (S i).indicator (fun _ => (1 : ℝ) / #{j | x j = x i}) z =
          if x i = x k then (1 : ℝ) / #{j | x j = x k} else 0 := by
        by_cases h : x i = x k
        · rw [Set.indicator_of_mem ((hiff i).2 h), ite_eq_left h, h]
        · rw [Set.indicator_of_notMem (mt (hiff i).1 h), ite_eq_right h]
      rw [Set.indicator_of_mem h01, sum_congr rfl fun i _ => hterm i, ← sum_filter, sum_const,
        nsmul_eq_mul, mul_one_div, div_self]
      exact (zero_lt_one.trans_le (one_le_card x k)).ne'
    · rw [Set.indicator_of_notMem h01]
      exact sum_eq_zero fun i _ => Set.indicator_of_notMem (fun h : z ∈ S i => h01 h.1) _
  simp only [h₁]
  rw [← integral_finsetSum _ fun i _ =>
      (integrable_indicator_iff (hS i)).2 (integrableOn_const (hfin i)),
    integral_congr_ae h₂, integral_indicator_const _ measurableSet_Icc]
  simp

end

/-! ### A step to the side -/

omit [Fintype N] in
/-- Close to `a`, but not at `a`, there is a seller only with a small probability. -/
private theorem exists_small [Finite N] (P : Measure (N → Set.Icc (0 : ℝ) 1))
    [IsProbabilityMeasure P] (a : ℝ) {ε c : ℝ} (hε : 0 < ε) (hc : 0 < c) :
    ∃ d, 0 < d ∧ d ≤ c ∧ P.real {x | ∃ j, (x j : ℝ) ≠ a ∧ |(x j : ℝ) - a| < 2 * d} ≤ ε := by
  let D (d : ℝ) : Set (N → Set.Icc (0 : ℝ) 1) :=
    {x | ∃ j, (x j : ℝ) ≠ a ∧ |(x j : ℝ) - a| < 2 * d}
  have hD (d : ℝ) : MeasurableSet (D d) := by
    simp only [D, Set.ofPred_exists, Set.ofPred_and]
    refine .iUnion fun j => .inter ?_ (measurableSet_lt
      (f := fun x : N → Set.Icc (0 : ℝ) 1 => |(x j : ℝ) - a|) (by fun_prop) measurable_const)
    exact (measurableSet_eq_fun (f := fun x : N → Set.Icc (0 : ℝ) 1 => (x j : ℝ)) (by fun_prop)
      measurable_const).compl
  have hanti : Antitone fun n : ℕ => D (1 / (n + 1)) := by
    intro m n hmn x hx
    obtain ⟨j, hj, h⟩ := hx
    refine ⟨j, hj, h.trans_le ?_⟩
    have := Nat.one_div_le_one_div (α := ℝ) hmn
    linarith
  have hempty : ⋂ n : ℕ, D (1 / (n + 1)) = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro x hx
    rw [Set.mem_iInter] at hx
    -- The sellers who are not at `a` have a positive distance from `a`.
    have hev : ∀ᶠ n : ℕ in atTop, ∀ j, (x j : ℝ) ≠ a →
        2 * (1 / ((n : ℝ) + 1)) < |(x j : ℝ) - a| := by
      rw [eventually_all]
      intro j
      by_cases hj : (x j : ℝ) = a
      · exact .of_forall fun _ h => absurd hj h
      · have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2
        rw [mul_zero] at h
        exact (h.eventually (eventually_lt_nhds (abs_pos.2 (sub_ne_zero.2 hj)))).mono
          fun _ h _ => h
    obtain ⟨n, hn⟩ := hev.exists
    obtain ⟨j, hj, h⟩ := hx n
    exact lt_asymm h (hn j hj)
  have hlim := tendsto_measure_iInter_atTop (μ := P)
    (fun n : ℕ => (hD (1 / (n + 1))).nullMeasurableSet) hanti ⟨0, measure_ne_top _ _⟩
  rw [hempty, measure_empty] at hlim
  have h₁ := hlim.eventually (eventually_lt_nhds (ENNReal.ofReal_pos.2 hε))
  have h₂ := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (eventually_lt_nhds hc)
  obtain ⟨n, hn₁, hn₂⟩ := (h₁.and h₂).exists
  exact ⟨1 / (n + 1), Nat.one_div_pos_of_nat, hn₂.le,
    ENNReal.toReal_le_of_le_ofReal hε.le hn₁.le⟩

variable [DecidableEq N] {x y : N → ℝ} {i : N} {a d : ℝ}

omit [Fintype N] in
private theorem update_mem (hx : ∀ j, x j ∈ Set.Icc (0 : ℝ) 1) (i : N)
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (j : N) : update x i a j ∈ Set.Icc (0 : ℝ) 1 := by
  rcases eq_or_ne j i with rfl | h
  · simpa using ha
  · simpa [h] using hx j

/-- Go a little to the right of `a`. The new share is almost the old right market. If nobody else is
at `a`, then it is almost the old share. -/
private theorem step_right (hx : ∀ j, x j ∈ Set.Icc (0 : ℝ) 1) (hy : ∀ j, y j ∈ Set.Icc (0 : ℝ) 1)
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hd : 0 < d) (had : a + d ≤ 1)
    (hfar : ∀ j, x j = a ∨ 2 * d ≤ |x j - a|) (hxy : ∀ j, |y j - x j| < d / 2) :
    rightMarket (update x i a) i - d ≤ nearestShare (update y i (a + d)) i ∧
      ((∀ j, j ≠ i → x j ≠ a) → nearestShare (update x i a) i - d ≤
        nearestShare (update y i (a + d)) i) := by
  have hx' := update_mem hx i ha
  have hy' := update_mem hy i (a := a + d) ⟨by linarith [ha.1], had⟩
  have hR := (le_rightMarket_iff hx' i _).1 le_rfl
  have hL := (le_leftMarket_iff hx' i _).1 le_rfl
  simp only [update_self] at hR hL
  have hcases (j : N) : |y j - a| < d / 2 ∨ a + 3 * d / 2 < y j ∧ a + 2 * d ≤ x j ∨
      y j < a - 3 * d / 2 ∧ x j ≤ a - 2 * d := by
    have h := abs_lt.1 (hxy j)
    rcases hfar j with h' | h'
    · exact Or.inl (h' ▸ hxy j)
    · rcases le_abs.1 h' with h' | h'
      · exact Or.inr (Or.inl ⟨by linarith, by linarith⟩)
      · exact Or.inr (Or.inr ⟨by linarith, by linarith⟩)
  have hcard : #{j | update y i (a + d) j = update y i (a + d) i} = 1 := by
    rw [card_eq_one]
    refine ⟨i, ?_⟩
    ext j
    simp only [update_self, mem_filter, mem_univ, true_and, mem_singleton]
    refine ⟨fun h => ?_, fun h => by simp [h]⟩
    by_contra hj
    rw [update_of_ne hj] at h
    rcases hcases j with h' | h' | h'
    · linarith [(abs_lt.1 h').2]
    · linarith [h'.1]
    · linarith [h'.1]
  rw [nearestShare_eq (update y i (a + d)), hcard, Nat.cast_one, div_one]
  have h₁ : rightMarket (update x i a) i - d ≤ rightMarket (update y i (a + d)) i := by
    rw [le_rightMarket_iff hy']
    simp only [update_self]
    refine ⟨by linarith [hR.1], fun j hj => ?_⟩
    have hji : j ≠ i := by
      rintro rfl
      simp at hj
    have hRj := hR.2 j
    rw [update_of_ne hji] at hj hRj ⊢
    have h := abs_lt.1 (hxy j)
    rcases hcases j with h' | h' | h'
    · linarith [(abs_lt.1 h').2]
    · linarith [hRj (by linarith [h'.2]), h.1]
    · linarith [h'.1]
  refine ⟨h₁.trans (le_add_of_nonneg_left (leftMarket_nonneg _ _)), fun halone => ?_⟩
  have h₂ : leftMarket (update x i a) i ≤ leftMarket (update y i (a + d)) i := by
    rw [le_leftMarket_iff hy']
    simp only [update_self]
    refine ⟨by linarith [hL.1], fun j hj => ?_⟩
    have hji : j ≠ i := by
      rintro rfl
      simp at hj
    have hLj := hL.2 j
    rw [update_of_ne hji] at hj hLj ⊢
    have h := abs_lt.1 (hxy j)
    rcases hfar j with h' | h'
    · exact absurd h' (halone j hji)
    rcases le_abs.1 h' with h' | h'
    · linarith
    · linarith [hLj (by linarith), h.2]
  have h₃ : nearestShare (update x i a) i ≤
      leftMarket (update x i a) i + rightMarket (update x i a) i := by
    rw [nearestShare_eq]
    exact div_le_self (add_nonneg (leftMarket_nonneg _ _) (rightMarket_nonneg _ _))
      (one_le_card _ i)
  linarith

omit [Fintype N] in
private theorem update_one_sub (x : N → ℝ) (i : N) (a : ℝ) :
    update (fun j => 1 - x j) i (1 - a) = fun j => 1 - update x i a j := by
  funext j
  exact (apply_update (fun _ (r : ℝ) => 1 - r) x i a j).symm

/-- Go a little to the left of `a`. -/
private theorem step_left (hx : ∀ j, x j ∈ Set.Icc (0 : ℝ) 1) (hy : ∀ j, y j ∈ Set.Icc (0 : ℝ) 1)
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hd : 0 < d) (had : d ≤ a)
    (hfar : ∀ j, x j = a ∨ 2 * d ≤ |x j - a|) (hxy : ∀ j, |y j - x j| < d / 2) :
    leftMarket (update x i a) i - d ≤ nearestShare (update y i (a - d)) i ∧
      ((∀ j, j ≠ i → x j ≠ a) → nearestShare (update x i a) i - d ≤
        nearestShare (update y i (a - d)) i) := by
  have hflip {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) : 1 - r ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by linarith [hr.2], by linarith [hr.1]⟩
  have habs (z w : ℝ) : |1 - z - (1 - w)| = |z - w| := by
    rw [show 1 - z - (1 - w) = -(z - w) by ring, abs_neg]
  have h := step_right (x := fun j => 1 - x j) (y := fun j => 1 - y j) (i := i) (a := 1 - a)
    (d := d) (fun j => hflip (hx j)) (fun j => hflip (hy j)) (hflip ha) hd (by linarith)
    (fun j => by
      rw [habs]
      exact (hfar j).imp_left fun h => by rw [h])
    (fun j => by
      rw [habs]
      exact hxy j)
  rw [show 1 - a + d = 1 - (a - d) by ring, update_one_sub, update_one_sub, nearestShare_one_sub,
    nearestShare_one_sub, ← leftMarket_eq] at h
  exact ⟨h.1, fun h' => h.2 fun j hj he => h' j hj (by linarith)⟩

/-! ### Equilibria with random places -/

private theorem hasSafeReplies_placesGame : (placesGame N).HasSafeReplies := by
  intro (μ : N → ProbabilityMeasure (Set.Icc (0 : ℝ) 1)) i (a : Set.Icc (0 : ℝ) 1) ε hε
  have ha := a.2
  -- The step should not leave the line.
  let c : ℝ := min ε (min (if (a : ℝ) = 0 then 1 else a) (if (a : ℝ) = 1 then 1 else 1 - a))
  have hc : 0 < c := by
    refine lt_min hε (lt_min ?_ ?_) <;> split_ifs with h
    · exact one_pos
    · exact ha.1.lt_of_ne (Ne.symm h)
    · exact one_pos
    · exact sub_pos.2 (ha.2.lt_of_ne h)
  obtain ⟨d, hd, hdc, hP⟩ := exists_small
    (ProbabilityMeasure.pi μ : Measure (N → Set.Icc (0 : ℝ) 1)) a hε hc
  have hdε : d ≤ ε := hdc.trans (min_le_left _ _)
  have hd₀ : (a : ℝ) ≠ 0 → d ≤ a := fun h => by
    simpa [h] using hdc.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hd₁ : (a : ℝ) ≠ 1 → a + d ≤ 1 := fun h => by
    have : d ≤ 1 - a := by simpa [h] using hdc.trans ((min_le_right _ _).trans (min_le_right _ _))
    linarith
  suffices h : ∃ ν : ProbabilityMeasure (Set.Icc (0 : ℝ) 1), ∀ x y : N → Set.Icc (0 : ℝ) 1,
      (∀ j, (x j : ℝ) = a ∨ 2 * d ≤ |(x j : ℝ) - a|) → (∀ j, |(y j : ℝ) - x j| < d / 2) →
      nearestShare (update (fun j => (x j : ℝ)) i a) i - d ≤
        ∫ b, nearestShare (update (fun j => (y j : ℝ)) i (b : ℝ)) i
          ∂(ν : Measure (Set.Icc (0 : ℝ) 1)) by
    obtain ⟨ν, hν⟩ := h
    have hpay (x : N → Set.Icc (0 : ℝ) 1) (b : Set.Icc (0 : ℝ) 1) :
        (placesGame N).payoff (StrategicGame.deviate (G := placesGame N) x i b) i =
          nearestShare (update (fun j => (x j : ℝ)) i (b : ℝ)) i := by
      change nearestShare (fun j =>
        ((update x i b : N → Set.Icc (0 : ℝ) 1) j : ℝ)) i = _
      refine congrArg (fun z : N → ℝ => nearestShare z i) (funext fun j => ?_)
      exact apply_update (fun _ (r : Set.Icc (0 : ℝ) 1) => (r : ℝ)) x i b j
    refine ⟨ν, le_trans (measureReal_mono fun (x : N → Set.Icc (0 : ℝ) 1) hx => ?_) hP⟩
    by_contra hfar
    refine hx ?_
    have hfar' (j : N) : (x j : ℝ) = a ∨ 2 * d ≤ |(x j : ℝ) - a| := by
      by_contra h
      push Not at h
      exact hfar ⟨j, h⟩
    have hev : ∀ᶠ y : N → Set.Icc (0 : ℝ) 1 in 𝓝 x, ∀ j, |(y j : ℝ) - x j| < d / 2 := by
      rw [eventually_all]
      intro j
      have hcont : Continuous fun y : N → Set.Icc (0 : ℝ) 1 => |(y j : ℝ) - x j| := by fun_prop
      exact hcont.continuousAt.eventually (eventually_lt_nhds (by simpa using half_pos hd))
    refine Eventually.mono hev fun y hy => ?_
    have := hν x y hfar' hy
    refine le_trans ?_ (this.trans_eq (integral_congr_ae (.of_forall fun b => (hpay y b).symm)))
    rw [hpay]
    linarith
  have hshare (x : N → Set.Icc (0 : ℝ) 1) := nearestShare_eq (update (fun j => (x j : ℝ)) i a) i
  have hdiv (x : N → Set.Icc (0 : ℝ) 1) : nearestShare (update (fun j => (x j : ℝ)) i a) i ≤
      leftMarket (update (fun j => (x j : ℝ)) i a) i +
        rightMarket (update (fun j => (x j : ℝ)) i a) i := by
    rw [hshare]
    exact div_le_self (add_nonneg (leftMarket_nonneg _ _) (rightMarket_nonneg _ _))
      (one_le_card _ i)
  by_cases h₀ : (a : ℝ) = 0
  · -- At the left border, go to the right.
    have h₁ : (a : ℝ) + d ≤ 1 := hd₁ (by rw [h₀]; exact zero_ne_one)
    refine ⟨⟨.dirac ⟨a + d, by linarith [ha.1], h₁⟩, inferInstance⟩, fun x y hfar hxy => ?_⟩
    have h := (step_right (i := i) (fun j => (x j).2) (fun j => (y j).2) ha hd h₁ hfar hxy).1
    have hL := ((le_leftMarket_iff (update_mem (fun j => (x j).2) i ha) i _).1 le_rfl).1
    rw [update_self] at hL
    simp only [ProbabilityMeasure.coe_mk, integral_dirac]
    linarith [hdiv x]
  by_cases h₁ : (a : ℝ) = 1
  · -- At the right border, go to the left.
    refine ⟨⟨.dirac ⟨a - d, by linarith [hd₀ h₀], by linarith⟩, inferInstance⟩,
      fun x y hfar hxy => ?_⟩
    have h := (step_left (i := i) (fun j => (x j).2) (fun j => (y j).2) ha hd (hd₀ h₀) hfar hxy).1
    have hR := ((le_rightMarket_iff (update_mem (fun j => (x j).2) i ha) i _).1 le_rfl).1
    rw [update_self] at hR
    simp only [ProbabilityMeasure.coe_mk, integral_dirac]
    linarith [hdiv x]
  -- Inside, go to the left or to the right with the same probability.
  let l : Set.Icc (0 : ℝ) 1 := ⟨a - d, by linarith [hd₀ h₀], by linarith [ha.2]⟩
  let r : Set.Icc (0 : ℝ) 1 := ⟨a + d, by linarith [ha.1], hd₁ h₁⟩
  have hprob : IsProbabilityMeasure ((2 : ENNReal)⁻¹ • Measure.dirac l +
      (2 : ENNReal)⁻¹ • Measure.dirac r) := by
    refine ⟨?_⟩
    simp [ENNReal.inv_two_add_inv_two]
  refine ⟨⟨_, hprob⟩, fun x y hfar hxy => ?_⟩
  have hint (z : Set.Icc (0 : ℝ) 1) : Integrable
      (fun b : Set.Icc (0 : ℝ) 1 => nearestShare (update (fun j => (y j : ℝ)) i (b : ℝ)) i)
      ((2 : ENNReal)⁻¹ • Measure.dirac z) :=
    (integrable_dirac (by simp)).smul_measure (by simp)
  rw [ProbabilityMeasure.coe_mk, integral_add_measure (hint l) (hint r), integral_smul_measure,
    integral_smul_measure, integral_dirac, integral_dirac]
  have hl := step_left (i := i) (fun j => (x j).2) (fun j => (y j).2) ha hd (hd₀ h₀) hfar hxy
  have hr := step_right (i := i) (fun j => (x j).2) (fun j => (y j).2) ha hd (hd₁ h₁) hfar hxy
  simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul]
  by_cases halone : ∀ j, j ≠ i → (x j : ℝ) ≠ a
  · linarith [hl.2 halone, hr.2 halone]
  · -- Another seller is at `a`, so each seller there has at most half of the market.
    push Not at halone
    obtain ⟨k, hk, hka⟩ := halone
    have hcard : (2 : ℝ) ≤ #{j | update (fun j => (x j : ℝ)) i a j =
        update (fun j => (x j : ℝ)) i a i} := by
      exact_mod_cast one_lt_card.2 ⟨i, by simp, k, by simp [hk, hka], hk.symm⟩
    have hhalf := div_le_div_of_nonneg_left (add_nonneg
      (leftMarket_nonneg (update (fun j => (x j : ℝ)) i a) i)
      (rightMarket_nonneg (update (fun j => (x j : ℝ)) i a) i)) two_pos hcard
    rw [← hshare] at hhalf
    linarith [hl.1, hr.1]

/-- **Random places on a line.** Finitely many sellers choose places on the line `[0, 1]`, and each
customer goes to the nearest seller. Then there is a Nash equilibrium in mixed strategies. This also
holds for three sellers, who have no equilibrium in pure strategies. -/
public theorem exists_isNashEquilibrium_measureExtension_placesGame (N : Type*) [Fintype N]
    [DecidableEq N] : ∃ μ, (placesGame N).measureExtension.IsNashEquilibrium μ := by
  have hm (i : N) : Measurable fun x : (placesGame N).Profile => (placesGame N).payoff x i := by
    have h : Measurable fun (x : N → Set.Icc (0 : ℝ) 1) j => (x j : ℝ) := by fun_prop
    exact (measurable_nearestShare i).comp h
  have hb (x : (placesGame N).Profile) (i : N) : |(placesGame N).payoff x i| ≤ 1 := by
    have h (z : N → ℝ) : |nearestShare z i| ≤ 1 := by
      rw [abs_of_nonneg (nearestShare_nonneg z i)]
      exact nearestShare_le_one z i
    exact h fun j => (show Set.Icc (0 : ℝ) 1 from x j)
  have hsum : Continuous fun x : (placesGame N).Profile => ∑ i, (placesGame N).payoff x i := by
    refine continuous_of_const fun x y => ?_
    rcases isEmpty_or_nonempty N with h | h
    · exact sum_congr rfl fun i _ => h.elim i
    · exact (sum_nearestShare fun j => (show Set.Icc (0 : ℝ) 1 from x j)).trans
        (sum_nearestShare fun j => (show Set.Icc (0 : ℝ) 1 from y j)).symm
  exact hasSafeReplies_placesGame.exists_isNashEquilibrium_measureExtension hm hb hsum

end GameTheoryLib
