module

public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable

import GameTheoryLib.MathlibExtras.StrongConvexity
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Topology.Order.Compact

/-!
# Best responses to an aggregate

A player with a strongly concave payoff has exactly one best response to each aggregate. It is a
Lipschitz function of the aggregate, and it depends measurably on the player.
-/

namespace GraphonGames

public section

open Filter Set Topology

variable {E : Type*} [NormedAddCommGroup E]

section Concave

variable [NormedSpace ℝ E] {S : Set E} {f g : E → ℝ} {m d : ℝ} {a b : E}

/-- A strongly concave function falls at least quadratically away from a maximizer. -/
theorem add_sq_norm_sub_le_of_isMaxOn (hf : StrongConcaveOn S m f) (ha : a ∈ S)
    (hmax : IsMaxOn f S a) (hb : b ∈ S) : f b + m / 2 * ‖b - a‖ ^ 2 ≤ f a := by
  have h := GameTheoryLib.MathlibExtras.add_sq_norm_sub_le_of_isMinOn (f := -f)
    (K := S) (m := m) hf.neg ha hmax.neg hb
  simp only [Pi.neg_apply] at h
  linarith

/-- If the differences of two strongly concave functions are close, then their maximizers are
close. -/
theorem norm_sub_le_of_isMaxOn (hm : 0 < m) (hd : 0 ≤ d) (hf : StrongConcaveOn S m f)
    (hg : StrongConcaveOn S m g) (ha : a ∈ S) (hb : b ∈ S) (hfa : IsMaxOn f S a)
    (hgb : IsMaxOn g S b) (h : (f a - f b) - (g a - g b) ≤ d * ‖a - b‖) : ‖a - b‖ ≤ d / m := by
  have h₁ := add_sq_norm_sub_le_of_isMaxOn hf ha hfa hb
  have h₂ := add_sq_norm_sub_le_of_isMaxOn hg hb hgb ha
  rw [norm_sub_rev] at h₁
  rcases (norm_nonneg (a - b)).eq_or_lt with h0 | h0
  · rw [← h0]
    positivity
  · rw [le_div_iff₀ hm]
    refine le_of_mul_le_mul_right ?_ h0
    nlinarith

theorem eq_of_isMaxOn (hm : 0 < m) (hf : StrongConcaveOn S m f) (ha : a ∈ S) (hb : b ∈ S)
    (hfa : IsMaxOn f S a) (hfb : IsMaxOn f S b) : a = b := by
  have h := norm_sub_le_of_isMaxOn (d := 0) hm le_rfl hf hf ha hb hfa hfb (by simp)
  rwa [zero_div, norm_le_zero_iff, sub_eq_zero] at h

/-- A continuous strongly concave function on a nonempty closed convex set of a finite-dimensional
space has a maximizer. -/
theorem exists_isMaxOn_of_strongConcaveOn [FiniteDimensional ℝ E] (hm : 0 < m)
    (hS : IsClosed S) (hne : S.Nonempty) (hf : StrongConcaveOn S m f) (hc : ContinuousOn f S) :
    ∃ a ∈ S, IsMaxOn f S a := by
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  obtain ⟨a₀, ha₀⟩ := hne
  have hcomp : IsCompact (S ∩ Metric.closedBall a₀ 1) := (isCompact_closedBall a₀ 1).inter_left hS
  obtain ⟨p, hp, hpmax⟩ := hcomp.exists_isMaxOn ⟨a₀, ha₀, by simp⟩ (hc.mono inter_subset_left)
  set M := f p - f a₀ with hM
  have hM0 : 0 ≤ M := sub_nonneg.mpr (hpmax ⟨ha₀, by simp⟩)
  set r := max 1 (2 * M / m + 1)
  have hcomp' : IsCompact (S ∩ Metric.closedBall a₀ r) := (isCompact_closedBall a₀ r).inter_left hS
  obtain ⟨q, hq, hqmax⟩ := hcomp'.exists_isMaxOn ⟨a₀, ha₀, by simp [r]⟩ (hc.mono inter_subset_left)
  refine ⟨q, hq.1, fun b hb => ?_⟩
  by_cases hbr : b ∈ Metric.closedBall a₀ r
  · exact hqmax ⟨hb, hbr⟩
  refine le_trans (?_ : f b ≤ f a₀) (hqmax ⟨ha₀, by simp [r]⟩)
  rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hbr
  set t := ‖b - a₀‖
  have ht : 1 < t := (le_max_left _ _).trans_lt hbr
  have ht0 : 0 < t := one_pos.trans ht
  have htm : 2 * M / m < t - 1 := by linarith [le_max_right 1 (2 * M / m + 1)]
  have hinv : t⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ht.le
  have hcv := hf.2 hb ha₀ (inv_nonneg.mpr ht0.le) (sub_nonneg.mpr hinv) (add_sub_cancel _ _)
  have hmem : t⁻¹ • b + (1 - t⁻¹) • a₀ ∈ S ∩ Metric.closedBall a₀ 1 := by
    refine ⟨hf.1 hb ha₀ (inv_nonneg.mpr ht0.le) (sub_nonneg.mpr hinv) (add_sub_cancel _ _), ?_⟩
    rw [Metric.mem_closedBall, dist_eq_norm,
      show t⁻¹ • b + (1 - t⁻¹) • a₀ - a₀ = t⁻¹ • (b - a₀) by module, norm_smul, norm_inv,
      Real.norm_of_nonneg ht0.le]
    exact (inv_mul_cancel₀ ht0.ne').le
  have hle := hcv.trans (hpmax hmem)
  simp only [smul_eq_mul] at hle
  have hle' := mul_le_mul_of_nonneg_left hle ht0.le
  have e : t * (t⁻¹ * f b + (1 - t⁻¹) * f a₀ + t⁻¹ * (1 - t⁻¹) * (m / 2 * t ^ 2)) =
      f b + (t - 1) * f a₀ + (t - 1) * t * (m / 2) := by field_simp
  rw [e] at hle'
  rw [div_lt_iff₀ hm] at htm
  nlinarith

end Concave

section Measurable

variable [NormedSpace ℝ E] {α : Type*} [MeasurableSpace α] [MeasurableSpace E] [BorelSpace E]
  {S : α → Set E} {f : α → E → ℝ} {m : ℝ} {b : α → E} {c : ℕ → α → E}

/-- **Maximizers depend measurably on a parameter.** The feasible sets are described by a sequence
of measurable selections that is dense in each of them (a Castaing representation). -/
theorem measurable_of_isMaxOn (hm : 0 < m) (hf : ∀ x, StrongConcaveOn (S x) m (f x))
    (hfc : ∀ x, ContinuousOn (f x) (S x)) (hfm : ∀ n, Measurable fun x => f x (c n x))
    (hc : ∀ n, Measurable (c n)) (hcS : ∀ n x, c n x ∈ S x)
    (hd : ∀ x, S x ⊆ closure (range fun n => c n x)) (hb : ∀ x, b x ∈ S x)
    (hmax : ∀ x, IsMaxOn (f x) (S x) (b x)) : Measurable b := by
  classical
  have hle (x : α) (n : ℕ) : f x (c n x) ≤ f x (b x) := hmax x (hcS n x)
  have hnear (x : α) {ε : ℝ} (hε : 0 < ε) : ∃ n, f x (b x) - ε < f x (c n x) := by
    have h₁ : ∀ᶠ a in 𝓝[S x] b x, f x (b x) - ε < f x a :=
      (hfc x (b x) (hb x)).eventually_const_lt (sub_lt_self _ hε)
    have h₂ : ∃ᶠ a in 𝓝[S x] b x, a ∈ range fun n => c n x := by
      rw [nhdsWithin, frequently_inf_principal]
      exact (mem_closure_iff_frequently.mp (hd x (hb x))).mono fun a ha => by
        obtain ⟨n, rfl⟩ := ha
        exact ⟨hcS n x, n, rfl⟩
    obtain ⟨_, ⟨n, rfl⟩, h⟩ := (h₂.and_eventually h₁).exists
    exact ⟨n, h⟩
  have hsup : (fun x => f x (b x)) = fun x => ⨆ n, f x (c n x) := by
    funext x
    refine le_antisymm (le_of_forall_sub_le fun ε hε => ?_) (ciSup_le (hle x))
    obtain ⟨n, hn⟩ := hnear x hε
    exact hn.le.trans (le_ciSup (f := fun n => f x (c n x)) ⟨_, forall_mem_range.mpr (hle x)⟩ n)
  have hsupm : Measurable fun x => f x (b x) := by
    rw [hsup]
    exact Measurable.iSup hfm
  have hk (k : ℕ) (x : α) : ∃ n, f x (b x) - 1 / ((k : ℝ) + 1) < f x (c n x) :=
    hnear x (by positivity)
  let N (k : ℕ) (x : α) : ℕ := Nat.find (hk k x)
  have hN (k : ℕ) : Measurable (N k) :=
    measurable_find (hk k) fun n => measurableSet_lt (hsupm.sub_const _) (hfm n)
  have hcN (k : ℕ) : Measurable fun x => c (N k x) x :=
    (measurable_from_prod_countable_right (f := fun p : ℕ × α => c p.1 p.2) hc).comp
      ((hN k).prodMk measurable_id)
  refine measurable_of_tendsto_metrizable hcN (tendsto_pi_nhds.mpr fun x => ?_)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsq (k : ℕ) : ‖c (N k x) x - b x‖ ^ 2 ≤ 2 / m * (1 / ((k : ℝ) + 1)) := by
    have h₁ := add_sq_norm_sub_le_of_isMaxOn (hf x) (hb x) (hmax x) (hcS (N k x) x)
    have h₂ : f x (b x) - 1 / ((k : ℝ) + 1) < f x (c (N k x) x) := Nat.find_spec (hk k x)
    rw [div_mul_eq_mul_div, le_div_iff₀ hm]
    nlinarith
  have h0 : Tendsto (fun k : ℕ => ‖c (N k x) x - b x‖ ^ 2) atTop (𝓝 0) :=
    squeeze_zero (fun _ => sq_nonneg _) hsq (by
      simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2 / m))
  have h := (Real.continuous_sqrt.tendsto 0).comp h0
  rw [Real.sqrt_zero] at h
  exact h.congr fun k => Real.sqrt_sq (norm_nonneg _)

end Measurable

end

end GraphonGames
