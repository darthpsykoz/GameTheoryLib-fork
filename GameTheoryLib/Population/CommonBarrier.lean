module

public import GameTheoryLib.Population.PlayingTheField
public import Mathlib.Analysis.Convex.Function

import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-!
# One bound for all mutants

In some conflicts, only the average strategy of the population matters. If the share `1 - ε` uses
`p` and the share `ε` uses `q`, then the payoffs are the same as if everybody uses
`(1 - ε) • p + ε • q`. Let the payoff be linear, or at least convex, in the own strategy.

For each kind of mutants, an evolutionarily stable strategy has a bound on their share. There is
one bound for all mutants in two cases:

* The strategy is a strict equilibrium, and the strategies are the mixtures of finitely many pure
  strategies (`IsStrictEquilibrium.hasUniformInvasionBarrier_ofShort`).
* All strategies are on finitely many lines from `p`
  (`IsEvolutionarilyStable.hasUniformInvasionBarrier_ofShort`). For example, there are only two pure
  strategies (`IsEvolutionarilyStable.hasUniformInvasionBarrier_Icc`).

In general, there is no such bound, even if the payoffs are polynomials. See
`GameTheoryLib.Examples.NoCommonBarrier.not_hasUniformInvasionBarrier`.

Reference: Hammerstein & Selten, *Game Theory and Evolutionary Biology*, Handbook of Game Theory 2
(1994), ch. 28, §4.
-/

namespace GameTheoryLib.FieldGame

public section

open Filter Set
open scoped Topology

/-- A field game in which only the average strategy of the population matters. Here `E r x` is the
payoff of the strategy `r` if the average strategy is `x`.

Reference: Hammerstein & Selten, *Game Theory and Evolutionary Biology* (1994), equation (7), state
substitutability. -/
@[expose] def ofShort {V : Type*} [AddCommGroup V] [Module ℝ V] (P : Set V) (E : V → V → ℝ) :
    FieldGame V where
  strategies := P
  payoff r p q ε := E r ((1 - ε) • p + ε • q)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {P : Set V} {E : V → V → ℝ} {p : V}

private theorem payoff_zero (r q : V) : (ofShort P E).payoff r p q 0 = E r p := by
  simp [ofShort]

/-- **Strict equilibria have a uniform invasion barrier** if the strategies are the mixtures of
finitely many pure strategies, only the average strategy of the population matters, and the payoff
is linear in the own strategy. Here it is enough that it is convex.

Reference: Hammerstein & Selten, *Game Theory and Evolutionary Biology* (1994), Result 7. The second
part says that such a strategy is evolutionarily stable. -/
theorem IsStrictEquilibrium.hasUniformInvasionBarrier_ofShort {s : Finset V}
    (h : (ofShort (convexHull ℝ (s : Set V)) E).IsStrictEquilibrium p)
    (hconv : ∀ x ∈ convexHull ℝ (s : Set V), ConvexOn ℝ (convexHull ℝ (s : Set V)) fun r => E r x)
    (hcont : ∀ r ∈ convexHull ℝ (s : Set V),
      ContinuousWithinAt (E r) (convexHull ℝ (s : Set V)) p) :
    (ofShort (convexHull ℝ (s : Set V)) E).HasUniformInvasionBarrier p := by
  set P := convexHull ℝ (s : Set V)
  have hp : p ∈ P := h.1
  have hsP : (s : Set V) ⊆ P := subset_convexHull ℝ _
  -- Close to `p`, all other pure strategies still earn less.
  have hev : ∀ᶠ x in 𝓝[P] p, ∀ v ∈ s, v ≠ p → E v x < E p x := by
    refine (Finset.eventually_all s).2 fun v hv => ?_
    by_cases hvp : v = p
    · exact Eventually.of_forall fun _ h' => absurd hvp h'
    have h₁ := h.2 v (hsP hv) hvp
    rw [payoff_zero, payoff_zero] at h₁
    exact ((hcont v (hsP hv)).eventually_lt (hcont p hp) h₁).mono fun _ h' _ => h'
  obtain ⟨δ, hδ, hev⟩ := Metric.mem_nhdsWithin_iff.1 hev
  obtain ⟨C, hC⟩ := (isBounded_convexHull.2 s.finite_toSet.isBounded : Bornology.IsBounded P)
    |>.subset_closedBall p
  have hC₀ : 0 ≤ C := by simpa using hC hp
  refine ⟨min 1 (δ / (C + 1)), by positivity, fun q hq hqp ε hε => ?_⟩
  have hε₁ : ε ≤ 1 := (hε.2.trans_le (min_le_left _ _)).le
  have hx : (1 - ε) • p + ε • q ∈ P :=
    convex_convexHull ℝ _ hp hq (sub_nonneg.2 hε₁) hε.1.le (sub_add_cancel 1 ε)
  have hd : dist ((1 - ε) • p + ε • q) p < δ := by
    have h₁ : (1 - ε) • p + ε • q - p = ε • (q - p) := by module
    have h₂ : ‖q - p‖ ≤ C := by simpa [dist_eq_norm] using hC hq
    rw [dist_eq_norm, h₁, norm_smul, Real.norm_of_nonneg hε.1.le]
    have h₃ := (lt_div_iff₀ (by positivity)).1 (hε.2.trans_le (min_le_right _ _))
    nlinarith [hε.1]
  have hpure : ∀ v ∈ s, v ≠ p → E v ((1 - ε) • p + ε • q) < E p ((1 - ε) • p + ε • q) :=
    hev ⟨hd, hx⟩
  change E q _ < E p _
  generalize (1 - ε) • p + ε • q = x at hx hpure
  -- The mutants use another pure strategy than `p` with a positive weight.
  obtain ⟨w, hw₀, hw₁, hwq⟩ := Finset.mem_convexHull'.1 hq
  obtain ⟨v, hv, hvp, hwv⟩ : ∃ v ∈ s, v ≠ p ∧ 0 < w v := by
    by_contra! h'
    refine hqp ?_
    calc q = ∑ v ∈ s, w v • v := hwq.symm
      _ = ∑ v ∈ s, w v • p := Finset.sum_congr rfl fun v hv => by
        by_cases hvp : v = p
        · rw [hvp]
        · rw [(h' v hv hvp).antisymm (hw₀ v hv), zero_smul, zero_smul]
      _ = p := by rw [← Finset.sum_smul, hw₁, one_smul]
  calc E q x = E (∑ v ∈ s, w v • v) x := by rw [hwq]
    _ ≤ ∑ v ∈ s, w v • E v x := (hconv x hx).map_sum_le hw₀ hw₁ fun v hv => hsP hv
    _ < ∑ v ∈ s, w v • E p x := by
      refine Finset.sum_lt_sum (fun v hv => ?_) ⟨v, hv, ?_⟩
      · by_cases hvp : v = p
        · rw [hvp]
        · exact smul_le_smul_of_nonneg_left (hpure v hv hvp).le (hw₀ v hv)
      · exact smul_lt_smul_of_pos_left (hpure v hv hvp) hwv
    _ = E p x := by rw [← Finset.sum_smul, hw₁, one_smul]

/-- Mutants in the same direction have a common bound. -/
private theorem exists_barrier (h : (ofShort P E).IsEvolutionarilyStable p) (hP : Convex ℝ P)
    (hconv : ∀ x ∈ P, ConvexOn ℝ P fun r => E r x)
    (hcont : ∀ r ∈ P, ContinuousWithinAt (E r) P p) {r : V} (hr : r ∈ P) (hrp : r ≠ p) :
    ∃ ε₀ > 0, ∀ t ∈ Ioc (0 : ℝ) 1, ∀ ε ∈ Ioo 0 ε₀,
      (ofShort P E).payoff (p + t • (r - p)) p (p + t • (r - p)) ε <
        (ofShort P E).payoff p p (p + t • (r - p)) ε := by
  have hp : p ∈ P := h.1
  have hmem {ε : ℝ} (hε : ε ∈ Icc (0 : ℝ) 1) : (1 - ε) • p + ε • r ∈ P :=
    hP hp hr (sub_nonneg.2 hε.2) hε.1 (sub_add_cancel 1 ε)
  obtain ⟨ε₀, hε₀, h₀⟩ : ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Ioo 0 ε₀,
      E r ((1 - ε) • p + ε • r) < E p ((1 - ε) • p + ε • r) := by
    have h₁ := h.2.1 r hr
    rcases h₁.eq_or_lt with h₂ | h₂
    · exact h.2.2 r hr hrp h₂
    · rw [payoff_zero, payoff_zero] at h₂
      have h₃ : Tendsto (fun ε : ℝ => (1 - ε) • p + ε • r) (𝓝[>] 0) (𝓝[P] p) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
          exact Continuous.tendsto' (by fun_prop) _ _ (by simp)
        · filter_upwards [Ioo_mem_nhdsGT one_pos] with ε hε using hmem (Ioo_subset_Icc_self hε)
      obtain ⟨ε₀, hε₀, h₄⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
        (h₃.eventually ((hcont r hr).eventually_lt (hcont p hp) h₂))
      exact ⟨ε₀, hε₀, fun ε hε => h₄ hε⟩
  refine ⟨min 1 ε₀, lt_min one_pos hε₀, fun t ht ε hε => ?_⟩
  have h₁ : ε * t < min 1 ε₀ := (mul_le_of_le_one_right hε.1.le ht.2).trans_lt hε.2
  have h₂ : 0 < ε * t := mul_pos hε.1 ht.1
  have hx := hmem ⟨h₂.le, (h₁.trans_le (min_le_left _ _)).le⟩
  have h₃ := h₀ (ε * t) ⟨h₂, h₁.trans_le (min_le_right _ _)⟩
  have h₄ : (1 - ε) • p + ε • (p + t • (r - p)) = (1 - ε * t) • p + (ε * t) • r := by module
  have h₅ : p + t • (r - p) = (1 - t) • p + t • r := by module
  change E _ ((1 - ε) • p + ε • _) < E p ((1 - ε) • p + ε • _)
  rw [h₄, h₅]
  refine ((hconv _ hx).2 hp hr (sub_nonneg.2 ht.2) ht.1.le (sub_add_cancel 1 t)).trans_lt ?_
  simp only [smul_eq_mul]
  nlinarith [ht.1]

/-- **Finitely many directions.** Only the average strategy of the population matters, and the
payoff is linear or convex in the own strategy. Let all strategies be on finitely many lines from
`p`. If `p` is evolutionarily stable, then it has a uniform invasion barrier. -/
theorem IsEvolutionarilyStable.hasUniformInvasionBarrier_ofShort
    (h : (ofShort P E).IsEvolutionarilyStable p) (hP : Convex ℝ P)
    (hconv : ∀ x ∈ P, ConvexOn ℝ P fun r => E r x)
    (hcont : ∀ r ∈ P, ContinuousWithinAt (E r) P p) {R : Set V} (hR : R.Finite) (hRP : R ⊆ P)
    (hline : ∀ q ∈ P, ∃ r ∈ R, ∃ t ∈ Icc (0 : ℝ) 1, q = p + t • (r - p)) :
    (ofShort P E).HasUniformInvasionBarrier p := by
  have hall : ∀ r ∈ R, ∀ᶠ ε₀ in 𝓝[>] (0 : ℝ), r ≠ p → ∀ t ∈ Ioc (0 : ℝ) 1, ∀ ε ∈ Ioo 0 ε₀,
      (ofShort P E).payoff (p + t • (r - p)) p (p + t • (r - p)) ε <
        (ofShort P E).payoff p p (p + t • (r - p)) ε := by
    intro r hr
    by_cases hrp : r = p
    · exact Eventually.of_forall fun _ h' => absurd hrp h'
    obtain ⟨ε₀, hε₀, h₀⟩ := exists_barrier h hP hconv hcont (hRP hr) hrp
    filter_upwards [Ioo_mem_nhdsGT hε₀] with ε₁ hε₁ _ t ht ε hε
    exact h₀ t ht ε ⟨hε.1, hε.2.trans hε₁.2⟩
  obtain ⟨ε₀, h₀, hε₀⟩ := (((eventually_all_finite hR).2 hall).and self_mem_nhdsWithin).exists
  refine ⟨ε₀, hε₀, fun q hq hqp ε hε => ?_⟩
  obtain ⟨r, hr, t, ht, rfl⟩ := hline q hq
  have ht₀ : t ≠ 0 := fun h' => hqp (by rw [h', zero_smul, add_zero])
  have hrp : r ≠ p := fun h' => hqp (by rw [h', sub_self, smul_zero, add_zero])
  exact h₀ r hr hrp t ⟨ht.1.lt_of_ne' ht₀, ht.2⟩ ε hε

/-- **Two pure strategies.** The strategies are numbers between `a` and `b`, for example the
probability of the first of two actions. Only the average matters, and the payoff is linear or
convex in the own strategy. Then every evolutionarily stable strategy has a uniform invasion
barrier. -/
theorem IsEvolutionarilyStable.hasUniformInvasionBarrier_Icc {a b p : ℝ} {E : ℝ → ℝ → ℝ}
    (h : (ofShort (Icc a b) E).IsEvolutionarilyStable p)
    (hconv : ∀ x ∈ Icc a b, ConvexOn ℝ (Icc a b) fun r => E r x)
    (hcont : ∀ r ∈ Icc a b, ContinuousWithinAt (E r) (Icc a b) p) :
    (ofShort (Icc a b) E).HasUniformInvasionBarrier p := by
  have hp : p ∈ Icc a b := h.1
  have hab := hp.1.trans hp.2
  refine h.hasUniformInvasionBarrier_ofShort (convex_Icc a b) hconv hcont (R := {a, b})
    (toFinite _) (insert_subset (left_mem_Icc.2 hab) (singleton_subset_iff.2 (right_mem_Icc.2 hab)))
    fun q hq => ?_
  have key {r : ℝ} (hr : q ∈ segment ℝ p r) : ∃ t ∈ Icc (0 : ℝ) 1, q = p + t • (r - p) := by
    rw [segment_eq_image'] at hr
    obtain ⟨t, ht, rfl⟩ := hr
    exact ⟨t, ht, rfl⟩
  rcases le_total q p with hqp | hqp
  · refine ⟨a, by simp, key ?_⟩
    rw [segment_symm, segment_eq_Icc hp.1]
    exact ⟨hq.1, hqp⟩
  · refine ⟨b, by simp, key ?_⟩
    rw [segment_eq_Icc hp.2]
    exact ⟨hqp, hq.2⟩

end

end GameTheoryLib.FieldGame
