module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Countable

import Mathlib.Algebra.Order.Group.Indicator
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Order.Monotone

/-!
# When a number can describe a preference

A payoff function needs one number for each option. For countably many options, this is possible for
each weak order. For more options, it is not always possible: the lexicographic order of pairs of
real numbers has no utility function. What is missing is a countable set of options that separates
all others. This condition is enough, and it is also necessary. This is a theorem of Cantor.

If some options cannot be compared, then one number cannot describe everything. But with the same
condition, there is still a number that gets larger with each strict preference, and that is equal
for options that are equal in all comparisons.

Here `r x y` means that the player strictly prefers `x` to `y`.

Reference: Fishburn, *Utility and Subjective Probability*, Handbook of Game Theory 2 (1994), ch. 39,
§3. The chapter refers to other sources for the proofs, and the proofs here are our own.
-/

namespace GameTheoryLib

public section

variable {X : Type*} {r : X → X → Prop}

/-- Two options are equal in all comparisons: each third option is better or worse than both, or
cannot be separated from both.

Reference: Fishburn, *Utility and Subjective Probability* (1994), §3, the strong indifference
relation. -/
@[expose] def IsStronglyIndifferent (r : X → X → Prop) (x y : X) : Prop :=
  ∀ z, (¬ r x z ∧ ¬ r z x) ↔ (¬ r y z ∧ ¬ r z y)

/-- The options in `Y` separate all options. If the player prefers `x` to `y`, then some `z` in `Y`
is strictly between them, or is equal to one of them in all comparisons.

Reference: Fishburn, *Utility and Subjective Probability* (1994), §3, order-dense subsets. -/
@[expose] def IsOrderDense (r : X → X → Prop) (Y : Set X) : Prop :=
  ∀ x y, r x y → ∃ z ∈ Y, IsStronglyIndifferent r x z ∨ IsStronglyIndifferent r y z ∨
    (r x z ∧ r z y)

/-- For countably many options, the set of all options is such a set. -/
theorem isOrderDense_univ : IsOrderDense r Set.univ :=
  fun x _ _ => ⟨x, Set.mem_univ x, .inl fun _ => .rfl⟩

private theorem IsStronglyIndifferent.symm {x y : X} (h : IsStronglyIndifferent r x y) :
    IsStronglyIndifferent r y x := fun z => (h z).symm

/-- Options that are equal in all comparisons have the same worse options. -/
private theorem IsStronglyIndifferent.worse (h₀ : ∀ x, ¬ r x x)
    (ht : ∀ x y z, r x y → r y z → r x z) {x y z : X} (h : IsStronglyIndifferent r x y)
    (hxz : r x z) : r y z := by
  have hxy := (h x).1 ⟨h₀ x, h₀ x⟩
  by_contra hyz
  by_cases hzy : r z y
  · exact hxy.2 (ht x z y hxz hzy)
  · exact ((h z).2 ⟨hyz, hzy⟩).1 hxz

/-- Options that are equal in all comparisons have the same better options. -/
private theorem IsStronglyIndifferent.better (h₀ : ∀ x, ¬ r x x)
    (ht : ∀ x y z, r x y → r y z → r x z) {x y z : X} (h : IsStronglyIndifferent r x y)
    (hzx : r z x) : r z y := by
  have hxy := (h x).1 ⟨h₀ x, h₀ x⟩
  by_contra hzy
  by_cases hyz : r y z
  · exact hxy.1 (ht y z x hyz hzx)
  · exact ((h z).2 ⟨hyz, hzy⟩).2 hzx

/-- **Partial orders have a monotone utility function.** Let `r` be a strict partial order, and let
countably many options separate all others. Then there is a function `u` that is larger for better
options, and equal for options that are equal in all comparisons.

Reference: Fishburn, *Utility and Subjective Probability* (1994), Theorem 3.2. -/
theorem IsOrderDense.exists_utility (h₀ : ∀ x, ¬ r x x) (ht : ∀ x y z, r x y → r y z → r x z)
    {Y : Set X} (hY : Y.Countable) (h : IsOrderDense r Y) :
    ∃ u : X → ℝ, (∀ x y, r x y → u y < u x) ∧ ∀ x y, IsStronglyIndifferent r x y → u x = u y := by
  classical
  have := hY.to_subtype
  obtain ⟨e, he⟩ := exists_injective_nat Y
  have hsum (S : Set Y) : Summable (S.indicator fun z : Y => (1 / 2 : ℝ) ^ e z) :=
    (summable_geometric_two.comp_injective he).indicator S
  have hpos (z : Y) : (0 : ℝ) < (1 / 2) ^ e z := by positivity
  let v (S : Set Y) : ℝ := ∑' z, S.indicator (fun z : Y => (1 / 2 : ℝ) ^ e z) z
  have hmono {S T : Set Y} (hST : S ⊆ T) : v S ≤ v T := (hsum S).tsum_le_tsum
    (fun z => Set.indicator_le_indicator_of_subset hST (fun z => (hpos z).le) z) (hsum T)
  have hstrict {S T : Set Y} (hST : S ⊆ T) {z : Y} (hz : z ∈ T) (hz' : z ∉ S) : v S < v T := by
    refine (hsum S).tsum_lt_tsum (i := z)
      (fun z => Set.indicator_le_indicator_of_subset hST (fun z => (hpos z).le) z) ?_ (hsum T)
    rw [Set.indicator_of_mem hz, Set.indicator_of_notMem hz']
    exact hpos z
  -- Count the separating options that are worse, and those that are worse or equal.
  let D (x : X) : Set Y := {z | r x z}
  let E (x : X) : Set Y := {z | r x z ∨ IsStronglyIndifferent r x z}
  refine ⟨fun x => v (D x) + v (E x), fun x y hxy => ?_, fun x y hxy => ?_⟩
  · have hED : E y ⊆ D x := by
      rintro z (hz | hz)
      · exact ht x y z hxy hz
      · exact hz.better h₀ ht hxy
    have hDE (x : X) : D x ⊆ E x := fun z hz => .inl hz
    obtain ⟨z, hz, hxz | hyz | hz'⟩ := h x y hxy
    · have h₁ : v (D y) ≤ v (D x) := hmono ((hDE y).trans hED)
      have h₂ : v (E y) < v (E x) := hstrict (hED.trans (hDE x)) (z := ⟨z, hz⟩) (.inr hxz)
        fun h' => h₀ z (hxz.worse h₀ ht (hED h'))
      exact add_lt_add_of_le_of_lt h₁ h₂
    · have h₁ : v (D y) < v (D x) := hstrict ((hDE y).trans hED) (z := ⟨z, hz⟩)
        (hyz.better h₀ ht hxy) fun h' => h₀ z (hyz.worse h₀ ht h')
      exact add_lt_add_of_lt_of_le h₁ (hmono (hED.trans (hDE x)))
    · have h₁ : v (D y) < v (D x) := hstrict ((hDE y).trans hED) (z := ⟨z, hz⟩) hz'.1 fun h' =>
        h₀ y (ht y z y h' hz'.2)
      exact add_lt_add_of_lt_of_le h₁ (hmono (hED.trans (hDE x)))
  · have hD {x y : X} (hxy : IsStronglyIndifferent r x y) : D x ⊆ D y := fun z hz =>
      hxy.worse h₀ ht hz
    have hE {x y : X} (hxy : IsStronglyIndifferent r x y) : E x ⊆ E y := fun z hz =>
      hz.imp (fun hz => hxy.worse h₀ ht hz) fun hz w => (hxy w).symm.trans (hz w)
    beta_reduce
    rw [(hD hxy).antisymm (hD hxy.symm), (hE hxy).antisymm (hE hxy.symm)]

/-- **The theorem of Cantor.** A preference has a utility function if and only if it is a weak
order and countably many options separate all others. A weak order is asymmetric, and if `x` is
better than `y`, then each `z` is worse than `x` or better than `y`.

Reference: Fishburn, *Utility and Subjective Probability* (1994), Theorem 3.1 and Corollary 3.1. -/
theorem exists_utility_iff : (∃ u : X → ℝ, ∀ x y, r x y ↔ u y < u x) ↔
    (∀ x y, r x y → ¬ r y x) ∧ (∀ x y z, r x y → r x z ∨ r z y) ∧
      ∃ Y : Set X, Y.Countable ∧ IsOrderDense r Y := by
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨fun x y h h' => ((hu x y).1 h).asymm ((hu y x).1 h'), fun x y z h => ?_, ?_⟩
    · rw [hu] at h ⊢
      rw [hu]
      exact (lt_or_ge (u z) (u x)).imp id fun h' => h.trans_le h'
    have hind {x y : X} (h : u x = u y) : IsStronglyIndifferent r x y := fun z => by
      simp only [hu, h]
    -- Take an option between any two rational numbers, and the lower end of each gap.
    let G : Set ℝ := {a | a ∈ Set.range u ∧ ∃ b ∈ Set.range u, a < b ∧ ∀ c ∈ Set.range u,
      ¬ (a < c ∧ c < b)}
    have hG : G.Countable := by
      have hex (a : ℝ) : ∃ b, a ∈ G → b ∈ Set.range u ∧ a < b ∧ ∀ c ∈ Set.range u,
          ¬ (a < c ∧ c < b) := by
        by_cases ha : a ∈ G
        · obtain ⟨-, b, hb⟩ := ha
          exact ⟨b, fun _ => hb⟩
        · exact ⟨a, fun h => absurd h ha⟩
      choose b hb using hex
      refine Set.PairwiseDisjoint.countable_of_Ioo (y := b) (fun a ha c hc hac => ?_)
        fun a ha => (hb a ha).2.1
      refine Set.disjoint_left.2 fun t hta htc => ?_
      rcases lt_or_gt_of_ne hac with h | h
      · exact (hb a ha).2.2 c hc.1 ⟨h, htc.1.trans hta.2⟩
      · exact (hb c hc).2.2 a ha.1 ⟨h, hta.1.trans htc.2⟩
    have hsel (S : Set ℝ) : ∃ Z : Set X, Z.Countable ∧ ((∃ x, u x ∈ S) → ∃ z ∈ Z, u z ∈ S) := by
      by_cases h : ∃ x, u x ∈ S
      · obtain ⟨x, hx⟩ := h
        exact ⟨{x}, Set.countable_singleton x, fun _ => ⟨x, rfl, hx⟩⟩
      · exact ⟨∅, Set.countable_empty, fun h' => absurd h' h⟩
    choose Z hZ hZ' using hsel
    refine ⟨(⋃ q : ℚ × ℚ, Z (Set.Ioo q.1 q.2)) ∪ ⋃ a ∈ G, Z {a},
      (Set.countable_iUnion fun q => hZ _).union (hG.biUnion fun a _ => hZ _), fun x y hxy => ?_⟩
    rw [hu] at hxy
    by_cases hgap : ∃ c, u y < u c ∧ u c < u x
    · obtain ⟨c, hc₁, hc₂⟩ := hgap
      obtain ⟨q₁, hq₁, hq₁'⟩ := exists_rat_btwn hc₁
      obtain ⟨q₂, hq₂, hq₂'⟩ := exists_rat_btwn hc₂
      obtain ⟨z, hz, hz₁, hz₂⟩ := hZ' (Set.Ioo (q₁ : ℝ) q₂) ⟨c, hq₁', hq₂⟩
      exact ⟨z, .inl (Set.mem_iUnion.2 ⟨(q₁, q₂), hz⟩), .inr (.inr ⟨(hu x z).2 (hz₂.trans hq₂'),
        (hu z y).2 (hq₁.trans hz₁)⟩)⟩
    · have hy : u y ∈ G := ⟨⟨y, rfl⟩, u x, ⟨x, rfl⟩, hxy, by
        rintro _ ⟨c, rfl⟩ hc
        exact hgap ⟨c, hc⟩⟩
      obtain ⟨z, hz, hzy⟩ := hZ' {u y} ⟨y, rfl⟩
      exact ⟨z, .inr (Set.mem_biUnion hy hz), .inr (.inl (hind (Set.mem_singleton_iff.1 hzy).symm))⟩
  · rintro ⟨hasymm, hneg, Y, hY, hd⟩
    have h₀ (x : X) : ¬ r x x := fun h => hasymm x x h h
    have ht (x y z : X) (hxy : r x y) (hyz : r y z) : r x z :=
      (hneg x y z hxy).resolve_right fun h => hasymm y z hyz h
    obtain ⟨u, hu, hu'⟩ := hd.exists_utility h₀ ht hY
    refine ⟨u, fun x y => ⟨hu x y, fun h => by_contra fun hxy => ?_⟩⟩
    by_cases hyx : r y x
    · exact h.asymm (hu y x hyx)
    · refine h.ne' (hu' x y fun z => ?_)
      -- Options that cannot be separated are equal in all comparisons.
      have key {x y : X} (hxy : ¬ r x y) (hyx : ¬ r y x) (hz : ¬ r x z ∧ ¬ r z x) :
          ¬ r y z ∧ ¬ r z y :=
        ⟨fun h => (hneg y z x h).elim hyx hz.1, fun h => (hneg z y x h).elim hz.2 hxy⟩
      exact ⟨key hxy hyx, key hyx hxy⟩

/-- **The lexicographic order has no utility function.** Let the player first compare the first
number, and only look at the second one if the first numbers are equal. Then no real numbers can
describe this preference.

Reference: Fishburn, *Utility and Subjective Probability* (1994), §3, p. 1402. -/
theorem not_exists_utility_lex :
    ¬ ∃ u : ℝ × ℝ → ℝ, ∀ x y, (y.1 < x.1 ∨ x.1 = y.1 ∧ y.2 < x.2) ↔ u y < u x := by
  rintro ⟨u, hu⟩
  have h₁ (a : ℝ) : u (a, 0) < u (a, 1) := (hu (a, 1) (a, 0)).1 (.inr ⟨rfl, one_pos⟩)
  have h₂ {a b : ℝ} (hab : a < b) : u (a, 1) < u (b, 0) := (hu (b, 0) (a, 1)).1 (.inl hab)
  have hinj : Function.Injective fun a : ℝ => u (a, 0) := fun a b hab => by
    rcases lt_trichotomy a b with h | h | h
    · exact absurd hab ((h₁ a).trans (h₂ h)).ne
    · exact h
    · exact absurd hab ((h₁ b).trans (h₂ h)).ne'
  -- Each first number gives an own interval, but there is only space for countably many.
  have hcount : (Set.range fun a : ℝ => u (a, 0)).Countable := by
    refine Set.PairwiseDisjoint.countable_of_Ioo
      (y := fun c => u (Function.invFun (fun a : ℝ => u (a, 0)) c, 1)) ?_ ?_
    · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ hab
      refine Set.disjoint_left.2 fun t hta htb => ?_
      simp only [Function.leftInverse_invFun hinj a, Function.leftInverse_invFun hinj b,
        Set.mem_Ioo] at hta htb
      rcases lt_trichotomy a b with h | h | h
      · exact (hta.2.trans (h₂ h)).asymm htb.1
      · exact hab (congrArg (fun a => u (a, 0)) h)
      · exact (htb.2.trans (h₂ h)).asymm hta.1
    · rintro _ ⟨a, rfl⟩
      simp only [Function.leftInverse_invFun hinj a]
      exact h₁ a
  refine Set.not_countable_univ (α := ℝ) ?_
  rw [← Set.image_univ] at hcount
  exact Set.countable_of_injective_of_countable_image hinj.injOn hcount

end

end GameTheoryLib
