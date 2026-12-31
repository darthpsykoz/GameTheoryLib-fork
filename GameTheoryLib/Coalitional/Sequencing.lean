module

public import GameTheoryLib.Coalitional.CostSharing
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Finset.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Sequencing games

Customers wait in a queue. The job of customer `i` takes the time `time i`, and she loses `loss i`
per unit of time until her job is done. The members of a coalition can change their places, but
everybody else must keep the same customers in front.

Let `i` be in front of `j`. If they are neighbours and change their places, they save
`loss j * time i - loss i * time j` together. The best order for a coalition collects all positive
savings of pairs such that the two customers and all customers between them are members.

So the game is a sum of simple games with nonnegative weights. It is convex, and the Shapley value
shares the saving of each pair equally among the pair and all customers between them. If only the
two customers share it, then the result is also in the core.

## Notes

In the source, everybody else must keep the same waiting time. This allows more orders if two jobs
take the same time: two members can then change their places although a customer between them is not
a member. Here the customers in front must stay the same, as in the work of Curiel, Pederzoli and
Tijs.

## References

* `[MSZ20]`, §17.1.6
-/

namespace GameTheoryLib.CoalitionalGame

public section

variable {N : Type*} [Fintype N] [LinearOrder N]

/-- The time until the job of `i` is done if customer `j` has the place `e j`. -/
@[expose]
def completionTime (time : N → ℝ) (e : Equiv.Perm N) (i : N) : ℝ :=
  ∑ j with e j ≤ e i, time j

/-- An order is allowed for a coalition if everybody else keeps the same customers in front.

Reference: `[MSZ20]`, §17.1.6, where everybody else keeps the same waiting time. -/
@[expose]
def IsAdmissibleOrder (S : Finset N) (e : Equiv.Perm N) : Prop :=
  ∀ i ∉ S, ∀ j, e j ≤ e i ↔ j ≤ i

/-- What the members of a coalition save together with a new order. -/
@[expose]
def saving (time loss : N → ℝ) (S : Finset N) (e : Equiv.Perm N) : ℝ :=
  ∑ i ∈ S, loss i * (completionTime time 1 i - completionTime time e i)

/-- What `q.1` and `q.2` save if they change their places, or zero if this does not help. -/
@[expose]
def swapGain (time loss : N → ℝ) (q : N × N) : ℝ :=
  max 0 (loss q.2 * time q.1 - loss q.1 * time q.2)

variable [LocallyFiniteOrder N]

/-- A coalition is worth the positive savings of all pairs for which everybody from the first to the
second customer is a member. See `isGreatest_saving` for the best order.

Reference: `[MSZ20]`, §17.1.6. -/
@[expose]
def sequencingGame (time loss : N → ℝ) : CoalitionalGame N ℝ where
  worth S := ∑ q : N × N with q.1 < q.2 ∧ Finset.Icc q.1 q.2 ⊆ S, swapGain time loss q
  worth_empty := by
    refine Finset.sum_eq_zero fun q hq => absurd ?_ (Finset.notMem_empty q.1)
    obtain ⟨h, h'⟩ := (Finset.mem_filter.1 hq).2
    exact h' (Finset.left_mem_Icc.2 h.le)

/-- The worths of a sequencing game. -/
theorem sequencingGame_worth (time loss : N → ℝ) (S : Finset N) :
    (sequencingGame time loss).worth S =
      ∑ q : N × N with q.1 < q.2 ∧ Finset.Icc q.1 q.2 ⊆ S, swapGain time loss q := rfl

/-! ### The best order -/

omit [LocallyFiniteOrder N] in
private theorem sum_eq_sum_pairs (f : N → N → ℝ) (hf : ∀ i, f i i = 0) :
    ∑ i, ∑ j, f i j = ∑ q : N × N with q.1 < q.2, (f q.1 q.2 + f q.2 q.1) := by
  have h (i j : N) : f i j = (if i < j then f i j else 0) + if j < i then f i j else 0 := by
    rcases lt_trichotomy i j with h | rfl | h
    · simp [h, h.not_gt]
    · simp [hf]
    · simp [h, h.not_gt]
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  simp only [ite_add_zero, Finset.sum_add_distrib]
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => h i j]
  simp only [Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_comm

omit [LocallyFiniteOrder N] in
/-- The saving is the sum over all pairs that change their order. -/
private theorem saving_eq (time loss : N → ℝ) {S : Finset N} {e : Equiv.Perm N}
    (he : IsAdmissibleOrder S e) :
    saving time loss S e = ∑ q : N × N with q.1 < q.2,
      if e q.2 < e q.1 then loss q.2 * time q.1 - loss q.1 * time q.2 else 0 := by
  have h₁ : saving time loss S e =
      ∑ i, loss i * (completionTime time 1 i - completionTime time e i) := by
    refine Finset.sum_subset (Finset.subset_univ S) fun i _ hi => ?_
    have : completionTime time 1 i = completionTime time e i :=
      Finset.sum_congr (Finset.filter_congr fun j _ => (he i hi j).symm) fun _ _ => rfl
    rw [this, sub_self, mul_zero]
  have h₂ (i : N) : loss i * (completionTime time 1 i - completionTime time e i) =
      ∑ j, loss i * ((if j ≤ i then time j else 0) - if e j ≤ e i then time j else 0) := by
    have h₁ : completionTime time 1 i = ∑ j, if j ≤ i then time j else 0 :=
      Finset.sum_filter _ _
    have h₂ : completionTime time e i = ∑ j, if e j ≤ e i then time j else 0 :=
      Finset.sum_filter _ _
    rw [h₁, h₂, ← Finset.mul_sum, Finset.sum_sub_distrib]
  rw [h₁, Finset.sum_congr rfl fun i _ => h₂ i, sum_eq_sum_pairs _ fun i => by simp]
  refine Finset.sum_congr rfl fun q hq => ?_
  have hq := (Finset.mem_filter.1 hq).2
  rcases lt_or_ge (e q.2) (e q.1) with h | h
  · simp only [hq.not_ge, hq.le, h.le, h.not_ge, h, ite_true, ite_false]
    ring
  · have h' : e q.1 < e q.2 := lt_of_le_of_ne h (e.injective.ne hq.ne)
    simp only [hq.not_ge, hq.le, h, h'.not_ge, h'.not_gt, ite_true, ite_false]
    ring

omit [Fintype N] in
/-- In an allowed order, only members with members between them change their order. -/
private theorem IsAdmissibleOrder.Icc_subset {S : Finset N} {e : Equiv.Perm N}
    (he : IsAdmissibleOrder S e) {i j : N} (h : e j < e i) : Finset.Icc i j ⊆ S := by
  intro k hk
  obtain ⟨hik, hkj⟩ := Finset.mem_Icc.1 hk
  by_contra hkS
  have h₁ := (he k hkS i).2 hik
  rcases hkj.eq_or_lt with rfl | hkj
  · exact h₁.not_gt h
  · exact hkj.not_ge ((he k hkS j).1 (h.le.trans h₁))

omit [LocallyFiniteOrder N] [Fintype N] in
private theorem exists_perm [Finite N] {L : Type*} [LinearOrder L] {key : N → L}
    (hkey : Function.Injective key) : ∃ e : Equiv.Perm N, ∀ i j, e i ≤ e j ↔ key i ≤ key j := by
  let := Fintype.ofFinite N
  have hc : (Finset.univ.image key).card = Fintype.card N := by
    rw [Finset.card_image_of_injective _ hkey, Finset.card_univ]
  let a := (Finset.univ.image key).orderIsoOfFin hc
  let b := (Finset.univ : Finset N).orderIsoOfFin Finset.card_univ
  let f : N → N := fun i => b (a.symm ⟨key i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)
  have hf (i j : N) : f i ≤ f j ↔ key i ≤ key j := by
    simp only [f, Subtype.coe_le_coe, OrderIso.le_iff_le, Subtype.mk_le_mk]
  have hinj : Function.Injective f := fun i j h =>
    hkey (le_antisymm ((hf i j).1 h.le) ((hf j i).1 h.ge))
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.1 hinj), hf⟩

omit [Fintype N] in
/-- The first member of the group of neighbours to which `i` belongs. -/
private theorem exists_first [Finite N] (S : Finset N) : ∃ c : N → N,
    (∀ i, c i ≤ i) ∧ ∀ i j, i < j →
    (Finset.Icc i j ⊆ S → c i = c j) ∧ (¬ Finset.Icc i j ⊆ S → i < c j) := by
  classical
  let := Fintype.ofFinite N
  let A (i : N) : Finset N := {k | k ≤ i ∧ (Finset.Icc k i ⊆ S ∨ k = i)}
  have hA (i : N) : (A i).Nonempty := ⟨i, by simp [A]⟩
  have hmem (i : N) := (Finset.mem_filter.1 ((A i).min'_mem (hA i))).2
  refine ⟨fun i => (A i).min' (hA i), fun i => (hmem i).1, fun i j hij =>
    ⟨fun h => ?_, fun h => ?_⟩⟩
  · have hi : i ∈ S := h (Finset.left_mem_Icc.2 hij.le)
    have hj : j ∈ S := h (Finset.right_mem_Icc.2 hij.le)
    refine le_antisymm ?_ ?_
    · rcases le_or_gt ((A j).min' (hA j)) i with hle | hlt
      · refine Finset.min'_le _ _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hle, .inl ?_⟩)
        rcases (hmem j).2 with h' | h'
        · exact (Finset.Icc_subset_Icc_right hij.le).trans h'
        · exact absurd (h' ▸ hle) hij.not_ge
      · exact (hmem i).1.trans hlt.le
    · refine Finset.min'_le _ _ (Finset.mem_filter.2
        ⟨Finset.mem_univ _, (hmem i).1.trans hij.le, .inl fun k hk => ?_⟩)
      obtain ⟨hk₁, hk₂⟩ := Finset.mem_Icc.1 hk
      rcases le_total i k with hik | hki
      · exact h (Finset.mem_Icc.2 ⟨hik, hk₂⟩)
      · rcases (hmem i).2 with h' | h'
        · exact h' (Finset.mem_Icc.2 ⟨hk₁, hki⟩)
        · exact le_antisymm hki (h' ▸ hk₁) ▸ hi
  · by_contra! hle
    rcases (hmem j).2 with h' | h'
    · exact h ((Finset.Icc_subset_Icc_left hle).trans h')
    · exact absurd (h' ▸ hle) hij.not_ge

/-- **The best order.** The worth of a coalition is the largest saving in an allowed order. The
proof sorts neighbours who are members by the loss divided by the time.

Reference: `[MSZ20]`, §17.1.6, where the worth is defined by the best order. -/
theorem isGreatest_saving {time : N → ℝ} (htime : ∀ i, 0 < time i) (loss : N → ℝ) (S : Finset N) :
    IsGreatest (saving time loss S '' {e | IsAdmissibleOrder S e})
      ((sequencingGame time loss).worth S) := by
  have hworth : (sequencingGame time loss).worth S = ∑ q : N × N with q.1 < q.2,
      if Finset.Icc q.1 q.2 ⊆ S then swapGain time loss q else 0 := by
    rw [sequencingGame_worth, ← Finset.filter_filter, Finset.sum_filter]
  rw [hworth]
  constructor
  · obtain ⟨c, hci, hc⟩ := exists_first S
    let key : N → N ×ₗ ℝ ×ₗ N := fun i => toLex (c i, toLex (-(loss i / time i), i))
    have hinj : Function.Injective key := fun i j h => by
      simp only [key, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq] at h
      exact h.2.2
    obtain ⟨e, he⟩ := exists_perm hinj
    have hlt {i j : N} : e i < e j ↔ key i < key j := by
      rw [← not_le, ← not_le, he]
    -- the order of two customers does not change if somebody between them is not a member
    have hout {i j : N} (hij : i < j) (h : ¬ Finset.Icc i j ⊆ S) : e i < e j := by
      rw [hlt, Prod.Lex.toLex_lt_toLex]
      exact .inl ((hci i).trans_lt ((hc i j hij).2 h))
    have hadm : IsAdmissibleOrder S e := fun k hk j => by
      rcases lt_trichotomy j k with h | rfl | h
      · exact ⟨fun _ => h.le, fun _ =>
          (hout h fun h' => hk (h' (Finset.right_mem_Icc.2 h.le))).le⟩
      · simp
      · exact ⟨fun h' => absurd h' (hout h fun h' => hk (h' (Finset.left_mem_Icc.2 h.le))).not_ge,
          fun h' => absurd h' h.not_ge⟩
    refine ⟨e, hadm, ?_⟩
    rw [saving_eq time loss hadm]
    refine Finset.sum_congr rfl fun q hq => ?_
    have hq := (Finset.mem_filter.1 hq).2
    by_cases hS : Finset.Icc q.1 q.2 ⊆ S
    · have hiff : e q.2 < e q.1 ↔ loss q.1 * time q.2 < loss q.2 * time q.1 := by
        rw [hlt, Prod.Lex.toLex_lt_toLex, Prod.Lex.toLex_lt_toLex, (hc _ _ hq).1 hS]
        simp only [lt_irrefl, false_or, true_and, hq.not_gt, and_false, or_false, neg_lt_neg_iff]
        rw [div_lt_div_iff₀ (htime _) (htime _)]
      rw [ite_eq_left hS, swapGain]
      split_ifs with h
      · exact (max_eq_right (sub_nonneg.2 (hiff.1 h).le)).symm
      · exact (max_eq_left (sub_nonpos.2 (not_lt.1 (hiff.not.1 h)))).symm
    · rw [ite_eq_right hS, ite_eq_right (hout hq hS).not_gt]
  · rintro _ ⟨e, he, rfl⟩
    rw [saving_eq time loss he]
    refine Finset.sum_le_sum fun q _ => ?_
    split_ifs with h h' h'
    · exact le_max_right _ _
    · exact absurd (IsAdmissibleOrder.Icc_subset he h) h'
    · exact le_max_left _ _
    · exact le_rfl

/-! ### How to share the savings -/

omit [LocallyFiniteOrder N] [Fintype N] [LinearOrder N] in
/-- No pair has a negative gain. -/
theorem swapGain_nonneg (time loss : N → ℝ) : 0 ≤ swapGain time loss := fun _ => le_max_left _ _

private theorem sequencingGame_eq_dual (time loss : N → ℝ) :
    sequencingGame time loss = (costGame (swapGain time loss) fun q : N × N =>
      if q.1 < q.2 then Finset.Icc q.1 q.2 else ∅).dual := by
  ext S
  rw [dual_costGame_worth, sequencingGame_worth]
  refine Finset.sum_congr (Finset.ext fun q => ?_) fun _ _ => rfl
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  split_ifs with h
  · simp [h, h.le]
  · simp [h]

/-- **Sequencing games are convex.** So the Shapley value is in the core. -/
theorem isConvex_sequencingGame (time loss : N → ℝ) : (sequencingGame time loss).IsConvex := by
  rw [sequencingGame_eq_dual]
  exact isConvex_dual_costGame (swapGain_nonneg time loss)

/-- **The Shapley value** shares the saving of each pair equally among the pair and all customers
between them. -/
theorem shapleyValue_sequencingGame (time loss : N → ℝ) (i : N) :
    (sequencingGame time loss).shapleyValue i =
      ∑ q : N × N with q.1 < q.2 ∧ i ∈ Finset.Icc q.1 q.2,
        swapGain time loss q / (Finset.Icc q.1 q.2).card := by
  rw [sequencingGame_eq_dual, shapleyValue_dual, shapleyValue_costGame, Finset.sum_filter,
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun q _ => ?_
  by_cases h : q.1 < q.2 <;> simp [h]

omit [LocallyFiniteOrder N] in
/-- Every pair shares its saving equally. The customers between them get nothing from it. -/
@[expose]
noncomputable def equalGainSplit (time loss : N → ℝ) (i : N) : ℝ :=
  ∑ q : N × N with q.1 < q.2 ∧ (i = q.1 ∨ i = q.2), swapGain time loss q / 2

/-- If every pair shares its saving equally, then no coalition can do better on its own. -/
theorem equalGainSplit_mem_core (time loss : N → ℝ) :
    equalGainSplit time loss ∈ (sequencingGame time loss).core := by
  have key (S : Finset N) : ∑ i ∈ S, equalGainSplit time loss i = ∑ q : N × N with q.1 < q.2,
      swapGain time loss q / 2 * ((if q.1 ∈ S then 1 else 0) + if q.2 ∈ S then 1 else 0) := by
    simp only [equalGainSplit, ← Finset.filter_filter]
    simp only [Finset.sum_filter (fun q : N × N => _ ∨ _)]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q hq => ?_
    have hne := (Finset.mem_filter.1 hq).2.ne
    have (i : N) : (if i = q.1 ∨ i = q.2 then swapGain time loss q / 2 else 0) =
        (if i = q.1 then swapGain time loss q / 2 else 0) +
          if i = q.2 then swapGain time loss q / 2 else 0 := by
      by_cases h₁ : i = q.1
      · have h₂ : i ≠ q.2 := h₁ ▸ hne
        simp [h₁, hne]
      · simp [h₁]
    simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq', mul_add, mul_ite, mul_one,
      mul_zero]
  refine mem_core.2 ⟨?_, fun S => ?_⟩
  · rw [key, sequencingGame_worth]
    refine Finset.sum_congr (by simp) fun q _ => ?_
    simp only [Finset.mem_univ, ite_true]
    ring
  · rw [key, sequencingGame_worth, ← Finset.filter_filter, Finset.sum_filter]
    refine Finset.sum_le_sum fun q hq => ?_
    have hq := (Finset.mem_filter.1 hq).2
    have h0 := swapGain_nonneg time loss q
    simp only [Pi.zero_apply] at h0
    split_ifs with h h₁ h₂ h₂ h₁ h₂ h₂
    · linarith
    · exact absurd (h (Finset.right_mem_Icc.2 hq.le)) h₂
    · exact absurd (h (Finset.left_mem_Icc.2 hq.le)) h₁
    · exact absurd (h (Finset.left_mem_Icc.2 hq.le)) h₁
    all_goals linarith

end

end GameTheoryLib.CoalitionalGame
