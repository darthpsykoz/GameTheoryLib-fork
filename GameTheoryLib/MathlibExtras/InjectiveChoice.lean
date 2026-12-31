module

public import Mathlib.SetTheory.Cardinal.Order

import Mathlib.SetTheory.Ordinal.Basic

/-!
# Different elements from large sets

If each set of a family has at least as many elements as the family has members, then we can choose
different elements from all sets. This is a transfinite recursion: at each step, fewer elements are
taken than the next set has.
-/

namespace GameTheoryLib.MathlibExtras

public section

open Cardinal Function

universe u

/-- Choose different elements from a family of sets, if every set is at least as large as the
family. -/
theorem exists_injective_forall_mem {ι α : Type u} {S : ι → Set α} (h : ∀ i, #ι ≤ #(S i)) :
    ∃ f : ι → α, Injective f ∧ ∀ i, f i ∈ S i := by
  classical
  obtain ⟨r, hr, ho⟩ := exists_ord_eq ι
  have hex (i : ι) (g : ∀ j, r j i → α) : ∃ x ∈ S i, ∀ j hj, g j hj ≠ x := by
    by_contra! hc
    have hsub : S i ⊆ Set.range fun j : {j // r j i} => g j j.2 := fun x hx => by
      obtain ⟨j, hj, h'⟩ := hc x hx
      exact ⟨⟨j, hj⟩, h'⟩
    have hlt : #{j // r j i} < #ι := by
      rw [← Ordinal.card_typein]
      exact card_typein_lt i ho
    exact ((h i).trans ((mk_le_mk_of_subset hsub).trans mk_range_le)).not_gt hlt
  let f : ι → α := hr.wf.fix fun i g => (hex i g).choose
  have hf (i : ι) : f i ∈ S i ∧ ∀ j, r j i → f j ≠ f i := by
    have h' : f i = (hex i fun j _ => f j).choose := hr.wf.fix_eq _ i
    rw [h']
    exact (hex i fun j _ => f j).choose_spec
  refine ⟨f, fun i j hij => ?_, fun i => (hf i).1⟩
  exact hr.trichotomous i j (fun h' => (hf j).2 i h' hij) fun h' => (hf i).2 j h' hij.symm

end

end GameTheoryLib.MathlibExtras
