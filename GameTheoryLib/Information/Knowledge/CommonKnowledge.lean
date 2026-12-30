module

public import Mathlib.Order.Setoid.Basic

/-!
# Common knowledge

Every player has a partition of the states of the world and learns only the cell of the true state.
The partitions are equivalence relations: two states are related if the player cannot distinguish
them. A player knows an event if it contains the cell.

An event is common knowledge if everybody knows it, everybody knows that everybody knows it, and so
on. This holds iff the event contains all states that can be reached from the true state, where each
step leads to a state that some player cannot distinguish from the last one.
-/

namespace GameTheoryLib

@[expose] public section

variable {N Ω : Type*}

/-- The states in which a player with the information `r` knows the event `A`.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed., 2020), Definition 9.8. -/
def knowledge (r : Setoid Ω) (A : Set Ω) : Set Ω := {ω | ∀ ω', r ω ω' → ω' ∈ A}

/-- For all lists of players `i, j, …`, player `i` knows that player `j` knows that … the event `A`
occurs. The empty list means that `A` occurs, which each player knows if they know anything.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed., 2020), Definition 9.17. -/
def IsCommonKnowledge (F : N → Setoid Ω) (A : Set Ω) (ω : Ω) : Prop :=
  ∀ l : List N, ω ∈ l.foldr (fun i B => knowledge (F i) B) A

variable {F : N → Setoid Ω} {A B : Set Ω} {ω ω' : Ω}

/-- What a player knows is true. -/
theorem knowledge_subset (r : Setoid Ω) (A : Set Ω) : knowledge r A ⊆ A :=
  fun ω h => h ω (r.refl ω)

/-- A player who knows an event knows its consequences. -/
theorem knowledge_mono (r : Setoid Ω) (h : A ⊆ B) : knowledge r A ⊆ knowledge r B :=
  fun _ hω ω' hω' => h (hω ω' hω')

/-- A player who knows something knows that they know it.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed., 2020), Theorem 9.11. -/
theorem knowledge_knowledge (r : Setoid Ω) (A : Set Ω) :
    knowledge r (knowledge r A) = knowledge r A :=
  (knowledge_subset r _).antisymm fun _ h _ h₁ _ h₂ => h _ (r.trans h₁ h₂)

/-- A player who does not know something knows that they do not know it.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed., 2020), Section 9.1. -/
theorem knowledge_compl_knowledge (r : Setoid Ω) (A : Set Ω) :
    knowledge r (knowledge r A)ᶜ = (knowledge r A)ᶜ :=
  (knowledge_subset r _).antisymm fun _ h _ h₁ h₂ => h fun _ h₃ => h₂ _ (r.trans (r.symm h₁) h₃)

/-- **Common knowledge** at `ω` means that the event contains the class of `ω` for the finest
equivalence relation that is coarser than the information of every player.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed., 2020), Theorem 9.24. -/
theorem isCommonKnowledge_iff : IsCommonKnowledge F A ω ↔ ω ∈ knowledge (⨆ i, F i) A := by
  constructor
  · intro h
    -- States without the claim are never reached.
    let s : Setoid Ω :=
      { r := fun x y => IsCommonKnowledge F A x ↔ IsCommonKnowledge F A y
        iseqv := ⟨fun _ => .rfl, Iff.symm, Iff.trans⟩ }
    have hs : ⨆ i, F i ≤ s := by
      refine iSup_le fun i x y hxy => ⟨fun hx l => ?_, fun hy l => ?_⟩
      · exact hx (i :: l) y hxy
      · exact hy (i :: l) x ((F i).symm hxy)
    exact fun ω' hω' => (hs hω').mp h []
  · intro h l
    suffices h : knowledge (⨆ i, F i) A ⊆ l.foldr (fun i B => knowledge (F i) B) A from h ‹_›
    clear h
    induction l with
    | nil => exact knowledge_subset _ _
    | cons i l ih =>
      rw [← knowledge_knowledge]
      exact (knowledge_mono _ ih).trans fun x hx y hy => hx y (le_iSup F i hy)

/-- Everything that can be reached from the true state is common knowledge.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed., 2020), Corollary 9.25. -/
theorem isCommonKnowledge_class (F : N → Setoid Ω) (ω : Ω) :
    IsCommonKnowledge F {ω' | (⨆ i, F i) ω ω'} ω :=
  isCommonKnowledge_iff.mpr fun _ h => h

theorem IsCommonKnowledge.mono (h : IsCommonKnowledge F A ω) (hAB : A ⊆ B) :
    IsCommonKnowledge F B ω :=
  isCommonKnowledge_iff.mpr (knowledge_mono _ hAB (isCommonKnowledge_iff.mp h))

/-- Two events are both common knowledge iff it is common knowledge that both occur. -/
theorem isCommonKnowledge_inter_iff :
    IsCommonKnowledge F (A ∩ B) ω ↔ IsCommonKnowledge F A ω ∧ IsCommonKnowledge F B ω := by
  simp only [isCommonKnowledge_iff]
  exact ⟨fun h => ⟨fun x hx => (h x hx).1, fun x hx => (h x hx).2⟩,
    fun h x hx => ⟨h.1 x hx, h.2 x hx⟩⟩

/-- If a player cannot distinguish two states, the same events are common knowledge in both.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed., 2020), Theorem 9.23. -/
theorem IsCommonKnowledge.of_rel (h : IsCommonKnowledge F A ω) {i : N} (hω : F i ω ω') :
    IsCommonKnowledge F A ω' :=
  isCommonKnowledge_iff.mpr fun x hx =>
    isCommonKnowledge_iff.mp h x ((⨆ i, F i).trans (le_iSup F i hω) hx)

end

end GameTheoryLib
