module

public import GameTheoryLib.Coalitional.AgendaVoting
public import Mathlib.Basic.Finite.Defs

import Mathlib.Data.Fintype.Basic
import Mathlib.Data.List.Sort

/-!
# Votes on amendments

There is a list of options. The first two meet in a vote, the winner meets the third one, and so on.
In many parliaments, a bill and its amendments are treated in this way. The voters look ahead.

Who can win? Take a set of options without cycles, such that each option outside is defeated by an
option in the set. The best option of such a set wins for some order of the options, and no other
option can win. These options are the Banks set.

It is smaller than the top cycle, which belongs to agendas with any form. In particular, the result
is never worse for all voters than another option. For agendas with any form, this can happen.
-/

namespace GameTheoryLib

public section

variable {A : Type*} {R : A → A → Prop} {a b : A}

/-- The Banks set of a relation. There is a set `Y` without cycles, such that `a` defeats all other
options in `Y`, and each option outside of `Y` is defeated by an option in `Y`.

Reference: Banks, *Strategic aspects of political systems*, in: Handbook of Game Theory 3 (2002),
Section 3, where it is called `B(P)`. -/
@[expose]
def banksSet (R : A → A → Prop) : Set A :=
  {a | ∃ Y : Set A, a ∈ Y ∧ (∀ b ∈ Y, b ≠ a → R a b) ∧
    (∀ x ∈ Y, ∀ y ∈ Y, ∀ z ∈ Y, R x y → R y z → R x z) ∧ ∀ z ∉ Y, ∃ y ∈ Y, R y z}

/-- Option `b` covers option `a`: it defeats `a` and all options that `a` defeats. Then `a` is not
in the Banks set. -/
theorem notMem_banksSet_of_covers (hR : ∀ a b, R a b → ¬ R b a) (hba : R b a)
    (h : ∀ c, R a c → R b c) : a ∉ banksSet R := by
  rintro ⟨Y, ha, htop, -, hout⟩
  have hne : b ≠ a := fun h' => hR _ _ hba (h' ▸ hba)
  by_cases hb : b ∈ Y
  · exact hR _ _ hba (htop b hb hne)
  · obtain ⟨y, hy, hyb⟩ := hout b hb
    by_cases hya : y = a
    · exact hR _ _ hba (hya ▸ hyb)
    · exact hR _ _ hyb (h y (htop y hy hya))

/-- An option that defeats all others is the only one in the Banks set. -/
theorem banksSet_eq_singleton (hR : ∀ a b, R a b → ¬ R b a) (ha : ∀ b, b ≠ a → R a b) :
    banksSet R = {a} := by
  refine Set.eq_singleton_iff_unique_mem.2 ⟨⟨{a}, rfl, by simp, ?_, fun z hz => ?_⟩, fun b hb => ?_⟩
  · rintro _ rfl _ rfl _ rfl h -
    exact h
  · exact ⟨a, rfl, ha z hz⟩
  · by_contra hne
    exact notMem_banksSet_of_covers hR (ha b hne) (fun c hbc => ha c fun h =>
      hR _ _ (ha b hne) (h ▸ hbc)) hb

namespace Agenda

/-- The agenda for votes on amendments. First `x` meets the first option of the list, then the
winner meets the next one, and so on.

Reference: Banks, *Strategic aspects of political systems*, in: Handbook of Game Theory 3 (2002),
Section 3. -/
@[expose]
def amendments (x : A) : List A → Agenda A
  | [] => leaf x
  | y :: l => node (amendments x l) (amendments y l)

/-- The agenda contains exactly the options of the list. Some are at the end of many branches. -/
theorem mem_options_amendments (x : A) (l : List A) :
    b ∈ (amendments x l).options ↔ b ∈ x :: l := by
  induction l generalizing x with
  | nil => simp [amendments, options]
  | cons y l ih =>
    rw [amendments, options, List.mem_append, ih, ih]
    simp only [List.mem_cons]
    tauto

open Classical in
/-- Go through the list from the end, and keep each option that defeats all options kept so far. -/
private noncomputable def chain (R : A → A → Prop) : List A → List A
  | [] => []
  | x :: l => if ∀ y ∈ chain R l, R x y then x :: chain R l else chain R l

private theorem chain_cons_of (l : List A) (h : ∀ y ∈ chain R l, R a y) :
    chain R (a :: l) = a :: chain R l := by
  rw [chain, ite_eq_left h]

private theorem chain_cons_of_not (l : List A) (h : ¬ ∀ y ∈ chain R l, R a y) :
    chain R (a :: l) = chain R l := by
  rw [chain, ite_eq_right h]

private theorem chain_ne_nil (x : A) (l : List A) : chain R (x :: l) ≠ [] := by
  by_cases h : ∀ y ∈ chain R l, R x y
  · simp [chain_cons_of l h]
  · rw [chain_cons_of_not l h]
    exact fun h' => h (by simp [h'])

private theorem pairwise_chain (l : List A) : (chain R l).Pairwise R := by
  induction l with
  | nil => exact .nil
  | cons x l ih =>
    by_cases h : ∀ y ∈ chain R l, R x y
    · rw [chain_cons_of l h]
      exact .cons h ih
    · rwa [chain_cons_of_not l h]

/-- A sorted list has no cycles. -/
private theorem trans_of_pairwise (hR : ∀ a b, R a b → ¬ R b a) {l : List A} (hl : l.Pairwise R)
    {x y z : A} (hx : x ∈ l) (hy : y ∈ l) (hz : z ∈ l) (hxy : R x y) (hyz : R y z) : R x z := by
  induction l with
  | nil => simp at hx
  | cons c l ih =>
    obtain ⟨hc, hl⟩ := List.pairwise_cons.1 hl
    rcases List.mem_cons.1 hy with rfl | hy'
    · rcases List.mem_cons.1 hx with rfl | hx'
      · exact hyz
      · exact absurd hxy (hR _ _ (hc x hx'))
    · rcases List.mem_cons.1 hz with rfl | hz'
      · exact absurd hyz (hR _ _ (hc y hy'))
      · rcases List.mem_cons.1 hx with rfl | hx'
        · exact hc z hz'
        · exact ih hl hx' hy' hz'

/-- Each option of the list that is not kept is defeated by an option that is kept. -/
private theorem exists_rel_of_notMem_chain (hR : ∀ a b, a ≠ b → R a b ∨ R b a) {l : List A}
    (ha : a ∈ l) (ha' : a ∉ chain R l) : ∃ y ∈ chain R l, R y a := by
  induction l with
  | nil => simp at ha
  | cons x l ih =>
    by_cases h : ∀ y ∈ chain R l, R x y
    · rw [chain_cons_of l h] at ha' ⊢
      rw [List.mem_cons, not_or] at ha'
      obtain ⟨y, hy, hya⟩ := ih ((List.mem_cons.1 ha).resolve_left ha'.1) ha'.2
      exact ⟨y, List.mem_cons_of_mem _ hy, hya⟩
    · rw [chain_cons_of_not l h] at ha' ⊢
      rcases List.mem_cons.1 ha with rfl | ha
      · push Not at h
        obtain ⟨y, hy, hay⟩ := h
        exact ⟨y, hy, (hR y a fun h => ha' (h ▸ hy)).resolve_right hay⟩
      · exact ih ha ha'

/-- **The winner.** The winner is the last option that is kept. -/
private theorem head?_chain (hR' : ∀ a b, a ≠ b → R a b ∨ R b a) (hR : ∀ a b, R a b → ¬ R b a)
    (x : A) (l : List A) :
    (chain R (x :: l)).head? = some ((amendments x l).winner R) := by
  induction l generalizing x with
  | nil => simp [chain, amendments, winner]
  | cons y l ih =>
    have hx := ih x
    have hy := ih y
    rw [amendments, winner]
    have hirr (a : A) : ¬ R a a := fun h => hR _ _ h h
    by_cases hyl : ∀ z ∈ chain R l, R y z
    · rw [chain_cons_of l hyl, List.head?_cons, Option.some_inj] at hy
      rw [← hy]
      by_cases hxl : ∀ z ∈ chain R l, R x z
      · rw [chain_cons_of l hxl, List.head?_cons, Option.some_inj] at hx
        rw [← hx]
        by_cases hxy : R x y
        · rw [chain_cons_of, List.head?_cons, ite_eq_right (hR _ _ hxy)]
          rw [chain_cons_of l hyl]
          exact List.forall_mem_cons.2 ⟨hxy, hxl⟩
        · rw [chain_cons_of_not, chain_cons_of l hyl, List.head?_cons]
          · by_cases hne : x = y
            · rw [hne, ite_self]
            · rw [ite_eq_left ((hR' x y hne).resolve_left hxy)]
          · rw [chain_cons_of l hyl]
            exact fun h => hxy (h y List.mem_cons_self)
      · have hmem : (amendments x l).winner R ∈ chain R l := by
          rw [chain_cons_of_not l hxl] at hx
          exact List.mem_of_mem_head? hx
        rw [ite_eq_left (hyl _ hmem), chain_cons_of_not, chain_cons_of l hyl, List.head?_cons]
        rw [chain_cons_of l hyl]
        exact fun h => hxl fun z hz => h z (List.mem_cons_of_mem _ hz)
    · rw [chain_cons_of_not l hyl] at hy
      have hsame : chain R (x :: y :: l) = chain R (x :: l) := by
        rw [chain, chain_cons_of_not l hyl, chain]
      rw [hsame, hx, Option.some_inj]
      have hmem := List.mem_of_mem_head? hy
      refine (ite_eq_right fun h => ?_).symm
      by_cases hxl : ∀ z ∈ chain R l, R x z
      · rw [chain_cons_of l hxl, List.head?_cons, Option.some_inj] at hx
        exact hR _ _ h (hx ▸ hxl _ hmem)
      · rw [chain_cons_of_not l hxl, hy, Option.some_inj] at hx
        exact hirr _ (hx ▸ h)

private theorem chain_eq_self {l : List A} (h : l.Pairwise R) : chain R l = l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    obtain ⟨hx, hl⟩ := List.pairwise_cons.1 h
    rw [chain_cons_of l (by rwa [ih hl]), ih hl]

private theorem chain_append {l l' : List A} (h : ∀ z ∈ l, ∃ y ∈ chain R l', ¬ R z y) :
    chain R (l ++ l') = chain R l' := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    have hl := ih fun z hz => h z (List.mem_cons_of_mem _ hz)
    obtain ⟨y, hy, hxy⟩ := h x List.mem_cons_self
    rw [List.cons_append, chain_cons_of_not _ fun h' => hxy (h' y (hl.symm ▸ hy)), hl]

/-- A finite set without cycles can be sorted. -/
private theorem exists_pairwise_list [Finite A] (hR : ∀ a b, a ≠ b → R a b ∨ R b a) {Y : Set A}
    (hY : ∀ x ∈ Y, ∀ y ∈ Y, ∀ z ∈ Y, R x y → R y z → R x z) :
    ∃ l : List A, l.Nodup ∧ (∀ b, b ∈ l ↔ b ∈ Y) ∧ l.Pairwise R := by
  classical
  have := Fintype.ofFinite A
  let r : Y → Y → Prop := fun x y => x = y ∨ R x y
  have h₁ : Std.Total r := ⟨fun x y => by
    by_cases h : x = y
    · exact .inl (.inl h)
    · exact (hR x y fun h' => h (Subtype.ext h')).imp .inr .inr⟩
  have h₂ : IsTrans Y r := ⟨by
    rintro x y z (rfl | h) (rfl | h')
    exacts [.inl rfl, .inr h', .inr h, .inr (hY _ x.2 _ y.2 _ z.2 h h')]⟩
  let l := (Finset.univ : Finset Y).toList.insertionSort r
  have hnd : l.Nodup := (List.perm_insertionSort r _).nodup_iff.2 (Finset.nodup_toList _)
  refine ⟨l.map Subtype.val, hnd.map Subtype.val_injective, fun b => by simp [l], ?_⟩
  rw [List.pairwise_map]
  exact ((List.pairwise_insertionSort r _).and hnd).imp fun h => h.1.resolve_left h.2

/-- **Votes on amendments lead to the Banks set.** Exactly one of each two options defeats the other
one. An option wins for some order of all options if and only if it is in the Banks set.

Reference: Banks, *Strategic aspects of political systems*, in: Handbook of Game Theory 3 (2002),
Proposition 3, after Banks (1985). -/
theorem exists_winner_amendments_iff [Finite A] (hR : ∀ a b, a ≠ b → R a b ∨ R b a)
    (hR' : ∀ a b, R a b → ¬ R b a) :
    (∃ x l, (x :: l).Nodup ∧ (∀ b, b ∈ x :: l) ∧ (amendments x l).winner R = a) ↔
      a ∈ banksSet R := by
  classical
  have := Fintype.ofFinite A
  constructor
  · rintro ⟨x, l, -, hall, rfl⟩
    have h := head?_chain hR hR' x l
    obtain ⟨t, ht⟩ := List.head?_eq_some_iff.1 h
    have hp := pairwise_chain (R := R) (x :: l)
    refine ⟨{b | b ∈ chain R (x :: l)}, List.mem_of_mem_head? h, fun b hb hne => ?_, ?_,
      fun z hz => exists_rel_of_notMem_chain hR (hall z) hz⟩
    · rw [Set.mem_ofPred_eq, ht] at hb
      rw [ht] at hp
      exact (List.pairwise_cons.1 hp).1 b ((List.mem_cons.1 hb).resolve_left hne)
    · exact fun u hu v hv w hw => trans_of_pairwise hR' hp hu hv hw
  · rintro ⟨Y, ha, htop, htrans, hout⟩
    obtain ⟨c, hc, hcY, hcp⟩ := exists_pairwise_list hR htrans
    let o := (Finset.univ.filter (· ∉ Y)).toList
    have ho (b : A) : b ∈ o ↔ b ∉ Y := by simp [o]
    have hchain : chain R (o ++ c) = c := by
      rw [chain_append, chain_eq_self hcp]
      intro z hz
      obtain ⟨y, hy, hyz⟩ := hout z ((ho z).1 hz)
      exact ⟨y, by rwa [chain_eq_self hcp, hcY], hR' _ _ hyz⟩
    have hnd : (o ++ c).Nodup := List.nodup_append.2 ⟨Finset.nodup_toList _, hc,
      fun x hx y hy h => (ho x).1 hx ((hcY x).1 (h ▸ hy))⟩
    have hall (b : A) : b ∈ o ++ c := by
      rw [List.mem_append, ho, hcY]
      exact (em _).symm
    obtain ⟨x, l, hxl⟩ : ∃ x l, o ++ c = x :: l := List.exists_cons_of_ne_nil
      (List.ne_nil_of_mem (hall a))
    refine ⟨x, l, hxl ▸ hnd, fun b => hxl ▸ hall b, ?_⟩
    have h := head?_chain hR hR' x l
    rw [← hxl, hchain] at h
    obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.1 h
    by_contra hne
    have hw := htop _ ((hcY _).1 List.mem_cons_self) hne
    have ha' := (List.mem_cons.1 ((hcY a).2 ha)).resolve_left (Ne.symm hne)
    exact hR' _ _ hw ((List.pairwise_cons.1 hcp).1 a ha')

end Agenda

/-- If there is an option, then the Banks set is not empty.

Reference: Banks, *Strategic aspects of political systems*, in: Handbook of Game Theory 3 (2002),
Section 3. -/
theorem nonempty_banksSet [Finite A] [Nonempty A] (hR : ∀ a b, a ≠ b → R a b ∨ R b a)
    (hR' : ∀ a b, R a b → ¬ R b a) : (banksSet R).Nonempty := by
  have := Fintype.ofFinite A
  obtain ⟨x, l, h⟩ : ∃ x l, (Finset.univ : Finset A).toList = x :: l :=
    List.exists_cons_of_ne_nil (by simp [Finset.univ_nonempty.ne_empty])
  exact ⟨_, (Agenda.exists_winner_amendments_iff hR hR').1 ⟨x, l, h ▸ Finset.nodup_toList _,
    fun b => h ▸ by simp, rfl⟩⟩

/-- The Banks set is a part of the top cycle: chains of defeats lead from its options to all
others.

Reference: Banks, *Strategic aspects of political systems*, in: Handbook of Game Theory 3 (2002),
Section 3. -/
theorem reflTransGen_of_mem_banksSet (ha : a ∈ banksSet R) (b : A) :
    Relation.ReflTransGen R a b := by
  obtain ⟨Y, -, htop, -, hout⟩ := ha
  have hY (y : A) (hy : y ∈ Y) : Relation.ReflTransGen R a y := by
    by_cases h : y = a
    · exact h ▸ .refl
    · exact .single (htop y hy h)
  by_cases hb : b ∈ Y
  · exact hY b hb
  · obtain ⟨y, hy, hyb⟩ := hout b hb
    exact (hY y hy).tail hyb

namespace CoalitionalGame

variable {N K U : Type*} [Zero K] [One K] {G : CoalitionalGame N K} {u : N → A → U}

/-- **An option in the Banks set is not bad for everybody.** No other option is better for all
voters. Two winning coalitions always have a common member, and no voter is indifferent.

Reference: Banks, *Strategic aspects of political systems*, in: Handbook of Game Theory 3 (2002),
Section 3, footnote 3. -/
theorem not_forall_lt_of_mem_banksSet [Nonempty N] [Preorder U]
    (hG : ∀ S T, G.worth S = 1 → G.worth T = 1 → ∃ i ∈ S, i ∈ T)
    (hR : ∀ a b, a ≠ b → G.Defeats u a b ∨ G.Defeats u b a) (ha : a ∈ banksSet (G.Defeats u))
    (b : A) : ¬ ∀ i, u i a < u i b := by
  intro h
  have hanti (a b : A) (h : G.Defeats u a b) : ¬ G.Defeats u b a := h.asymm hG
  have hba : G.Defeats u b a := by
    have hne : b ≠ a := by
      rintro rfl
      exact lt_irrefl _ (h (Classical.arbitrary N))
    refine (hR b a hne).resolve_right ?_
    rintro ⟨S, hS, hS'⟩
    obtain ⟨i, hi, -⟩ := hG S S hS hS
    exact lt_asymm (h i) (hS' i hi)
  exact notMem_banksSet_of_covers hanti hba
    (fun c ⟨S, hS, hS'⟩ => ⟨S, hS, fun i hi => (hS' i hi).trans (h i)⟩) ha

end CoalitionalGame

end

end GameTheoryLib
