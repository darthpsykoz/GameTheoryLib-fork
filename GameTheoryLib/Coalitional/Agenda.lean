module

public import GameTheoryLib.Coalitional.Nakamura
public import Mathlib.Data.List.Nodup
public import Mathlib.Logic.Relation

/-!
# Agendas

A group decides between several options by a sequence of votes with two sides. The plan of these
votes is a tree, the agenda. At each vote, the winner of the left part meets the winner of the right
part. The right side wins if it defeats the left side, and otherwise the left side wins.

Who can win? Let one of each two options defeat the other one. An option can win for some agenda
with all options if and only if chains of defeats lead from it to all other options. These options
are the top cycle. It is enough to use each option once in the agenda. So if all options are in one
cycle, then the person who writes the agenda decides alone.

But if an option defeats all others, then it wins for all agendas that contain it.
-/

namespace GameTheoryLib

public section

variable {A : Type*}

/-- An agenda is a tree of votes. At the end of each branch is an option.

Reference: Moulin, *Social Choice*, in *Handbook of Game Theory* 2 (1994), §3.2. -/
inductive Agenda (A : Type*) where
  /-- Only one option is left. -/
  | leaf (a : A) : Agenda A
  /-- A vote between a left part and a right part. -/
  | node (l r : Agenda A) : Agenda A

namespace Agenda

/-- The options in an agenda, from the left to the right. -/
@[expose]
def options : Agenda A → List A
  | leaf a => [a]
  | node l r => l.options ++ r.options

open Classical in
/-- The winner of an agenda. The winner of the right part has to defeat the winner of the left part.

Reference: Moulin, *Social Choice*, in *Handbook of Game Theory* 2 (1994), §3.2. -/
@[expose]
noncomputable def winner (R : A → A → Prop) : Agenda A → A
  | leaf a => a
  | node l r => if R (r.winner R) (l.winner R) then r.winner R else l.winner R

open Classical in
/-- Add a vote: wherever option `x` is in the agenda, it first has to meet option `y`. -/
@[expose]
noncomputable def challenge (x y : A) : Agenda A → Agenda A
  | leaf a => if a = x then node (leaf y) (leaf x) else leaf a
  | node l r => node (l.challenge x y) (r.challenge x y)

variable {R : A → A → Prop} {a b x y : A}

/-- The winner is one of the options. -/
theorem winner_mem_options (T : Agenda A) : T.winner R ∈ T.options := by
  induction T with
  | leaf a => simp [winner, options]
  | node l r hl hr =>
    rw [winner, options, List.mem_append]
    split_ifs
    exacts [.inr hr, .inl hl]

/-- If `x` defeats `y`, then an additional vote between them does not change the winner. -/
theorem winner_challenge (h : R x y) (T : Agenda A) :
    (T.challenge x y).winner R = T.winner R := by
  induction T with
  | leaf a =>
    rw [challenge]
    split_ifs with ha
    · simp [winner, h, ha]
    · rfl
  | node l r hl hr => rw [challenge, winner, winner, hl, hr]

/-- An agenda does not change if the option is not in it. -/
private theorem challenge_eq (T : Agenda A) (h : x ∉ T.options) : T.challenge x y = T := by
  induction T with
  | leaf a =>
    simp only [options, List.mem_singleton] at h
    exact ite_eq_right (Ne.symm h)
  | node l r hl hr =>
    simp only [options, List.mem_append, not_or] at h
    rw [challenge, hl h.1, hr h.2]

/-- If each option is used at most once, then the additional vote adds exactly one option. -/
theorem options_challenge_perm {T : Agenda A} (hT : T.options.Nodup) (hx : x ∈ T.options) :
    (T.challenge x y).options.Perm (y :: T.options) := by
  induction T with
  | leaf a =>
    simp only [options, List.mem_singleton] at hx
    simp [challenge, options, hx]
  | node l r hl hr =>
    simp only [options, List.mem_append] at hx hT ⊢
    rw [List.nodup_append'] at hT
    rw [challenge, options]
    rcases hx with hx | hx
    · rw [challenge_eq r fun h => hT.2.2 hx h]
      exact (hl hT.1 hx).append_right _
    · rw [challenge_eq l fun h => hT.2.2 h hx]
      exact ((hr hT.2.1 hx).append_left _).trans List.perm_middle

/-- Let one of each two options defeat the other one. Then chains of defeats lead from the winner to
all options in the agenda. -/
theorem reflTransGen_winner (hR : ∀ a b, a ≠ b → R a b ∨ R b a) (T : Agenda A)
    (hb : b ∈ T.options) : Relation.ReflTransGen R (T.winner R) b := by
  induction T with
  | leaf a =>
    rw [options, List.mem_singleton] at hb
    exact hb ▸ .refl
  | node l r hl hr =>
    rw [options, List.mem_append] at hb
    rw [winner]
    split_ifs with h
    · exact hb.elim (fun hb => .head h (hl hb)) hr
    · refine hb.elim hl fun hb => ?_
      by_cases heq : l.winner R = r.winner R
      · exact heq ▸ hr hb
      · exact .head ((hR _ _ heq).resolve_right h) (hr hb)

/-- An option that defeats all others wins for all agendas that contain it. -/
theorem winner_eq_of_forall (hR : ∀ a b, R a b → ¬ R b a) (ha : ∀ b, b ≠ a → R a b)
    (T : Agenda A) (hT : a ∈ T.options) : T.winner R = a := by
  induction T with
  | leaf b =>
    rw [options, List.mem_singleton] at hT
    exact hT.symm
  | node l r hl hr =>
    rw [options, List.mem_append] at hT
    rw [winner]
    rcases hT with h | h
    · rw [hl h]
      refine ite_eq_right fun h' => ?_
      by_cases heq : r.winner R = a
      · exact hR _ _ (heq ▸ h') (heq ▸ h')
      · exact hR _ _ h' (ha _ heq)
    · rw [hr h]
      split_ifs with h'
      · rfl
      · by_contra hne
        exact h' (ha _ hne)

/-- If chains of defeats lead from an option to all others, then it wins for some agenda that uses
each option once. -/
theorem exists_winner_eq [Finite A] (h : ∀ b, Relation.ReflTransGen R a b) :
    ∃ T : Agenda A, T.options.Nodup ∧ (∀ b, b ∈ T.options) ∧ T.winner R = a := by
  classical
  have := Fintype.ofFinite A
  -- As long as an option is missing, there is an agenda with one more option.
  have key (n : ℕ) (hn : n < Fintype.card A) : ∃ T : Agenda A,
      T.options.Nodup ∧ T.options.length = n + 1 ∧ T.winner R = a := by
    induction n with
    | zero => exact ⟨leaf a, by simp [options], by simp [options], rfl⟩
    | succ n ih =>
      obtain ⟨T, hT, hlen, hwin⟩ := ih (by omega)
      obtain ⟨b, hb⟩ : ∃ b, b ∉ T.options := by
        by_contra! hall
        have := Finset.card_le_card (fun b _ => List.mem_toFinset.2 (hall b) :
          Finset.univ ⊆ T.options.toFinset)
        rw [List.toFinset_card_of_nodup hT, Finset.card_univ] at this
        omega
      obtain ⟨x, y, hx, hy, hxy⟩ : ∃ x y, x ∈ T.options ∧ y ∉ T.options ∧ R x y := by
        by_contra! hno
        refine hb ((h b).rec (hwin ▸ T.winner_mem_options) fun {c d} _ hcd hc => ?_)
        by_contra hd
        exact hno c d hc hd hcd
      have hp := options_challenge_perm (y := y) hT hx
      refine ⟨T.challenge x y, hp.nodup_iff.2 (List.nodup_cons.2 ⟨hy, hT⟩), ?_, ?_⟩
      · rw [hp.length_eq, List.length_cons, hlen]
      · rw [winner_challenge hxy, hwin]
  have hpos : 0 < Fintype.card A := Fintype.card_pos_iff.2 ⟨a⟩
  obtain ⟨T, hT, hlen, hwin⟩ := key (Fintype.card A - 1) (by omega)
  refine ⟨T, hT, fun b => ?_, hwin⟩
  have : T.options.toFinset = Finset.univ := by
    rw [← Finset.card_eq_iff_eq_univ, List.toFinset_card_of_nodup hT]
    omega
  exact List.mem_toFinset.1 (this ▸ Finset.mem_univ b)

/-- **The top cycle.** Let one of each two options defeat the other one. An option wins for some
agenda with all options if and only if chains of defeats lead from it to all other options. It is
enough to use each option once. -/
theorem exists_winner_eq_iff [Finite A] (hR : ∀ a b, a ≠ b → R a b ∨ R b a) :
    (∃ T : Agenda A, T.options.Nodup ∧ (∀ b, b ∈ T.options) ∧ T.winner R = a) ↔
      ∀ b, Relation.ReflTransGen R a b := by
  refine ⟨?_, exists_winner_eq⟩
  rintro ⟨T, -, hT, hwin⟩ b
  exact hwin ▸ T.reflTransGen_winner hR (hT b)

/-- If chains of defeats lead from `y` to `x`, then some agenda with `x` and `y` has the winner `y`.
There may be infinitely many options. -/
theorem exists_winner_eq_of_reflTransGen (h : Relation.ReflTransGen R y x) :
    ∃ T : Agenda A, x ∈ T.options ∧ y ∈ T.options ∧ T.winner R = y := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨leaf x, by simp [options], by simp [options], rfl⟩
  | @head a c hac _ ih =>
    obtain ⟨T, hx, -, hwin⟩ := ih
    exact ⟨node T (leaf a), by simp [options, hx], by simp [options], by simp [winner, hwin, hac]⟩

end Agenda

namespace CoalitionalGame

variable {N K U : Type*} [Zero K] [One K] {G : CoalitionalGame N K} {u : N → A → U}

/-- If no voter is indifferent, and a coalition or its complement always wins, then one of each two
options defeats the other one. -/
theorem defeats_or_defeats [LinearOrder U] [Fintype N] [DecidableEq N]
    (hG : ∀ S, G.worth S = 1 ∨ G.worth Sᶜ = 1) (hu : ∀ i, Function.Injective (u i)) {a b : A}
    (hab : a ≠ b) : G.Defeats u a b ∨ G.Defeats u b a := by
  classical
  refine (hG ({i | u i b < u i a} : Finset N)).imp (fun h => ⟨_, h, fun i hi => by simpa using hi⟩)
    fun h => ⟨_, h, fun i hi => ?_⟩
  have : u i a ≤ u i b := by simpa using hi
  exact lt_of_le_of_ne this fun h => hab (hu i h)

/-- If two winning coalitions always have a common member, then two options cannot defeat each
other. -/
theorem Defeats.asymm [Preorder U] (hG : ∀ S T, G.worth S = 1 → G.worth T = 1 → ∃ i ∈ S, i ∈ T)
    {a b : A} (h : G.Defeats u a b) : ¬ G.Defeats u b a := by
  rintro ⟨T, hT, hT'⟩
  obtain ⟨S, hS, hS'⟩ := h
  obtain ⟨i, hi, hi'⟩ := hG S T hS hT
  exact lt_asymm (hS' i hi) (hT' i hi')

end CoalitionalGame

end

end GameTheoryLib
