module

public import GameTheoryLib.NormalForm.Basic
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Set.Basic

import Mathlib.Data.Fintype.Lattice
import Mathlib.Tactic.Push

/-!
# Rules of a game that lead to a goal

A planner wants a good outcome, but which outcomes are good depends on the payoffs of the players.
The players know these payoffs, and the planner does not. So the planner writes the rules of a game:
which messages each player can send, and which outcome follows. The planner succeeds if, for all
payoffs that are possible, the outcomes of the Nash equilibria are exactly the good outcomes.

Maskin's theorem says when this is possible. The goal has to be *monotonic*: a good outcome stays
good if no player starts to like another outcome better than it. With three or more players, this is
also enough if no single player has a *veto*: an outcome is good if it is best for all players but
one.

A state `θ` stands for the payoffs that the planner does not know. In state `θ`, player `i` values
the outcome `a` at `v θ i a`.
-/

namespace GameTheoryLib

@[expose] public section

/-- The rules of a game without the payoffs: the messages of each player, and the outcome that
follows from all messages. -/
structure Mechanism (N A : Type*) where
  /-- The messages that each player can send. -/
  message : N → Type*
  /-- The outcome that follows from the messages. -/
  outcome : (∀ i, message i) → A

variable {N A U Θ : Type*}

/-- The game that the players play under the rules `M` if player `i` values the outcome `a` at
`v i a`. -/
def Mechanism.game (M : Mechanism N A) (v : N → A → U) : StrategicGame N U where
  strategy := M.message
  payoff m i := v i (M.outcome m)

/-- The rules `M` implement the goal `F` if, in every state, the outcomes of the Nash equilibria are
exactly the good outcomes. Only pure equilibria are considered.

Reference: Palfrey, *Implementation Theory*, in *Handbook of Game Theory* 3 (2002), §2.1. -/
def Mechanism.Implements [DecidableEq N] [LE U] (M : Mechanism N A) (v : Θ → N → A → U)
    (F : Θ → Set A) : Prop :=
  ∀ θ a, a ∈ F θ ↔ ∃ m, (M.game (v θ)).IsNashEquilibrium m ∧ M.outcome m = a

/-- A goal is monotonic if a good outcome `a` stays good in every state in which each player still
likes `a` at least as much as all outcomes that were not better than `a` before.

Reference: Palfrey, *Implementation Theory*, in *Handbook of Game Theory* 3 (2002), Definition 6. -/
def IsMaskinMonotonic [LE U] (v : Θ → N → A → U) (F : Θ → Set A) : Prop :=
  ∀ θ θ' a, a ∈ F θ → (∀ i b, v θ i b ≤ v θ i a → v θ' i b ≤ v θ' i a) → a ∈ F θ'

/-- No player has a veto if an outcome is good whenever it is best for all players but one.

Reference: Palfrey, *Implementation Theory*, in *Handbook of Game Theory* 3 (2002), Definition 8. -/
def HasNoVetoPower [LE U] (v : Θ → N → A → U) (F : Θ → Set A) : Prop :=
  ∀ θ a i, (∀ j, j ≠ i → ∀ b, v θ j b ≤ v θ j a) → a ∈ F θ

/-- **Only monotonic goals can be implemented.** Take an equilibrium with the outcome `a`. If no
player starts to like another outcome better than `a`, then it is still an equilibrium.

Reference: Palfrey, *Implementation Theory*, in *Handbook of Game Theory* 3 (2002), Theorem 7
(Maskin). -/
theorem Mechanism.Implements.isMaskinMonotonic [DecidableEq N] [LE U] {M : Mechanism N A}
    {v : Θ → N → A → U} {F : Θ → Set A} (h : M.Implements v F) : IsMaskinMonotonic v F := by
  intro θ θ' a ha hle
  obtain ⟨m, hm, rfl⟩ := (h θ a).1 ha
  exact (h θ' _).2 ⟨m, fun i b => hle i _ (hm i b), rfl⟩

/-- What one player says to the planner in Maskin's rules: a state, an outcome and a number. -/
abbrev MaskinMessage (Θ A : Type*) := Θ × A × ℕ

namespace MaskinMessage

/-- All players but `j` send the same message `x`. It names a state and an outcome that is good in
this state, and its number is zero. -/
def AgreeExcept (F : Θ → Set A) (m : N → MaskinMessage Θ A) (j : N) (x : MaskinMessage Θ A) :
    Prop :=
  x.2.1 ∈ F x.1 ∧ x.2.2 = 0 ∧ ∀ i, i ≠ j → m i = x

/-- Some player sends the highest number. -/
theorem exists_winner [Finite N] [Nonempty N] (m : N → MaskinMessage Θ A) :
    ∃ i, ∀ j, (m j).2.2 ≤ (m i).2.2 :=
  Finite.exists_max fun i => (m i).2.2

open Classical in
/-- The outcome in Maskin's rules. If all players but `j` agree, then `j` receives the outcome that
`j` asks for, but only if it is not better for `j` than the agreed one in the agreed state.
Otherwise the result is the agreed outcome. If there is no such agreement, then a player with the
highest number chooses. -/
noncomputable def outcome [Finite N] [Nonempty N] [LE U] (v : Θ → N → A → U) (F : Θ → Set A)
    (m : N → MaskinMessage Θ A) : A :=
  if h : ∃ p : N × MaskinMessage Θ A, AgreeExcept F m p.1 p.2 then
    if v h.choose.2.1 h.choose.1 (m h.choose.1).2.1 ≤ v h.choose.2.1 h.choose.1 h.choose.2.2.1 then
      (m h.choose.1).2.1
    else h.choose.2.2.1
  else (m (exists_winner m).choose).2.1

variable {F : Θ → Set A} {m : N → MaskinMessage Θ A} {i j : N} {x y : MaskinMessage Θ A}

private theorem AgreeExcept.eq [Fintype N] (h3 : 3 ≤ Fintype.card N) (hx : AgreeExcept F m i x)
    (hy : AgreeExcept F m j y) : x = y := by
  classical
  obtain ⟨k, hk⟩ : ∃ k, k ∉ ({i, j} : Finset N) := by
    by_contra! hall
    have := Finset.card_le_card (fun k _ => hall k : (Finset.univ : Finset N) ⊆ {i, j})
    have h2 := Finset.card_le_two (a := i) (b := j)
    rw [Finset.card_univ] at this
    omega
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
  rw [← hx.2.2 k hk.1, ← hy.2.2 k hk.2]

open Classical in
private theorem AgreeExcept.outcome_eq [Fintype N] [Nonempty N] [LE U] {v : Θ → N → A → U}
    (h3 : 3 ≤ Fintype.card N) (h : AgreeExcept F m j x) :
    outcome v F m = if v x.1 j (m j).2.1 ≤ v x.1 j x.2.1 then (m j).2.1 else x.2.1 := by
  have hex : ∃ p : N × MaskinMessage Θ A, AgreeExcept F m p.1 p.2 := ⟨(j, x), h⟩
  have hc := hex.choose_spec
  rw [outcome, dite_eq_left hex]
  have hx := hc.eq h3 h
  rw [hx] at hc ⊢
  by_cases hj : hex.choose.1 = j
  · rw [hj]
  · rw [h.2.2 _ hj, hc.2.2 j (Ne.symm hj), ite_self, ite_self]

/-- A player who does not face an agreement of all others can enforce every outcome. -/
private theorem exists_outcome_eq [DecidableEq N] [Finite N] [Nonempty N] [LE U]
    (v : Θ → N → A → U) (h : ∀ x, ¬ AgreeExcept F m i x) (b : A) :
    ∃ y, outcome v F (Function.update m i y) = b := by
  obtain ⟨k, hk⟩ := exists_winner m
  refine ⟨((m i).1, b, (m k).2.2 + 1), ?_⟩
  have hno : ¬ ∃ p : N × MaskinMessage Θ A,
      AgreeExcept F (Function.update m i ((m i).1, b, (m k).2.2 + 1)) p.1 p.2 := by
    rintro ⟨⟨l, x⟩, hx⟩
    by_cases hl : l = i
    · subst hl
      refine h x ⟨hx.1, hx.2.1, fun r hr => ?_⟩
      simpa [Function.update_of_ne hr] using hx.2.2 r hr
    · have h1 := hx.2.2 i (Ne.symm hl)
      have h2 := hx.2.1
      simp only [Function.update_self] at h1
      simp [← h1] at h2
  rw [outcome, dite_eq_right hno]
  have hw := (exists_winner (Function.update m i ((m i).1, b, (m k).2.2 + 1))).choose_spec i
  by_cases he : (exists_winner (Function.update m i ((m i).1, b, (m k).2.2 + 1))).choose = i
  · rw [he, Function.update_self]
  · rw [Function.update_self, Function.update_of_ne he] at hw
    have := hk (exists_winner (Function.update m i ((m i).1, b, (m k).2.2 + 1))).choose
    simp only at hw
    omega

/-- If no player can improve the result in state `θ`, then it is good in this state. -/
private theorem outcome_mem [Fintype N] [Nonempty N] [DecidableEq N] [Preorder U]
    {v : Θ → N → A → U} (h3 : 3 ≤ Fintype.card N) (hF : IsMaskinMonotonic v F)
    (hv : HasNoVetoPower v F) {θ : Θ}
    (hm : ∀ i x, v θ i (outcome v F (Function.update m i x)) ≤ v θ i (outcome v F m)) :
    outcome v F m ∈ F θ := by
  have hbest (i : N) (hi : ∀ x, ¬ AgreeExcept F m i x) (b : A) :
      v θ i b ≤ v θ i (outcome v F m) := by
    obtain ⟨y, hy⟩ := exists_outcome_eq v hi b
    simpa [hy] using hm i y
  by_cases hall : ∃ j x, AgreeExcept F m j x
  · obtain ⟨j, x, hx⟩ := hall
    by_cases hj : m j = x
    · have hout : outcome v F m = x.2.1 := by
        rw [hx.outcome_eq h3, hj, ite_self]
      rw [hout]
      refine hF x.1 θ _ hx.1 fun i b hb => ?_
      have h1 := hm i (x.1, b, 0)
      have h2 : AgreeExcept F (Function.update m i (x.1, b, 0)) i x :=
        ⟨hx.1, hx.2.1, fun k hk => by
          rw [Function.update_of_ne hk]
          by_cases hkj : k = j
          · rw [hkj, hj]
          · exact hx.2.2 k hkj⟩
      rw [h2.outcome_eq h3, Function.update_self, ite_eq_left hb, hout] at h1
      exact h1
    · refine hv θ _ j fun i hi => hbest i fun y hy => hj ?_
      rw [hy.2.2 j (Ne.symm hi), hy.eq h3 hx]
  · push Not at hall
    exact hv θ _ (Classical.arbitrary N) fun i _ => hbest i (hall i)

end MaskinMessage

/-- Maskin's rules for the goal `F`. Every player names a state, an outcome and a number. -/
noncomputable def maskinMechanism [Finite N] [Nonempty N] [LE U] (v : Θ → N → A → U)
    (F : Θ → Set A) : Mechanism N A where
  message _ := MaskinMessage Θ A
  outcome := MaskinMessage.outcome v F

open MaskinMessage in
/-- **Maskin's theorem.** With three or more players, a monotonic goal can be implemented if no
player has a veto.

Reference: Palfrey, *Implementation Theory*, in *Handbook of Game Theory* 3 (2002), Theorem 9
(Maskin; the rules are due to Repullo and others). -/
theorem IsMaskinMonotonic.implements_maskinMechanism [Fintype N] [Nonempty N] [DecidableEq N]
    [Preorder U] {v : Θ → N → A → U} {F : Θ → Set A} (h3 : 3 ≤ Fintype.card N)
    (hF : IsMaskinMonotonic v F) (hv : HasNoVetoPower v F) :
    (maskinMechanism v F).Implements v F := by
  classical
  intro θ a
  constructor
  · intro ha
    have hag (j : N) (m : N → MaskinMessage Θ A) (hm : ∀ i, i ≠ j → m i = (θ, a, 0)) :
        AgreeExcept F m j (θ, a, 0) := ⟨ha, rfl, hm⟩
    obtain ⟨j₀⟩ := ‹Nonempty N›
    have hout : outcome v F (fun _ : N => (θ, a, 0)) = a := by
      rw [(hag j₀ _ fun _ _ => rfl).outcome_eq h3]
      simp
    refine ⟨fun _ => (θ, a, 0), fun j x => ?_, hout⟩
    change v θ j (outcome v F (Function.update (fun _ => (θ, a, 0)) j x)) ≤
      v θ j (outcome v F fun _ => (θ, a, 0))
    rw [hout, (hag j _ fun i hi => Function.update_of_ne hi _ _).outcome_eq h3]
    split_ifs with hle
    · exact hle
    · exact le_rfl
  · rintro ⟨m, hm, rfl⟩
    exact outcome_mem h3 hF hv hm

universe uN uA uU uΘ in
/-- With three or more players and a goal without a veto, some rules implement the goal if and only
if it is monotonic. -/
theorem exists_implements_iff_isMaskinMonotonic {N : Type uN} {A : Type uA} {U : Type uU}
    {Θ : Type uΘ} [Fintype N] [DecidableEq N] [Preorder U] {v : Θ → N → A → U} {F : Θ → Set A}
    (h3 : 3 ≤ Fintype.card N) (hv : HasNoVetoPower v F) :
    (∃ M : Mechanism.{uN, uA, max uΘ uA} N A, M.Implements v F) ↔ IsMaskinMonotonic v F := by
  have : Nonempty N := Fintype.card_pos_iff.1 (by omega)
  exact ⟨fun ⟨_, hM⟩ => hM.isMaskinMonotonic,
    fun hF => ⟨maskinMechanism v F, hF.implements_maskinMechanism h3 hv⟩⟩

/-- If no outcome is ever best for two players, then no player has a veto. For example, this holds
if the players share goods and everyone wants all of them.

Reference: Palfrey, *Implementation Theory*, in *Handbook of Game Theory* 3 (2002), §2.1.5. -/
theorem hasNoVetoPower_of_forall_exists_lt [Fintype N] [Preorder U] {v : Θ → N → A → U}
    (F : Θ → Set A) (h3 : 3 ≤ Fintype.card N)
    (h : ∀ θ a i j, i ≠ j → ∃ b, v θ i a < v θ i b ∨ v θ j a < v θ j b) : HasNoVetoPower v F := by
  classical
  intro θ a i ha
  obtain ⟨j, hj, k, hk, hjk⟩ := (Finset.one_lt_card (s := Finset.univ.erase i)).1 (by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]
    omega)
  obtain ⟨b, hb | hb⟩ := h θ a j k hjk
  · exact absurd (ha j (Finset.ne_of_mem_erase hj) b) hb.not_ge
  · exact absurd (ha k (Finset.ne_of_mem_erase hk) b) hb.not_ge

/-- The outcomes for which no other outcome is better for all players. -/
def weaklyEfficient [LT U] (v : Θ → N → A → U) (θ : Θ) : Set A :=
  {a | ¬ ∃ b, ∀ i, v θ i a < v θ i b}

/-- To want an outcome that cannot be improved for all players is a monotonic goal. -/
theorem isMaskinMonotonic_weaklyEfficient [LinearOrder U] (v : Θ → N → A → U) :
    IsMaskinMonotonic v (weaklyEfficient v) := by
  rintro θ θ' a ha hle ⟨b, hb⟩
  exact ha ⟨b, fun i => lt_of_not_ge fun hi => (hle i b hi).not_gt (hb i)⟩

/-- **Efficiency can be implemented.** With three or more players, there are rules whose equilibrium
outcomes are exactly the outcomes that cannot be improved for all players. The rules do not depend
on the state. -/
theorem implements_weaklyEfficient [Fintype N] [Nonempty N] [DecidableEq N] [LinearOrder U]
    (v : Θ → N → A → U) (h3 : 3 ≤ Fintype.card N) :
    (maskinMechanism v (weaklyEfficient v)).Implements v (weaklyEfficient v) := by
  refine (isMaskinMonotonic_weaklyEfficient v).implements_maskinMechanism h3 ?_
  rintro θ a i ha ⟨b, hb⟩
  obtain ⟨j, hj⟩ := Fintype.exists_ne_of_one_lt_card (by omega) i
  exact (ha j hj b).not_gt (hb j)

end

end GameTheoryLib
