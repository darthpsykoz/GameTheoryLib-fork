module

public import Mathlib.Data.Finset.Piecewise
public import Mathlib.Data.Fintype.Card

import Mathlib.Data.Fintype.EquivFin

/-!
# Private computation needs a majority

The players want to compute a function of their secret numbers by private messages, and they follow
the rules. In `PrivateComputation`, a group of at most `t` players learns nothing except its own
results if there are more than `2 * t` players. This file shows that this bound is necessary.

Two players cannot even find out if at least one of them says yes. If both say yes, then none of
them may learn the answer of the other one. So the messages must be possible for each of the three
pairs of answers with a yes. But then we can combine the part of the first player from one case and
the part of the second player from another case. Both parts now belong to the answer no, and the
messages are still the same. So the players again compute yes, and this is wrong.

- `RandomProtocol` is a protocol with random choices and private messages in rounds.
- `RandomProtocol.IsPrivate` is a weak form of privacy: what a group sees is also *possible* for
  all other secret numbers with the same own numbers and results. If it even has the same
  probability, then it is also possible. So the negative result holds for both forms.
- `RandomProtocol.eq_of_isPrivateAgainst` is the argument above for two groups of players.
- `RandomProtocol.not_isPrivate_or` and `RandomProtocol.not_isPrivate_and`: if half of the players
  or more can work together, then nobody can compute "or" and "and" in private.

Reference: Linial, *Game-Theoretic Aspects of Computing*, in *Handbook of Game Theory* 2 (1994),
§3.3, page 1370, states this result for "or" without a proof. The proof here is our own.
-/

namespace GameTheoryLib

public section

universe u v w

/-- A protocol for `N` players with secret numbers in `X` and results in `Y`. Each player first
makes a random choice. In each round, each player sends a private message to each player. A message
depends on the own number, the own choice and the messages that arrived before. -/
structure RandomProtocol (N : Type u) (X : Type v) (Y : Type w) where
  /-- The random choices of a player. -/
  Choice : N → Type
  /-- Each player has a choice. -/
  nonempty : ∀ i, Nonempty (Choice i)
  /-- The possible messages. -/
  Message : Type
  /-- The message of a player to a receiver. The list has the messages that arrived in each round
  before, the last round first. -/
  send : (i : N) → X → Choice i → List (N → Message) → N → Message
  /-- The number of rounds. -/
  rounds : ℕ
  /-- The result that a player computes at the end. -/
  result : (i : N) → X → Choice i → List (N → Message) → Y

namespace RandomProtocol

variable {N : Type u} {X : Type v} {Y : Type w} (P : RandomProtocol N X Y)

/-- The messages that player `i` has received after `s` rounds. -/
@[expose] def received (x : N → X) (r : ∀ i, P.Choice i) : ℕ → N → List (N → P.Message)
  | 0, _ => []
  | s + 1, i => (fun j => P.send j (x j) (r j) (received x r s j) i) :: received x r s i

/-- For all secret numbers and all random choices, player `i` computes the value `f i`. -/
@[expose] def Computes (f : N → (N → X) → Y) : Prop :=
  ∀ x r i, P.result i (x i) (r i) (P.received x r P.rounds i) = f i x

/-- The group `T` learns nothing except its own results. Let `x` and `x'` have the same numbers and
the same results for the group. Then everything that the group sees for `x` is also possible for
`x'`: its own choices and all messages that it receives. -/
@[expose] def IsPrivateAgainst (f : N → (N → X) → Y) (T : Finset N) : Prop :=
  ∀ x x' : N → X, (∀ i ∈ T, x i = x' i) → (∀ i ∈ T, f i x = f i x') → ∀ r, ∃ r',
    ∀ i ∈ T, r' i = r i ∧ P.received x' r' P.rounds i = P.received x r P.rounds i

/-- No group of at most `t` players learns more than its own results.

Reference: Linial, *Game-Theoretic Aspects of Computing* (1994), §3.3, page 1368. -/
@[expose] def IsPrivate (f : N → (N → X) → Y) (t : ℕ) : Prop :=
  ∀ T : Finset N, T.card ≤ t → P.IsPrivateAgainst f T

variable {P} {x x' : N → X} {r r' : ∀ i, P.Choice i}

/-- The messages at the end include all messages from the rounds before. -/
private theorem received_eq_of_le {i : N} {s n : ℕ} (hs : s ≤ n)
    (h : P.received x r n i = P.received x' r' n i) :
    P.received x r s i = P.received x' r' s i := by
  induction n with
  | zero => rwa [Nat.le_zero.1 hs]
  | succ n ih =>
    rcases Nat.le_succ_iff.1 hs with hs | rfl
    · exact ih hs (List.cons.inj h).2
    · exact h

/-- If a group sees the same in two runs, then all messages from and to the group are the same. -/
private theorem send_eq {S : Finset N} (h : ∀ i ∈ S, x i = x' i ∧ r i = r' i ∧
      P.received x r P.rounds i = P.received x' r' P.rounds i)
    {s : ℕ} (hs : s < P.rounds) {i j : N} (hij : i ∈ S ∨ j ∈ S) :
    P.send j (x j) (r j) (P.received x r s j) i =
      P.send j (x' j) (r' j) (P.received x' r' s j) i := by
  rcases hij with hi | hj
  · exact congrFun (List.cons.inj (received_eq_of_le (s := s + 1) hs (h i hi).2.2)).1 j
  · obtain ⟨h₁, h₂, h₃⟩ := h j hj
    rw [h₁, h₂, received_eq_of_le hs.le h₃]

section TwoGroups

variable [DecidableEq N]

/-- **Combine two runs.** Let the messages between the group `T` and the others be the same in two
runs. Take the numbers and choices of `T` from the first run and all others from the second run.
Then each player receives the same messages as in the own run. -/
private theorem received_piecewise {T : Finset N}
    (h : ∀ s < P.rounds, ∀ i j, (i ∈ T ↔ j ∉ T) →
      P.send j (x j) (r j) (P.received x r s j) i =
        P.send j (x' j) (r' j) (P.received x' r' s j) i) {s : ℕ} (hs : s ≤ P.rounds) (i : N) :
    P.received (T.piecewise x x') (T.piecewise r r') s i =
      if i ∈ T then P.received x r s i else P.received x' r' s i := by
  induction s generalizing i with
  | zero => simp [received]
  | succ s ih =>
    have ih := ih (Nat.le_of_succ_le hs)
    have hmessage (j : N) : P.send j (T.piecewise x x' j) (T.piecewise r r' j)
        (P.received (T.piecewise x x') (T.piecewise r r') s j) i =
          if i ∈ T then P.send j (x j) (r j) (P.received x r s j) i
          else P.send j (x' j) (r' j) (P.received x' r' s j) i := by
      rw [ih]
      by_cases hj : j ∈ T <;> by_cases hi : i ∈ T
      · simp [hi, hj]
      · simp [hi, hj, h s hs i j (by simp [hi, hj])]
      · simp [hi, hj, h s hs i j (by simp [hi, hj])]
      · simp [hi, hj]
    rw [received, funext hmessage, ih]
    split_ifs <;> rfl

/-- **What two groups cannot hide.** Let the group `T` and the group of all others learn nothing
except their own results. Let `x` and `y` be lists of secret numbers. Suppose that a group with its
numbers from `x` has the same results if the other group changes from `x` to `y`. Then this is also
true for a group with its numbers from `y`.

For "or", let all numbers in `x` be yes and all numbers in `y` be no. Then the assumptions hold, but
the conclusion is wrong. -/
theorem eq_of_isPrivateAgainst [Fintype N] {f : N → (N → X) → Y} (hf : P.Computes f)
    {T : Finset N} (hT : P.IsPrivateAgainst f T) (hT' : P.IsPrivateAgainst f Tᶜ) {x y : N → X}
    (h : ∀ i ∈ T, f i x = f i (T.piecewise x y)) (h' : ∀ i ∉ T, f i x = f i (T.piecewise y x)) :
    (∀ i ∈ T, f i y = f i (T.piecewise y x)) ∧ ∀ i ∉ T, f i y = f i (T.piecewise x y) := by
  have r : ∀ i, P.Choice i := fun i => (P.nonempty i).some
  -- Both groups see the same as for `x`, but the other group has changed to `y`.
  obtain ⟨r₁, h₁⟩ := hT x (T.piecewise x y) (fun i hi => by simp [hi]) h r
  obtain ⟨r₂, h₂⟩ := hT' x (T.piecewise y x) (fun i hi => by simp [Finset.mem_compl.1 hi])
    (fun i hi => h' i (Finset.mem_compl.1 hi)) r
  have hsend₁ {s : ℕ} (hs : s < P.rounds) {i j : N} (hij : i ∈ T ∨ j ∈ T) :=
    send_eq (P := P) (x := T.piecewise x y) (x' := x) (r := r₁) (r' := r) (S := T)
      (fun i hi => ⟨by simp [hi], h₁ i hi⟩) hs hij
  have hsend₂ {s : ℕ} (hs : s < P.rounds) {i j : N} (hij : i ∈ Tᶜ ∨ j ∈ Tᶜ) :=
    send_eq (P := P) (x := T.piecewise y x) (x' := x) (r := r₂) (r' := r) (S := Tᶜ)
      (fun i hi => ⟨by simp [Finset.mem_compl.1 hi], h₂ i hi⟩) hs hij
  -- Now combine the parts that belong to `y`.
  have hmix := fun i => received_piecewise (P := P) (T := T) (x := T.piecewise y x)
    (x' := T.piecewise x y) (r := r₂) (r' := r₁) (fun s hs i j hij => by
      have hT : i ∈ T ∨ j ∈ T := by by_cases hj : j ∈ T <;> simp_all
      have hT' : i ∈ Tᶜ ∨ j ∈ Tᶜ := by by_cases hj : j ∈ T <;> simp_all
      rw [hsend₁ hs hT, hsend₂ hs hT']) le_rfl i
  have hy : T.piecewise (T.piecewise y x) (T.piecewise x y) = y := by
    funext i
    by_cases hi : i ∈ T <;> simp [hi]
  rw [hy] at hmix
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩
  · rw [← hf y (T.piecewise r₂ r₁) i, hmix, ← hf _ r₂ i]
    simp [hi]
  · rw [← hf y (T.piecewise r₂ r₁) i, hmix, ← hf _ r₁ i]
    simp [hi]

/-- If at most `2 * t` players are there, then they form two groups with at most `t` players. -/
private theorem exists_two_groups [Fintype N] [Nontrivial N] {t : ℕ} (ht : Fintype.card N ≤ 2 * t) :
    ∃ T : Finset N, T.Nonempty ∧ Tᶜ.Nonempty ∧ T.card ≤ t ∧ Tᶜ.card ≤ t := by
  have hN := Fintype.one_lt_card (α := N)
  obtain ⟨T, -, hT⟩ := Finset.exists_subset_card_eq
    (show Fintype.card N / 2 ≤ (Finset.univ : Finset N).card by rw [Finset.card_univ]; omega)
  have hT' := Finset.card_compl T
  exact ⟨T, Finset.card_pos.1 (by omega), Finset.card_pos.1 (by omega), by omega, by omega⟩

end TwoGroups

/-- **Nobody can compute "or" in private against half of the players.** Each player says yes or no,
and all players want to know if somebody says yes. If there are at least two and at most `2 * t`
players, then each protocol for this tells some group of at most `t` players more than the result.

Reference: Linial, *Game-Theoretic Aspects of Computing* (1994), §3.3, page 1370. -/
theorem not_isPrivate_or [Fintype N] [Nontrivial N] {t : ℕ} (ht : Fintype.card N ≤ 2 * t)
    (P : RandomProtocol N Bool Prop) (hP : P.Computes fun _ x => ∃ i, x i = true) :
    ¬P.IsPrivate (fun _ x => ∃ i, x i = true) t := fun h => by
  classical
  obtain ⟨T, ⟨p, hp⟩, ⟨q, hq⟩, hT, hT'⟩ := exists_two_groups ht
  have hq' := Finset.mem_compl.1 hq
  have key := (eq_of_isPrivateAgainst hP (h T hT) (h _ hT') (x := fun _ => true)
    (y := fun _ => false) (fun i _ => propext ⟨fun _ => ⟨p, by simp [hp]⟩, fun _ => ⟨p, rfl⟩⟩)
    fun i _ => propext ⟨fun _ => ⟨q, by simp [hq']⟩, fun _ => ⟨p, rfl⟩⟩).2 q hq'
  obtain ⟨_, h₁⟩ := key.mpr ⟨p, by simp [hp]⟩
  exact Bool.false_ne_true h₁

/-- **Nobody can compute "and" in private against half of the players.** All players want to know if
everybody says yes. -/
theorem not_isPrivate_and [Fintype N] [Nontrivial N] {t : ℕ} (ht : Fintype.card N ≤ 2 * t)
    (P : RandomProtocol N Bool Prop) (hP : P.Computes fun _ x => ∀ i, x i = true) :
    ¬P.IsPrivate (fun _ x => ∀ i, x i = true) t := fun h => by
  classical
  obtain ⟨T, ⟨p, hp⟩, ⟨q, hq⟩, hT, hT'⟩ := exists_two_groups ht
  have hq' := Finset.mem_compl.1 hq
  have key := (eq_of_isPrivateAgainst hP (h T hT) (h _ hT') (x := fun _ => false)
    (y := fun _ => true)
    (fun i _ => propext ⟨fun h => absurd (h p) (by simp), fun h => absurd (h p) (by simp [hp])⟩)
    fun i _ => propext ⟨fun h => absurd (h p) (by simp),
      fun h => absurd (h q) (by simp [hq'])⟩).2 q hq'
  have h₁ := key.mp (fun _ => rfl) p
  simp [hp] at h₁

end RandomProtocol

end

end GameTheoryLib
