module

public import GameTheoryLib.Information.Communication.ByzantineAgreement
public import Mathlib.Order.Bounds.Defs

import Mathlib.Data.Finset.Card
import Mathlib.Logic.Relation

/-!
# Agreement needs one round more than the number of bad players

The protocol in `ByzantineAgreement` needs `t + 1` rounds against `t` bad players. This file shows
that no protocol is faster (`RoundProtocol.ReachesAgreement.lt_rounds`). So `t + 1` is the smallest
number of rounds (`isLeast_rounds`).

The proof looks at runs in which at most one player lies in each round. In the other rounds, this
player follows the protocol again. With `t` rounds, there are at most `t` bad players. Call two
situations *linked* if at most one player has a different state. The proof has three steps.

- Before the first round, we can go from all inputs to all other inputs through linked situations,
  since we can change one input after the other.
- This is still true after each round. If only the state of player `q` is different, then `q` can
  send the same messages in both situations, and again only `q` has a different state. And in one
  situation, we can change the messages of one player to one receiver after the other.
- After the last round, linked situations lead to the same decision, because some good player has
  the same state in both. So the decision would be the same for all inputs.

Reference: Linial, *Game-Theoretic Aspects of Computing*, in *Handbook of Game Theory* 2 (1994),
ch. 38, §2, Theorem 2.1 (ii). The source gives no proof. The method, with links between situations
in layers, is from Moses and Rajsbaum, *A layered analysis of consensus* (2002).
-/

namespace GameTheoryLib

public section

universe u v w

namespace RoundProtocol

variable {N : Type u} {V : Type v} {P : RoundProtocol.{u, v, w} N V}

section Layers

variable [DecidableEq N]

/-- One round in which player `p` can lie. If `m i` is a message, then `p` sends it to `i`. In all
other cases, the players follow the protocol. -/
private def oneRound (P : RoundProtocol.{u, v, w} N V) (s : N → P.State) (p : N)
    (m : N → Option P.Message) (i : N) : P.State :=
  P.step i (s i) fun j => if j = p then (m i).getD (P.send j (s j) i) else P.send j (s j) i

/-- The situations after `r` rounds if at most one player lies in each round. -/
private inductive Reach (P : RoundProtocol.{u, v, w} N V) : ℕ → (N → P.State) → Prop
  | start (x : N → V) : Reach P 0 fun i => P.init i (x i)
  | round {r : ℕ} {s : N → P.State} (h : Reach P r s) (p : N) (m : N → Option P.Message) :
      Reach P (r + 1) (P.oneRound s p m)

/-- Only the messages of the rounds before `r` matter for the states after `r` rounds. -/
private theorem run_congr_messages {F G : Finset N} {x : N → V} {b c : ℕ → N → N → P.Message}
    {r : ℕ} (h : ∀ k < r, ∀ j i, (if j ∈ F then b k j i else P.send j (P.run F x b k j) i) =
      if j ∈ G then c k j i else P.send j (P.run F x b k j) i) :
    P.run F x b r = P.run G x c r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    have ih := ih fun k hk => h k (hk.trans (Nat.lt_succ_self r))
    funext i
    rw [run_succ_eq_step, run_succ_eq_step, ← ih]
    congr 1
    funext j
    exact h r (Nat.lt_succ_self r) j i

/-- Such a situation is possible with at most `r` bad players. -/
private theorem Reach.exists_run {r : ℕ} {s : N → P.State} (h : P.Reach r s) :
    ∃ (F : Finset N) (x : N → V) (b : ℕ → N → N → P.Message), F.card ≤ r ∧ P.run F x b r = s := by
  induction h with
  | start x =>
    by_cases hN : Nonempty N
    · obtain ⟨i⟩ := hN
      exact ⟨∅, x, fun _ _ _ => P.send i (P.init i (x i)) i, le_rfl, rfl⟩
    · have : IsEmpty N := not_nonempty_iff.1 hN
      exact ⟨∅, x, fun _ j => isEmptyElim j, le_rfl, rfl⟩
  | @round r s _ p m ih =>
    obtain ⟨F, x, b, hF, hs⟩ := ih
    let c : ℕ → N → N → P.Message := fun k j i =>
      if k < r then if j ∈ F then b k j i else P.send j (P.run F x b k j) i
      else if j = p then (m i).getD (P.send j (s j) i) else P.send j (s j) i
    have hrun : P.run (insert p F) x c r = s := by
      rw [← hs]
      refine (run_congr_messages fun k hk j i => ?_).symm
      by_cases hj : j ∈ insert p F
      · simp only [c, hk, hj, ite_true]
      · have hj' : j ∉ F := fun h => hj (Finset.mem_insert_of_mem h)
        simp only [hj, hj', ite_false]
    refine ⟨insert p F, x, c, (Finset.card_insert_le _ _).trans (Nat.succ_le_succ hF), ?_⟩
    funext i
    rw [run_succ_eq_step, hrun, oneRound]
    congr 1
    funext j
    by_cases hj : j ∈ insert p F
    · simp only [c, hj, lt_irrefl, ite_true, ite_false]
    · have hj' : j ≠ p := fun h => hj (h ▸ Finset.mem_insert_self _ _)
      simp only [hj, hj', ite_false]

/-- Two situations after `r` rounds are linked if at most one player has a different state. -/
private def Linked (P : RoundProtocol.{u, v, w} N V) (r : ℕ) (s s' : N → P.State) : Prop :=
  P.Reach r s ∧ P.Reach r s' ∧ ∃ q, ∀ i ≠ q, s i = s' i

private theorem linked_symm {r : ℕ} {s s' : N → P.State} (h : P.Linked r s s') :
    P.Linked r s' s := by
  obtain ⟨h₁, h₂, q, h⟩ := h
  exact ⟨h₂, h₁, q, fun i hi => (h i hi).symm⟩

private theorem chain_symm {r : ℕ} {s s' : N → P.State}
    (h : Relation.ReflTransGen (P.Linked r) s s') : Relation.ReflTransGen (P.Linked r) s' s := by
  induction h with
  | refl => exact .refl
  | tail _ h ih => exact .head (linked_symm h) ih

variable [Finite N]

/-- We can change the messages of a player to one receiver after the other. -/
private theorem chain_oneRound {r : ℕ} {s : N → P.State} (hs : P.Reach r s) (p : N)
    (m : N → Option P.Message) :
    Relation.ReflTransGen (P.Linked (r + 1)) (P.oneRound s p fun _ => none) (P.oneRound s p m) := by
  cases nonempty_fintype N
  have key (D : Finset N) : Relation.ReflTransGen (P.Linked (r + 1))
      (P.oneRound s p fun _ => none) (P.oneRound s p fun i => if i ∈ D then m i else none) := by
    induction D using Finset.induction_on with
    | empty => simpa using Relation.ReflTransGen.refl
    | insert q D _ ih =>
      refine ih.tail ⟨.round hs _ _, .round hs _ _, q, fun i hi => ?_⟩
      simp only [oneRound, Finset.mem_insert, hi, false_or]
  simpa using key Finset.univ

omit [Finite N] in
/-- In a round without lies, it does not matter who does not lie. -/
private theorem oneRound_none (s : N → P.State) (p q : N) :
    P.oneRound s p (fun _ => none) = P.oneRound s q fun _ => none := by
  funext i
  simp only [oneRound, Option.getD_none, ite_self]

/-- If two situations are connected, then they are still connected after a round without lies. -/
private theorem chain_step {r : ℕ} {s s' : N → P.State}
    (h : Relation.ReflTransGen (P.Linked r) s s') (p : N) :
    Relation.ReflTransGen (P.Linked (r + 1)) (P.oneRound s p fun _ => none)
      (P.oneRound s' p fun _ => none) := by
  induction h with
  | refl => exact .refl
  | @tail u v _ hlink ih =>
    obtain ⟨hu, hv, q, hq⟩ := hlink
    refine ih.trans ?_
    let m : N → Option P.Message := fun i => some (P.send q (u q) i)
    rw [oneRound_none u p q, oneRound_none v p q]
    refine ((chain_oneRound hu q m).tail ?_).trans (chain_symm (chain_oneRound hv q m))
    refine ⟨.round hu _ _, .round hv _ _, q, fun i hi => ?_⟩
    simp only [oneRound, hq i hi]
    congr 1
    funext j
    by_cases hj : j = q
    · simp only [hj, m, ite_true, Option.getD_some]
    · simp only [hj, ite_false, hq j hj]

/-- **All situations are connected** if at most one player lies in each round. -/
private theorem chain_of_reach (r : ℕ) {s s' : N → P.State} (hs : P.Reach r s)
    (hs' : P.Reach r s') : Relation.ReflTransGen (P.Linked r) s s' := by
  cases nonempty_fintype N
  induction r generalizing s s' with
  | zero =>
    obtain ⟨x⟩ := hs
    obtain ⟨y⟩ := hs'
    have key (D : Finset N) : Relation.ReflTransGen (P.Linked 0) (fun i => P.init i (x i))
        fun i => P.init i (if i ∈ D then y i else x i) := by
      induction D using Finset.induction_on with
      | empty => simpa using Relation.ReflTransGen.refl
      | insert q D _ ih =>
        refine ih.tail ⟨.start _, .start _, q, fun i hi => ?_⟩
        simp only [Finset.mem_insert, hi, false_or]
    simpa using key Finset.univ
  | succ r ih =>
    obtain _ | ⟨h, p, m⟩ := hs
    obtain _ | ⟨h', p', m'⟩ := hs'
    refine (chain_symm (chain_oneRound h p m)).trans (.trans ?_ (chain_oneRound h' p' m'))
    rw [oneRound_none _ p p']
    exact chain_step (ih h h') p'

end Layers

/-- **`t` rounds are not enough.** Let there be at least two players, and let a protocol reach
agreement against `t` bad players. Then the protocol has more than `t` rounds.

Reference: Linial, *Game-Theoretic Aspects of Computing*, in *Handbook of Game Theory* 2 (1994),
Theorem 2.1 (ii). -/
theorem ReachesAgreement.lt_rounds [Fintype N] [Nontrivial V] {t : ℕ}
    (hN : 2 ≤ Fintype.card N) (h : P.ReachesAgreement t) : t < P.rounds := by
  classical
  by_contra! hle
  have ht : 3 * t < Fintype.card N := by
    by_contra! ht
    exact P.not_reachesAgreement hN ht h
  have hcard : 2 * P.rounds + 1 < Fintype.card N := by omega
  have : Nonempty N := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨p⟩ := this
  obtain ⟨a, b, hab⟩ := exists_pair_ne V
  -- The run in which all players have the same input, and nobody lies.
  let c : V → ℕ → N → N → P.Message := fun v _ _ _ => P.send p (P.init p v) p
  have hreach (v : V) (r : ℕ) : P.Reach r (P.run ∅ (fun _ => v) (c v) r) := by
    induction r with
    | zero => exact .start _
    | succ r ih =>
      have h₁ : P.run ∅ (fun _ => v) (c v) (r + 1) =
          P.oneRound (P.run ∅ (fun _ => v) (c v) r) p fun _ => none := by
        funext i
        rw [run_succ_eq_step, oneRound]
        simp
      exact h₁ ▸ ih.round p _
  have hvalid (v : V) (i : N) : P.decide i (P.run ∅ (fun _ => v) (c v) P.rounds i) = v :=
    (h ∅ _ _ (Nat.zero_le t)).2 v (fun _ => rfl) i (Finset.notMem_empty i)
  -- Along the chain, the good players always decide on `a`.
  have hchain := chain_of_reach P.rounds (hreach a P.rounds) (hreach b P.rounds)
  have key {s : N → P.State} (hs : Relation.ReflTransGen (P.Linked P.rounds)
      (P.run ∅ (fun _ => a) (c a) P.rounds) s) :
      ∃ F : Finset N, F.card ≤ P.rounds ∧ ∀ i ∉ F, P.decide i (s i) = a := by
    induction hs with
    | refl => exact ⟨∅, Nat.zero_le _, fun i _ => hvalid a i⟩
    | tail _ hlink ih =>
      obtain ⟨F, hF, hdec⟩ := ih
      obtain ⟨-, hv, q, hq⟩ := hlink
      obtain ⟨F', x, b', hF', rfl⟩ := hv.exists_run
      refine ⟨F', hF', fun i hi => ?_⟩
      obtain ⟨j, hj⟩ : ∃ j, j ∉ insert q (F ∪ F') := by
        by_contra! hall
        have h₁ := Finset.card_le_card fun j (_ : j ∈ (Finset.univ : Finset N)) => hall j
        have h₂ := Finset.card_insert_le q (F ∪ F')
        have h₃ := Finset.card_union_le F F'
        rw [Finset.card_univ] at h₁
        omega
      simp only [Finset.mem_insert, Finset.mem_union, not_or] at hj
      rw [(h F' x b' (hF'.trans hle)).1 i hi j hj.2.2, ← hq j hj.1]
      exact hdec j hj.2.1
  obtain ⟨F, hF, hdec⟩ := key hchain
  obtain ⟨j, hj⟩ : ∃ j, j ∉ F := by
    by_contra! hall
    have h₁ := Finset.card_le_card fun j (_ : j ∈ (Finset.univ : Finset N)) => hall j
    rw [Finset.card_univ] at h₁
    omega
  exact hab ((hdec j hj).symm.trans (hvalid b j))

end RoundProtocol

/-- **The smallest number of rounds.** Let there be `n ≥ 2` players, and let `3 * t < n`. Then
`t + 1` is the smallest number of rounds of a protocol that reaches agreement against `t` bad
players.

Reference: Linial, *Game-Theoretic Aspects of Computing*, in *Handbook of Game Theory* 2 (1994),
Theorem 2.1 (ii). -/
theorem isLeast_rounds {N V : Type u} [Fintype N] [Nontrivial V] {t : ℕ}
    (hN : 2 ≤ Fintype.card N) (ht : 3 * t < Fintype.card N) :
    IsLeast {r | ∃ P : RoundProtocol.{u, u, u} N V, P.ReachesAgreement t ∧ P.rounds = r}
      (t + 1) := by
  obtain ⟨d, -, -⟩ := exists_pair_ne V
  refine ⟨⟨_, reachesAgreement_reportProtocol ht d, rfl⟩, ?_⟩
  rintro r ⟨P, hP, rfl⟩
  exact hP.lt_rounds hN

end

end GameTheoryLib
