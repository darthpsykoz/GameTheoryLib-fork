module

public import GameTheoryLib.Information.Communication.ByzantineAgreement

import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Data.Finset.Card

/-!
# Agreement in a network

In a network, only neighbors can send messages to each other. Some players are bad and can change
the messages that they pass on. The players can still talk to each other if the network has enough
links: if at most `2 * t` players leave the network, then all others are still connected.

A message travels through the network together with the list of the players who passed it on. A
player believes a message if no `t` players could have changed all copies of it. So each round of a
protocol for all players becomes several rounds in the network.

Together, agreement against `t` bad players is possible in a network if and only if fewer than a
third of the players are bad and the network has enough links.
-/

namespace GameTheoryLib

public section

universe u v

variable {N : Type u} {V : Type v}

/-! ### Routes -/

/-- The first player of a message that arrives at `i` on the route `σ`. The list `j :: σ` means that
`j` was the last one who passed the message on. -/
@[expose]
def routeOrigin : N → List N → N
  | i, [] => i
  | _, j :: σ => routeOrigin j σ

/-- All steps of the route `σ` to player `i` are links of the network. -/
@[expose]
def IsRoute (G : SimpleGraph N) : N → List N → Prop
  | _, [] => True
  | i, j :: σ => G.Adj i j ∧ IsRoute G j σ

/-- A connected part of the network has short routes. -/
theorem exists_isRoute [Fintype N] {G : SimpleGraph N} {s : Set N}
    (h : (G.induce s).Preconnected) {i j : N} (hi : i ∈ s) (hj : j ∈ s) :
    ∃ σ, routeOrigin i σ = j ∧ IsRoute G i σ ∧ (∀ k ∈ σ, k ∈ s) ∧ σ.length < Fintype.card N := by
  classical
  have key {x y : s} (p : (G.induce s).Walk x y) :
      ∃ σ, routeOrigin (x : N) σ = y ∧ IsRoute G x σ ∧ (∀ k ∈ σ, k ∈ s) ∧ σ.length = p.length := by
    induction p with
    | nil => exact ⟨[], rfl, trivial, by simp, rfl⟩
    | @cons x y z hxy p ih =>
      obtain ⟨σ, h1, h2, h3, h4⟩ := ih
      refine ⟨y :: σ, h1, ⟨hxy, h2⟩, fun k hk => ?_, by simp [h4]⟩
      rcases List.mem_cons.1 hk with rfl | hk
      · exact y.2
      · exact h3 k hk
  obtain ⟨p, hp⟩ := (h ⟨i, hi⟩ ⟨j, hj⟩).exists_isPath
  obtain ⟨σ, h1, h2, h3, h4⟩ := key p
  exact ⟨σ, h1, h2, h3, h4 ▸ hp.length_lt.trans_le (Fintype.card_subtype_le _)⟩

/-! ### Which copies are true? -/

open scoped Classical in
/-- What player `i` believes about the message of player `j`. The copy that arrived on the route `σ`
is `C σ`. A message is believed if for each set of at most `t` other players, a copy arrived on a
route without these players. If there is no such message, then this is `d`. -/
@[expose]
noncomputable def believedMessage {M : Type*} (t : ℕ) (C : List N → Option M) (d : M) (i j : N) :
    M :=
  if h : ∃ a, ∀ H : Finset N, H.card ≤ t → i ∉ H → j ∉ H →
    ∃ σ, routeOrigin i σ = j ∧ (∀ k ∈ σ, k ∉ H) ∧ C σ = some a then h.choose else d

/-- Let the players in `F` be bad, and let all other players pass the messages `m` on. If the
network has enough links, then the messages of good players are believed. -/
theorem believedMessage_eq [Fintype N] {M : Type*} {G : SimpleGraph N} {t : ℕ}
    (hG : ∀ S : Finset N, S.card ≤ 2 * t → (G.induce {i | i ∉ S}).Preconnected) {F : Finset N}
    (hF : F.card ≤ t) {C : List N → Option M} {m : N → M} {i j : N} (hi : i ∉ F) (hj : j ∉ F)
    (htrue : ∀ σ, (∀ k ∈ σ, k ∉ F) → C σ = none ∨ C σ = some (m (routeOrigin i σ)))
    (hall : ∀ σ, (∀ k ∈ σ, k ∉ F) → IsRoute G i σ → σ.length < Fintype.card N → C σ ≠ none)
    (d : M) : believedMessage t C d i j = m j := by
  classical
  have hex : ∃ a, ∀ H : Finset N, H.card ≤ t → i ∉ H → j ∉ H →
      ∃ σ, routeOrigin i σ = j ∧ (∀ k ∈ σ, k ∉ H) ∧ C σ = some a := by
    refine ⟨m j, fun H hH hiH hjH => ?_⟩
    have hcard := Finset.card_union_le F H
    obtain ⟨σ, h1, h2, h3, h4⟩ := exists_isRoute (hG (F ∪ H) (by omega)) (i := i) (j := j)
      (by simp [hi, hiH]) (by simp [hj, hjH])
    have h3' (k : N) (hk : k ∈ σ) : k ∉ F ∧ k ∉ H := by simpa using h3 k hk
    refine ⟨σ, h1, fun k hk => (h3' k hk).2, ?_⟩
    rw [← h1]
    exact (htrue σ fun k hk => (h3' k hk).1).resolve_left (hall σ (fun k hk => (h3' k hk).1) h2 h4)
  rw [believedMessage, dite_eq_left hex]
  obtain ⟨σ, h1, h2, h3⟩ := hex.choose_spec F hF hi hj
  rcases htrue σ h2 with h | h
  · rw [h] at h3
    exact absurd h3 (by simp)
  · rw [h, h1] at h3
    exact (Option.some.inj h3).symm

/-! ### The protocol in the network -/

namespace RoundProtocol

variable [Fintype N]

/-- The copies of the messages at player `i` before the players pass them on. -/
@[expose]
def ownMessage (P : RoundProtocol.{u, v, u} N V) (i : N) (s : P.State) :
    List N → Option (N → P.Message)
  | [] => some (P.send i s)
  | _ :: _ => none

open scoped Classical in
/-- The copies of the messages at player `i` after the neighbors sent all their copies. -/
@[expose]
noncomputable def newCopies (P : RoundProtocol.{u, v, u} N V) (G : SimpleGraph N) (i : N)
    (s : P.State) (m : N → List N → Option (N → P.Message)) : List N → Option (N → P.Message)
  | [] => some (P.send i s)
  | j :: σ => if G.Adj i j then m j σ else none

open scoped Classical in
/-- The protocol `P` in the network `G`. One round of `P` becomes `n` rounds for `n` players. In
these rounds, the players pass on all copies of the messages. Then each player decides which
messages to believe and makes one step of `P`.

Reference: Linial, *Game-Theoretic Aspects of Computing*, in *Handbook of Game Theory* 2 (1994),
§2.1. The source sends copies along fixed paths. -/
@[expose]
noncomputable def relay (P : RoundProtocol.{u, v, u} N V) (G : SimpleGraph N) (t : ℕ) :
    RoundProtocol.{u, v, u} N V where
  State := P.State × ULift ℕ × (List N → Option (N → P.Message))
  Message := List N → Option (N → P.Message)
  init i a := (P.init i a, ⟨0⟩, P.ownMessage i (P.init i a))
  send _ s _ := s.2.2
  step i s m :=
    if s.2.1.down + 1 < Fintype.card N then
      (s.1, ⟨s.2.1.down + 1⟩, P.newCopies G i s.1 m)
    else
      let s' := P.step i s.1 fun j => if j = i then P.send i s.1 i else
        believedMessage t (P.newCopies G i s.1 m) (P.send i s.1) i j i
      (s', ⟨0⟩, P.ownMessage i s')
  rounds := P.rounds * Fintype.card N
  decide i s := P.decide i s.1

/-- The new protocol only uses the links of the network. -/
theorem usesOnly_relay (P : RoundProtocol.{u, v, u} N V) (G : SimpleGraph N) (t : ℕ) :
    (P.relay G t).UsesOnly G := by
  classical
  intro i s m m' h
  have : P.newCopies G i s.1 m = P.newCopies G i s.1 m' := by
    funext σ
    cases σ with
    | nil => rfl
    | cons j σ =>
      simp only [newCopies]
      split_ifs with hij
      · exact congrFun (h j (Or.inr hij)) σ
      · rfl
  simp only [relay, this]

/-- The copies `C` at player `i` are fine after `r` rounds: the routes without bad players carry the
true messages, and all such routes with at most `r` steps carry a message. -/
private def AreGoodCopies (P : RoundProtocol.{u, v, u} N V) (G : SimpleGraph N) (F : Finset N)
    (S : N → P.State) (r : ℕ) (i : N) (C : List N → Option (N → P.Message)) : Prop :=
  ∀ σ, (∀ k ∈ σ, k ∉ F) →
    (C σ = none ∨ C σ = some (P.send (routeOrigin i σ) (S (routeOrigin i σ)))) ∧
    (IsRoute G i σ → σ.length ≤ r → C σ ≠ none)

omit [Fintype N] in
private theorem areGoodCopies_ownMessage (P : RoundProtocol.{u, v, u} N V) (G : SimpleGraph N)
    (F : Finset N) (S : N → P.State) (i : N) :
    P.AreGoodCopies G F S 0 i (P.ownMessage i (S i)) := by
  intro σ _
  cases σ with
  | nil => exact ⟨Or.inr rfl, fun _ _ => by simp [ownMessage]⟩
  | cons j σ => exact ⟨Or.inl rfl, fun _ h => by simp at h⟩

omit [Fintype N] in
private theorem areGoodCopies_newCopies {P : RoundProtocol.{u, v, u} N V} {G : SimpleGraph N}
    {F : Finset N} {S : N → P.State} {r : ℕ} (i : N)
    {m : N → List N → Option (N → P.Message)} (h : ∀ j ∉ F, P.AreGoodCopies G F S r j (m j)) :
    P.AreGoodCopies G F S (r + 1) i (P.newCopies G i (S i) m) := by
  classical
  intro σ hσ
  cases σ with
  | nil => exact ⟨Or.inr rfl, fun _ _ => by simp [newCopies]⟩
  | cons j σ =>
    have hj := h j (hσ j List.mem_cons_self) σ fun k hk => hσ k (List.mem_cons_of_mem _ hk)
    simp only [newCopies, routeOrigin, IsRoute]
    split_ifs with hij
    · exact ⟨hj.1, fun h1 h2 => hj.2 h1.2 (by simpa using h2)⟩
    · exact ⟨Or.inl rfl, fun h1 => absurd h1.1 hij⟩

/-- Until the last of the `n` rounds, the players only pass the messages on. -/
private theorem run_relay_add {P : RoundProtocol.{u, v, u} N V} {G : SimpleGraph N} {t : ℕ}
    {F : Finset N} {x : N → V} {b : ℕ → N → N → (P.relay G t).Message} {S : N → P.State} {r₀ : ℕ}
    (h₀ : ∀ i ∉ F, (P.relay G t).run F x b r₀ i = (S i, ⟨0⟩, P.ownMessage i (S i))) (r : ℕ)
    (hr : r < Fintype.card N) : ∀ i ∉ F, ∃ C, (P.relay G t).run F x b (r₀ + r) i = (S i, ⟨r⟩, C) ∧
      P.AreGoodCopies G F S r i C := by
  classical
  induction r with
  | zero => exact fun i hi => ⟨_, h₀ i hi, P.areGoodCopies_ownMessage G F S i⟩
  | succ r ih =>
    intro i hi
    obtain ⟨C, hC, -⟩ := ih (by omega) i hi
    refine ⟨P.newCopies G i (S i) fun j => if j ∈ F then b (r₀ + r) j i else
      ((P.relay G t).run F x b (r₀ + r) j).2.2, ?_, areGoodCopies_newCopies i fun j hj => ?_⟩
    · rw [← add_assoc, run_succ_eq_step, hC]
      exact ite_eq_left hr
    · obtain ⟨C', hC', hgood⟩ := ih (by omega) j hj
      exact ((ite_eq_right hj).trans (congrArg (·.2.2) hC') : _ = C') ▸ hgood

/-- **Messages can pass the network.** Let the protocol `P` reach agreement against `t` bad players
if all players are linked. If the network `G` has enough links, then the new protocol also reaches
agreement.

Reference: Linial, *Game-Theoretic Aspects of Computing*, in *Handbook of Game Theory* 2 (1994),
§2.1. -/
theorem ReachesAgreement.relay {P : RoundProtocol.{u, v, u} N V} {G : SimpleGraph N} {t : ℕ}
    (h : P.ReachesAgreement t)
    (hG : ∀ S : Finset N, S.card ≤ 2 * t → (G.induce {i | i ∉ S}).Preconnected) :
    (P.relay G t).ReachesAgreement t := by
  classical
  intro F x b hF
  -- The messages of the bad players in `P` are what the others believe.
  let n := Fintype.card N
  let Q := P.relay G t
  let last (k : ℕ) (i : N) : List N → Option (N → P.Message) :=
    P.newCopies G i (Q.run F x b (k * n + (n - 1)) i).1 fun j =>
      if j ∈ F then b (k * n + (n - 1)) j i else (Q.run F x b (k * n + (n - 1)) j).2.2
  let b' : ℕ → N → N → P.Message := fun k j i =>
    believedMessage t (last k i) (P.send i (Q.run F x b (k * n + (n - 1)) i).1) i j i
  have key (k : ℕ) : ∀ i ∉ F, Q.run F x b (k * n) i =
      (P.run F x b' k i, ⟨0⟩, P.ownMessage i (P.run F x b' k i)) := by
    induction k with
    | zero => exact fun i _ => by rw [zero_mul]; rfl
    | succ k ih =>
      intro i hi
      have hn : 0 < n := Fintype.card_pos_iff.2 ⟨i⟩
      have hadd := run_relay_add ih (n - 1) (by omega)
      obtain ⟨C, hC, -⟩ := hadd i hi
      have hC1 : (Q.run F x b (k * n + (n - 1)) i).1 = P.run F x b' k i := congrArg Prod.fst hC
      have hlast : P.AreGoodCopies G F (P.run F x b' k) n i (last k i) := by
        have := areGoodCopies_newCopies (P := P) (G := G) (F := F) (S := P.run F x b' k)
          (r := n - 1) i (m := fun j => if j ∈ F then b (k * n + (n - 1)) j i else
            (Q.run F x b (k * n + (n - 1)) j).2.2) fun j hj => by
          obtain ⟨C', hC', hgood⟩ := hadd j hj
          exact ((ite_eq_right hj).trans (congrArg (·.2.2) hC') : _ = C') ▸ hgood
        rw [Nat.sub_add_cancel hn] at this
        simpa only [last, hC1] using this
      have hstep : P.run F x b' (k + 1) i = P.step i (P.run F x b' k i) fun j =>
          if j = i then P.send i (P.run F x b' k i) i else
            believedMessage t (last k i) (P.send i (P.run F x b' k i)) i j i := by
        rw [run_succ_eq_step]
        congr 1
        funext j
        by_cases hj : j ∈ F
        · rw [ite_eq_left hj, ite_eq_right fun h : j = i => hi (h ▸ hj)]
          simp only [b', hC1]
        · rw [ite_eq_right hj]
          by_cases hij : j = i
          · rw [ite_eq_left hij, hij]
          · rw [ite_eq_right hij, believedMessage_eq hG hF hi hj
              (m := fun j => P.send j (P.run F x b' k j)) (fun σ hσ => (hlast σ hσ).1)
              fun σ hσ h1 h2 => (hlast σ hσ).2 h1 h2.le]
      rw [show (k + 1) * n = k * n + (n - 1) + 1 by rw [add_mul]; omega, run_succ_eq_step, hstep]
      rw [← hC1]
      have hC2 : (Q.run F x b (k * n + (n - 1)) i).2.1.down = n - 1 := by rw [hC]
      exact ite_eq_right (by rw [hC2]; omega)
  have hdec (i : N) (hi : i ∉ F) :
      Q.decide i (Q.run F x b Q.rounds i) = P.decide i (P.run F x b' P.rounds i) :=
    congrArg (fun s : P.State × ULift ℕ × (List N → Option (N → P.Message)) => P.decide i s.1)
      (key P.rounds i hi)
  refine ⟨fun i hi j hj => ?_, fun a hx i hi => ?_⟩
  · exact (hdec i hi).trans (((h F x b' hF).1 i hi j hj).trans (hdec j hj).symm)
  · exact (hdec i hi).trans ((h F x b' hF).2 a hx i hi)

end RoundProtocol

/-- **Which networks allow agreement?** Let there be at least two players and two values. Agreement
against `t` bad players is possible in the network `G` if and only if two conditions hold. First,
fewer than a third of the players are bad. Second, if at most `2 * t` players leave the network,
then all others are still connected.

Reference: Linial, *Game-Theoretic Aspects of Computing*, in *Handbook of Game Theory* 2 (1994),
Theorem 2.1 (i) and (iii). -/
theorem exists_usesOnly_reachesAgreement_iff {N V : Type u} [Fintype N] [Nontrivial V]
    (hN : 2 ≤ Fintype.card N) (G : SimpleGraph N) (t : ℕ) :
    (∃ P : RoundProtocol.{u, u, u} N V, P.UsesOnly G ∧ P.ReachesAgreement t) ↔
      3 * t < Fintype.card N ∧
        ∀ S : Finset N, S.card ≤ 2 * t → (G.induce {i | i ∉ S}).Preconnected := by
  constructor
  · rintro ⟨P, hG, hP⟩
    exact ⟨(exists_reachesAgreement_iff hN t).1 ⟨P, hP⟩, fun S hS => hP.preconnected hG hS⟩
  · rintro ⟨ht, hG⟩
    obtain ⟨P, hP⟩ := (exists_reachesAgreement_iff (V := V) hN t).2 ht
    exact ⟨P.relay G t, P.usesOnly_relay G t, hP.relay hG⟩

end

end GameTheoryLib
