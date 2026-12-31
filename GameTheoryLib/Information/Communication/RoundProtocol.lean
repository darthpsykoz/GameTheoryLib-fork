module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Fintype.Card

import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.EquivFin

/-!
# Messages in rounds, and players who lie

Some players want to agree on a value, for example whether sensors report an alarm. In each round,
each player sends a private message to each other player. At the end, each player decides on a
value. But some players are bad: they can send any messages, and different messages to different
players. Nobody knows who is bad. This is called Byzantine agreement.

A protocol works against `t` bad players if two conditions hold for all choices of at most `t` bad
players, for all messages of the bad players, and for all inputs:

- *Agreement:* all good players decide on the same value.
- *Validity:* if all players have the same input, then all good players decide on it.

This file defines protocols and shows that no protocol works if a third of the players, or more, can
be bad. The next file, `ByzantineAgreement`, gives a protocol for the other case.

In a network, only neighbors can send messages to each other. If `2 * t` players can cut the network
into two parts, then no protocol works. The file `MessageRelay` treats the other networks.
-/

namespace GameTheoryLib

public section

universe u v w

/-- A deterministic protocol for `N` players with inputs and decisions in `V`. Each player has a
state. In each round, each player sends a message to each player. Then each player computes the next
state from the own state and the messages that arrive. After the last round, each player decides.

Reference: Linial, *Game-Theoretic Aspects of Computing*, in *Handbook of Game Theory* 2 (1994),
§2. -/
structure RoundProtocol (N : Type u) (V : Type v) where
  /-- What a player can know. -/
  State : Type w
  /-- The possible messages. -/
  Message : Type w
  /-- The first state of a player, with the own input. -/
  init : N → V → State
  /-- The message of a player with a state to a receiver. -/
  send : N → State → N → Message
  /-- The next state of a player after the messages of all players. -/
  step : N → State → (N → Message) → State
  /-- The number of rounds. -/
  rounds : ℕ
  /-- The decision of a player. -/
  decide : N → State → V

namespace RoundProtocol

variable {N : Type u} {V : Type v}

open scoped Classical in
/-- The states after `r` rounds. The inputs are `x`, and the players in `F` are bad. In round `r`,
the bad player `j` sends the message `b r j i` to player `i`. The states of bad players have no
meaning.

Reference: Linial, *Game-Theoretic Aspects of Computing*, in *Handbook of Game Theory* 2 (1994),
§2. -/
@[expose]
noncomputable def run (P : RoundProtocol.{u, v, w} N V) (F : Finset N) (x : N → V)
    (b : ℕ → N → N → P.Message) : ℕ → N → P.State
  | 0, i => P.init i (x i)
  | r + 1, i => P.step i (P.run F x b r i) fun j =>
      if j ∈ F then b r j i else P.send j (P.run F x b r j) i

/-- The protocol reaches agreement against `t` bad players. The good players always decide on the
same value. If all inputs are the same, then this is the value.

Reference: Linial, *Game-Theoretic Aspects of Computing*, in *Handbook of Game Theory* 2 (1994),
§2. -/
@[expose]
def ReachesAgreement (P : RoundProtocol.{u, v, w} N V) (t : ℕ) : Prop :=
  ∀ (F : Finset N) (x : N → V) (b : ℕ → N → N → P.Message), F.card ≤ t →
    (∀ i ∉ F, ∀ j ∉ F, P.decide i (P.run F x b P.rounds i) = P.decide j (P.run F x b P.rounds j)) ∧
    ∀ a, (∀ i, x i = a) → ∀ i ∉ F, P.decide i (P.run F x b P.rounds i) = a

variable {P : RoundProtocol.{u, v, w} N V} {F : Finset N} {x y : N → V}
  {b : ℕ → N → N → P.Message}

theorem run_succ_eq_step [DecidableEq N] (r : ℕ) (i : N) :
    P.run F x b (r + 1) i = P.step i (P.run F x b r i) fun j =>
      if j ∈ F then b r j i else P.send j (P.run F x b r j) i := by
  rw [run]
  congr!

/-- The inputs of the bad players do not matter for the good players. -/
theorem run_congr (h : ∀ i ∉ F, x i = y i) (r : ℕ) {i : N} (hi : i ∉ F) :
    P.run F x b r i = P.run F y b r i := by
  classical
  induction r generalizing i with
  | zero => simp only [run, h i hi]
  | succ r ih =>
    rw [run_succ_eq_step, run_succ_eq_step, ih hi]
    congr 1
    funext j
    split_ifs with hj
    · rfl
    · rw [ih hj]

/-- It is enough for validity that all good players have the same input. -/
theorem ReachesAgreement.decide_eq {t : ℕ} (h : P.ReachesAgreement t) (hF : F.card ≤ t) {a : V}
    (hx : ∀ i ∉ F, x i = a) {i : N} (hi : i ∉ F) :
    P.decide i (P.run F x b P.rounds i) = a := by
  rw [run_congr (y := fun _ => a) hx _ hi]
  exact (h F _ b hF).2 a (fun _ => rfl) i hi

/-- The protocol only uses the links of the network `G`. A player ignores all messages that are not
from neighbors or from the own player.

Reference: Linial, *Game-Theoretic Aspects of Computing*, in *Handbook of Game Theory* 2 (1994),
§2. -/
@[expose]
def UsesOnly (P : RoundProtocol.{u, v, w} N V) (G : SimpleGraph N) : Prop :=
  ∀ (i : N) (s : P.State) (m m' : N → P.Message), (∀ j, j = i ∨ G.Adj i j → m j = m' j) →
    P.step i s m = P.step i s m'

theorem usesOnly_top (P : RoundProtocol.{u, v, w} N V) : P.UsesOnly ⊤ := fun i s _ _ h => by
  congr 1
  funext j
  exact h j ((eq_or_ne j i).imp_right fun h => h.symm)

/-! ### Too many bad players -/

/-- The experiment of Fischer, Lynch and Merritt. There are two copies of each player, one for each
input. Copy `l` of player `i` listens to copy `c i l j` of player `j`. All copies follow the
protocol. -/
private def twoCopies (P : RoundProtocol.{u, v, w} N V) (a : Bool → V) (c : N → Bool → N → Bool) :
    ℕ → N → Bool → P.State
  | 0, i, l => P.init i (a l)
  | r + 1, i, l => P.step i (P.twoCopies a c r i l) fun j =>
      P.send j (P.twoCopies a c r j (c i l j)) i

/-- The bad players can send the messages from the experiment. Then the good players are in the same
situation as their copies. -/
private theorem run_eq_twoCopies {P : RoundProtocol.{u, v, w} N V} {G : SimpleGraph N}
    (hG : P.UsesOnly G) (a : Bool → V) (c : N → Bool → N → Bool) (F : Finset N) (l : N → Bool)
    (hl : ∀ i ∉ F, ∀ j ∉ F, j = i ∨ G.Adj i j → c i (l i) j = l j) (r : ℕ) {i : N} (hi : i ∉ F) :
    P.run F (fun i => a (l i)) (fun r j i => P.send j (P.twoCopies a c r j (c i (l i) j)) i) r i =
      P.twoCopies a c r i (l i) := by
  classical
  induction r generalizing i with
  | zero => rfl
  | succ r ih =>
    rw [run_succ_eq_step, twoCopies, ih hi]
    refine hG i _ _ _ fun j hij => ?_
    split_ifs with hj
    · rfl
    · rw [ih hj, hl i hi j hj hij]

/-- **A third of the players is too many.** Let there be at least two players, and let at most `t`
of them be bad. If there are at most `3 * t` players, then no protocol reaches agreement.

Reference: Linial, *Game-Theoretic Aspects of Computing*, in *Handbook of Game Theory* 2 (1994),
Theorem 2.1 (i) (Pease, Shostak and Lamport; the proof is by Fischer, Lynch and Merritt). -/
theorem not_reachesAgreement [Fintype N] [Nontrivial V] {t : ℕ} (hN : 2 ≤ Fintype.card N)
    (ht : Fintype.card N ≤ 3 * t) (P : RoundProtocol.{u, v, w} N V) : ¬ P.ReachesAgreement t := by
  classical
  intro h
  obtain ⟨a₀, a₁, ha⟩ := exists_pair_ne V
  let a : Bool → V := fun l => if l then a₁ else a₀
  -- Three groups with at most `t` players.
  let e := Fintype.equivFin N
  let g : N → ℕ := fun i => (e i).val % 3
  let G : ℕ → Finset N := fun k => {i | g i = k}
  have hG (k : ℕ) : (G k).card ≤ t := by
    rw [← Finset.card_range t]
    refine Finset.card_le_card_of_injOn (fun i => (e i).val / 3) (fun i hi => ?_)
      fun i hi j hj hij => ?_
    · have := (e i).2
      rw [Finset.mem_coe, Finset.mem_range]
      change (e i).val / 3 < t
      omega
    · have h1 : (e i).val % 3 = k := (Finset.mem_filter.1 hi).2
      have h2 : (e j).val % 3 = k := (Finset.mem_filter.1 hj).2
      have h3 : (e i).val / 3 = (e j).val / 3 := hij
      exact e.injective (Fin.ext (by omega))
  have hmem {i : N} {k : ℕ} : i ∈ G k ↔ g i = k := by simp [G]
  let i₀ : N := e.symm ⟨0, by omega⟩
  let i₁ : N := e.symm ⟨1, by omega⟩
  have h0 : g i₀ = 0 := by simp [g, i₀]
  have h1 : g i₁ = 1 := by simp [g, i₁]
  -- Between the groups `0` and `1`, the players listen to the other copy.
  let c : N → Bool → N → Bool := fun i l j => if g i ≠ 2 ∧ g j ≠ 2 ∧ g i ≠ g j then !l else l
  have key (F : Finset N) (l : N → Bool) (hl : ∀ i ∉ F, ∀ j ∉ F, c i (l i) j = l j) {i : N}
      (hi : i ∉ F) :=
    run_eq_twoCopies P.usesOnly_top a c F l (fun i hi j hj _ => hl i hi j hj) P.rounds hi
  -- Player `i₀` with the input `a₀` decides `a₀`. Here, group `1` is bad.
  have hd0 : P.decide i₀ (P.twoCopies a c P.rounds i₀ false) = a₀ := by
    have hi : i₀ ∉ G 1 := by rw [hmem, h0]; decide
    rw [← key (G 1) (fun _ => false) (fun i hi j hj => ?_) hi]
    · exact h.decide_eq (hG 1) (fun _ _ => rfl) hi
    · rw [hmem] at hi hj
      have hi3 : g i < 3 := Nat.mod_lt _ (by decide)
      have hj3 : g j < 3 := Nat.mod_lt _ (by decide)
      exact ite_eq_right (by omega)
  -- Player `i₁` with the input `a₁` decides `a₁`. Here, group `0` is bad.
  have hd1 : P.decide i₁ (P.twoCopies a c P.rounds i₁ true) = a₁ := by
    have hi : i₁ ∉ G 0 := by rw [hmem, h1]; decide
    rw [← key (G 0) (fun _ => true) (fun i hi j hj => ?_) hi]
    · exact h.decide_eq (hG 0) (fun _ _ => rfl) hi
    · rw [hmem] at hi hj
      have hi3 : g i < 3 := Nat.mod_lt _ (by decide)
      have hj3 : g j < 3 := Nat.mod_lt _ (by decide)
      exact ite_eq_right (by omega)
  -- Now group `2` is bad. Then `i₀` and `i₁` have to agree.
  have hi0 : i₀ ∉ G 2 := by rw [hmem, h0]; decide
  have hi1 : i₁ ∉ G 2 := by rw [hmem, h1]; decide
  have hl : ∀ i ∉ G 2, ∀ j ∉ G 2,
      c i (Nat.beq (g i) 1) j = Nat.beq (g j) 1 := by
    intro i hi j hj
    rw [hmem] at hi hj
    have hi3 : g i < 3 := Nat.mod_lt _ (by decide)
    have hj3 : g j < 3 := Nat.mod_lt _ (by decide)
    simp only [c]
    generalize g i = m at *
    generalize g j = n at *
    obtain rfl | rfl : m = 0 ∨ m = 1 := by omega
    all_goals obtain rfl | rfl : n = 0 ∨ n = 1 := by omega
    all_goals decide
  let l : N → Bool := fun i => Nat.beq (g i) 1
  have hagree := (h (G 2) (fun i => a (l i))
    (fun r j i => P.send j (P.twoCopies a c r j (c i (l i) j)) i) (hG 2)).1 i₀ hi0 i₁ hi1
  rw [key (G 2) l hl hi0, key (G 2) l hl hi1] at hagree
  simp only [l, h0, h1] at hagree
  exact ha (hd0.symm.trans (hagree.trans hd1))

/-- **The network needs enough links.** Let the protocol reach agreement against `t` bad players in
the network `G`. If at most `2 * t` players leave the network, then all other players are still
connected.

Reference: Linial, *Game-Theoretic Aspects of Computing*, in *Handbook of Game Theory* 2 (1994),
Theorem 2.1 (iii) (Fischer, Lynch and Merritt). -/
theorem ReachesAgreement.preconnected [Nontrivial V] {G : SimpleGraph N} {t : ℕ}
    (h : P.ReachesAgreement t) (hG : P.UsesOnly G) {S : Finset N} (hS : S.card ≤ 2 * t) :
    (G.induce {i | i ∉ S}).Preconnected := by
  classical
  rintro ⟨i₀, hi₀⟩ ⟨i₁, hi₁⟩
  by_contra hreach
  obtain ⟨a₀, a₁, ha⟩ := exists_pair_ne V
  let a : Bool → V := fun l => if l then a₁ else a₀
  -- Split `S` into two groups `C` and `D` with at most `t` players.
  obtain ⟨C, hCS, hC⟩ := Finset.exists_subset_card_eq (min_le_right t S.card)
  have hCt : C.card ≤ t := hC ▸ min_le_left _ _
  have hDt : (S \ C).card ≤ t := by
    rw [Finset.card_sdiff_of_subset hCS, hC]
    omega
  -- `A` contains the players that are connected with `i₀`.
  let A : Set N := {i | ∃ hi : i ∉ S, (G.induce {i | i ∉ S}).Reachable ⟨i₀, hi₀⟩ ⟨i, hi⟩}
  have hAS {i : N} (hi : i ∈ A) : i ∉ S := hi.1
  have h0 : i₀ ∈ A := ⟨hi₀, .refl _⟩
  have h1 : i₁ ∉ A := fun h => hreach h.2
  have hA {i j : N} (hi : i ∈ A) (hj : j ∉ S) (hij : j = i ∨ G.Adj i j) : j ∈ A := by
    rcases hij with rfl | hij
    · exact hi
    · exact ⟨hj, hi.2.trans (SimpleGraph.Adj.reachable (by exact hij))⟩
  -- Between `A` and `D`, the players listen to the other copy.
  let c : N → Bool → N → Bool := fun i l j =>
    if i ∈ A ∧ j ∈ S \ C ∨ i ∈ S \ C ∧ j ∈ A then !l else l
  have key (F : Finset N) (l : N → Bool)
      (hl : ∀ i ∉ F, ∀ j ∉ F, j = i ∨ G.Adj i j → c i (l i) j = l j) {i : N} (hi : i ∉ F) :=
    run_eq_twoCopies hG a c F l hl P.rounds hi
  have hDmem {i : N} (hi : i ∉ S) : i ∉ S \ C := fun h => hi (Finset.mem_sdiff.1 h).1
  -- If `D` is bad, then all others can have the same input.
  have hsame (l : Bool) {i : N} (hi : i ∉ S) :
      P.decide i (P.twoCopies a c P.rounds i l) = a l := by
    rw [← key (S \ C) (fun _ => l) (fun i hi j hj _ => ite_eq_right (by tauto)) (hDmem hi)]
    exact h.decide_eq hDt (fun _ _ => rfl) (hDmem hi)
  -- If `C` is bad, then the players in `A` can have another input than all others.
  let l : N → Bool := fun i => Decidable.decide (i ∈ A)
  have hl : ∀ i ∉ C, ∀ j ∉ C, j = i ∨ G.Adj i j → c i (l i) j = l j := by
    intro i hi j hj hij
    have hD {k : N} (hk : k ∉ C) : k ∈ S \ C ↔ k ∈ S := by simp [hk]
    have hij' : i = j ∨ G.Adj j i := hij.imp Eq.symm SimpleGraph.Adj.symm
    simp only [c, l, hD hi, hD hj]
    by_cases hiA : i ∈ A <;> by_cases hjA : j ∈ A
    · simp [hiA, hjA, hAS hiA, hAS hjA]
    · have : j ∈ S := by
        by_contra hjS
        exact hjA (hA hiA hjS hij)
      simp [hiA, hjA, this]
    · have : i ∈ S := by
        by_contra hiS
        exact hiA (hA hjA hiS hij')
      simp [hiA, hjA, this]
    · simp [hiA, hjA]
  have hC0 : i₀ ∉ C := fun h => hi₀ (hCS h)
  have hC1 : i₁ ∉ C := fun h => hi₁ (hCS h)
  have hagree := (h C (fun i => a (l i))
    (fun r j i => P.send j (P.twoCopies a c r j (c i (l i) j)) i) hCt).1 i₀ hC0 i₁ hC1
  rw [key C l hl hC0, key C l hl hC1, hsame _ hi₀, hsame _ hi₁] at hagree
  simp only [a, l, h0, h1, decide_true, decide_false, ite_true, Bool.false_eq_true,
    ite_false] at hagree
  exact ha hagree.symm

end RoundProtocol

end

end GameTheoryLib
