module

public import GameTheoryLib.Coalitional.ShapleyMarginal

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The Shapley value in subgames

The Shapley value of a coalition `A` shares the worth of `A` in the subgame of its members. These
payoffs have balanced contributions: what player `i` loses if `j` leaves is what `j` loses if `i`
leaves. Nothing else shares the worth of every coalition in this way.

In the reduced game of Hart and Mas-Colell, some players work with everybody who is not in the
reduced game, and pay them according to a rule. The Shapley value does not change in this reduced
game. It is the only rule that has this property and that is efficient, symmetric, and covariant.
-/

namespace GameTheoryLib.CoalitionalGame

public section

variable {N K : Type*} [DecidableEq N] [Field K]

/-! ### Balanced contributions -/

section Balanced

variable [CharZero K]

/-- **Balanced contributions.** Two members of a coalition lose the same amount if the other one
leaves.

Reference: Winter, *The Shapley Value*, §5. -/
theorem shapleyValueOn_sub_erase (G : CoalitionalGame N K) (A : Finset N) (i j : N) :
    G.shapleyValueOn A i - G.shapleyValueOn (A.erase j) i =
      G.shapleyValueOn A j - G.shapleyValueOn (A.erase i) j := by
  simp only [← hartMasColellPotential_sub_erase_eq_shapleyValueOn, Finset.erase_right_comm (a := j)]
  ring

/-- The Shapley values of the subgames are the only payoffs that share the worth of each coalition
and have balanced contributions. No symmetry is needed.

Reference: Winter, *The Shapley Value*, §5, states this with symmetry as another assumption. -/
theorem eq_shapleyValueOn_of_balanced {G : CoalitionalGame N K} {ψ : Finset N → N → K}
    (hsum : ∀ A, ∑ i ∈ A, ψ A i = G.worth A)
    (hbal : ∀ A, ∀ i ∈ A, ∀ j ∈ A, i ≠ j → ψ A i - ψ (A.erase j) i = ψ A j - ψ (A.erase i) j)
    {A : Finset N} {i : N} (hi : i ∈ A) : ψ A i = G.shapleyValueOn A i := by
  induction A using Finset.strongInduction generalizing i with
  | H A ih =>
    have hdiff (j : N) (hj : j ∈ A) : ψ A i - ψ A j =
        G.shapleyValueOn A i - G.shapleyValueOn A j := by
      rcases eq_or_ne i j with rfl | hij
      · rw [sub_self, sub_self]
      have h₁ := ih _ (Finset.erase_ssubset hj) (Finset.mem_erase.2 ⟨hij, hi⟩)
      have h₂ := ih _ (Finset.erase_ssubset hi) (Finset.mem_erase.2 ⟨hij.symm, hj⟩)
      linear_combination hbal A i hi j hj hij - G.shapleyValueOn_sub_erase A i j + h₁ - h₂
    have h := Finset.sum_congr rfl hdiff
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hsum, sum_shapleyValueOn,
      sub_left_inj, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul] at h
    exact mul_left_cancel₀ (Nat.cast_ne_zero.2 (Finset.card_ne_zero_of_mem hi)) h

end Balanced

/-! ### Additive games -/

omit [DecidableEq N] in
/-- The game in which each player adds a fixed amount to every coalition. -/
@[expose]
def additiveGame (a : N → K) : CoalitionalGame N K where
  worth S := ∑ i ∈ S, a i
  worth_empty := Finset.sum_empty

/-- In an additive game, all players get what they add. -/
theorem shapleyValueOn_additiveGame [CharZero K] (a : N → K) {A : Finset N} {i : N} (hi : i ∈ A) :
    (additiveGame a).shapleyValueOn A i = a i :=
  (eq_shapleyValueOn_of_balanced (ψ := fun _ => a) (fun _ => rfl)
    (fun _ _ _ _ _ _ => by rw [sub_self, sub_self]) hi).symm

/-! ### The reduced game of Hart and Mas-Colell -/

/-- The **reduced game** of Hart and Mas-Colell for the players in `T`, who are members of `A`. A
coalition of them works with all players in `A` outside `T` and pays them according to the rule
`φ`. Here `φ G B` are the payoffs in the subgame of `B`. Players outside `T` do not matter.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Definition 19.33. -/
@[expose]
def hartMasColellReduced (φ : CoalitionalGame N K → Finset N → N → K) (G : CoalitionalGame N K)
    (A T : Finset N) : CoalitionalGame N K where
  worth S := if S ∩ T = ∅ then 0 else
    G.worth (S ∩ T ∪ A \ T) - ∑ i ∈ A \ T, φ G (S ∩ T ∪ A \ T) i
  worth_empty := ite_eq_left (Finset.empty_inter T)

section Reduced

variable [CharZero K]

/-- The potential of the reduced game counts only what the players in the reduced game add. -/
private theorem potential_reduced (G : CoalitionalGame N K) {A T S : Finset N} (hS : S ⊆ T) :
    (hartMasColellReduced shapleyValueOn G A T).hartMasColellPotential S =
      G.hartMasColellPotential (S ∪ A \ T) - G.hartMasColellPotential (A \ T) := by
  symm
  refine eq_hartMasColellPotential
    (P := fun S => G.hartMasColellPotential (S ∪ A \ T) - G.hartMasColellPotential (A \ T))
    (by simp) fun B hB => ?_
  have hBT := hB.trans hS
  have hdisj : Disjoint B (A \ T) := Finset.disjoint_left.2 fun i hi hi' =>
    (Finset.mem_sdiff.1 hi').2 (hBT hi)
  have hterm (i : N) (hi : i ∈ B) :
      G.hartMasColellPotential (B ∪ A \ T) - G.hartMasColellPotential (A \ T) -
        (G.hartMasColellPotential (B.erase i ∪ A \ T) - G.hartMasColellPotential (A \ T)) =
          G.shapleyValueOn (B ∪ A \ T) i := by
    rw [← hartMasColellPotential_sub_erase_eq_shapleyValueOn, Finset.erase_union_distrib,
      Finset.erase_eq_of_notMem (Finset.disjoint_left.1 hdisj hi)]
    ring
  rw [Finset.sum_congr rfl hterm]
  simp only [hartMasColellReduced, Finset.inter_eq_left.2 hBT]
  split_ifs with h
  · rw [h, Finset.sum_empty]
  · rw [← G.sum_shapleyValueOn (B ∪ A \ T), Finset.sum_union hdisj, add_sub_cancel_right]

/-- **The Shapley value is consistent.** The players in `T` get in their reduced game what they get
in `A`.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Theorem 19.38. -/
theorem shapleyValueOn_hartMasColellReduced (G : CoalitionalGame N K) {A T : Finset N}
    (hT : T ⊆ A) {i : N} (hi : i ∈ T) :
    (hartMasColellReduced shapleyValueOn G A T).shapleyValueOn T i = G.shapleyValueOn A i := by
  have h : T.erase i ∪ A \ T = A.erase i := by
    ext j
    simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_sdiff]
    by_cases hj : j ∈ T
    · simp [hj, hT hj]
    · simp only [hj, and_false, false_or, not_false_eq_true, and_true]
      exact ⟨fun h => ⟨fun h' => hj (h' ▸ hi), h⟩, fun h => h.2⟩
  rw [← hartMasColellPotential_sub_erase_eq_shapleyValueOn, potential_reduced G subset_rfl,
    potential_reduced G (Finset.erase_subset i T), Finset.union_sdiff_of_subset hT, h,
    sub_sub_sub_cancel_right, hartMasColellPotential_sub_erase_eq_shapleyValueOn]

end Reduced

/-! ### The characterization -/

/-- The properties of the Shapley value in the theorem of Hart and Mas-Colell. The rule `φ` gives
the payoffs `φ G A` in the subgame of each coalition `A`.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Theorem 19.39. Covariance is only
assumed for additive games that are added, and not for a change of the unit. -/
structure SatisfiesConsistencyAxioms (φ : CoalitionalGame N K → Finset N → N → K) : Prop where
  /-- The payoffs share the worth of the coalition. -/
  sum_eq : ∀ G A, ∑ i ∈ A, φ G A i = G.worth A
  /-- Members who are interchangeable in the subgame receive the same payoff. -/
  eq_of_areInterchangeable : ∀ G A, ∀ i ∈ A, ∀ j ∈ A,
    (G.restrict A).AreInterchangeable i j → φ G A i = φ G A j
  /-- If a player adds another fixed amount to every coalition, then this player gets it. -/
  add_additiveGame : ∀ G A a, ∀ i ∈ A, φ (G + additiveGame a) A i = φ G A i + a i
  /-- The payoffs do not change in the reduced games. -/
  consistent : ∀ G A T, T ⊆ A → ∀ i ∈ T, φ (hartMasColellReduced φ G A T) T i = φ G A i

variable [CharZero K]

/-- The Shapley value has the properties. -/
theorem satisfiesConsistencyAxioms_shapleyValueOn :
    SatisfiesConsistencyAxioms (shapleyValueOn : CoalitionalGame N K → Finset N → N → K) where
  sum_eq G A := G.sum_shapleyValueOn A
  eq_of_areInterchangeable G A i hi j hj h := by
    have hr (k : N) : G.shapleyValueOn A k = (G.restrict A).shapleyValueOn A k :=
      shapleyValueOn_congr fun S hS _ hS' => by
        simp only [restrict, Finset.inter_eq_left.2 hS, Finset.inter_eq_left.2 hS']
    rw [hr, hr, h.shapleyValueOn_eq hi hj]
  add_additiveGame G A a i hi := by rw [shapleyValueOn_add, shapleyValueOn_additiveGame a hi]
  consistent G _ _ hT _ hi := G.shapleyValueOn_hartMasColellReduced hT hi

omit [CharZero K] in
/-- Two players share the surplus equally, so the difference between them is the one without
cooperation. -/
private theorem SatisfiesConsistencyAxioms.pair {φ : CoalitionalGame N K → Finset N → N → K}
    (h : SatisfiesConsistencyAxioms φ) (G : CoalitionalGame N K) (i j : N) :
    φ G {i, j} i - φ G {i, j} j = G.worth {i} - G.worth {j} := by
  -- Take from both players what they are worth alone.
  let a (k : N) : K := -G.worth {k}
  have hi : i ∈ ({i, j} : Finset N) := by simp
  have hj : j ∈ ({i, j} : Finset N) := by simp
  have hsym := h.eq_of_areInterchangeable (G + additiveGame a) {i, j} i hi j hj fun S hiS hjS => by
    have hS : S ∩ {i, j} = ∅ := by
      ext k
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty,
        iff_false, not_and, not_or]
      exact fun hk => ⟨fun h => hiS (h ▸ hk), fun h => hjS (h ▸ hk)⟩
    simp only [restrict, Finset.insert_inter_of_mem hi, Finset.insert_inter_of_mem hj, hS,
      worth_add, additiveGame, insert_empty_eq, Finset.sum_singleton, a, add_neg_cancel]
  rw [h.add_additiveGame _ _ _ i hi, h.add_additiveGame _ _ _ j hj] at hsym
  simp only [a] at hsym
  linear_combination hsym

/-- **The theorem of Hart and Mas-Colell.** The Shapley value is the only rule for all subgames that
is efficient, symmetric, covariant, and consistent.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Theorem 19.39. -/
theorem SatisfiesConsistencyAxioms.eq_shapleyValueOn {φ : CoalitionalGame N K → Finset N → N → K}
    (h : SatisfiesConsistencyAxioms φ) (G : CoalitionalGame N K) {A : Finset N} {i : N}
    (hi : i ∈ A) : φ G A i = G.shapleyValueOn A i := by
  refine eq_shapleyValueOn_of_balanced (h.sum_eq G) (fun A i hi j hj hij => ?_) hi
  have hT : ({i, j} : Finset N) ⊆ A := by
    simp [Finset.insert_subset_iff, hi, hj]
  -- In the reduced game of two players, each of them alone gets the payoff without the other.
  have key {k l : N} (hkl : k ≠ l) (hk : k ∈ A) (hkT : k ∈ ({i, j} : Finset N))
      (hl : ({i, j} : Finset N).erase k = {l}) :
      (hartMasColellReduced φ G A {i, j}).worth {k} = φ G (A.erase l) k := by
    have hset : {k} ∪ A \ {i, j} = A.erase l := by
      rw [← Finset.insert_erase hkT, hl]
      ext m
      simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_sdiff, Finset.mem_insert,
        Finset.mem_erase, not_or]
      constructor
      · rintro (rfl | h)
        exacts [⟨hkl, hk⟩, ⟨h.2.2, h.1⟩]
      · rintro ⟨h₁, h₂⟩
        by_cases hm : m = k
        exacts [.inl hm, .inr ⟨h₂, hm, h₁⟩]
    have hkQ : k ∉ A \ {i, j} := fun h' => (Finset.mem_sdiff.1 h').2 hkT
    have hsum := h.sum_eq G ({k} ∪ A \ {i, j})
    rw [Finset.sum_union (Finset.disjoint_singleton_left.2 hkQ), Finset.sum_singleton] at hsum
    simp only [hartMasColellReduced, Finset.singleton_inter_of_mem hkT,
      Finset.singleton_ne_empty, ↓reduceIte]
    rw [← hset]
    linear_combination -hsum
  have hp := h.pair (hartMasColellReduced φ G A {i, j}) i j
  rw [h.consistent G A _ hT i (by simp), h.consistent G A _ hT j (by simp),
    key hij hi (by simp) (Finset.erase_insert (by simpa using hij)),
    key hij.symm hj (by simp) (by
      rw [Finset.pair_comm, Finset.erase_insert (by simpa using hij.symm)])] at hp
  linear_combination hp

end

end GameTheoryLib.CoalitionalGame
