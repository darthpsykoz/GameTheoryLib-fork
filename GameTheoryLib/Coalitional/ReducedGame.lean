module

public import GameTheoryLib.Coalitional.Nucleolus

import GameTheoryLib.Coalitional.Kohlberg
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Reduced games and consistency

All players agree on a payoff vector `x`, and then the players in `S` want to share their part
again. A part `R` of `S` can work with some players outside `S`, who receive what `x` gives them.
This defines the reduced game of Davis and Maschler on `S`.

The core is consistent: if `x` is in the core, then its part is in the core of every reduced game.
Conversely, it is enough to check the reduced games of all pairs of players. The prenucleolus is
consistent as well.
-/

namespace GameTheoryLib.CoalitionalGame

public section

variable {N : Type*} [Fintype N] [DecidableEq N]

/-- The players in `R`, who are all in `S`, as a coalition of the whole game. -/
@[expose]
def liftCoalition {S : Finset N} (R : Finset S) : Finset N := R.map (Function.Embedding.subtype _)

/-- The **reduced game** of Davis and Maschler for the players in `S` at the payoff vector `x`. A
coalition of them, except for `S` itself, can hire players outside `S` for the payoffs in `x`.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Definition 18.46. -/
@[expose]
def reducedGame (G : CoalitionalGame N ℝ) (S : Finset N) (x : N → ℝ) : CoalitionalGame S ℝ where
  worth R := if R = ∅ then 0 else if R = Finset.univ then ∑ i ∈ S, x i else
    Sᶜ.powerset.sup' ⟨∅, Finset.empty_mem_powerset _⟩
      fun Q => G.worth (liftCoalition R ∪ Q) - ∑ i ∈ Q, x i
  worth_empty := ite_eq_left rfl

variable {G : CoalitionalGame N ℝ} {S : Finset N} {x : N → ℝ} {R : Finset S}

omit [Fintype N] [DecidableEq N] in
private theorem sum_liftCoalition (R : Finset S) (y : N → ℝ) :
    ∑ i ∈ liftCoalition R, y i = ∑ i ∈ R, y i := by
  simp [liftCoalition]

omit [Fintype N] [DecidableEq N] in
private theorem liftCoalition_subset (R : Finset S) : liftCoalition R ⊆ S := by
  intro i hi
  obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 hi
  exact j.2

private theorem disjoint_liftCoalition {Q : Finset N} (hQ : Q ⊆ Sᶜ) :
    Disjoint (liftCoalition R) Q :=
  Finset.disjoint_left.2 fun _ hi hi' => Finset.mem_compl.1 (hQ hi') (liftCoalition_subset R hi)

@[simp]
theorem worth_reducedGame_univ : (G.reducedGame S x).worth Finset.univ = ∑ i ∈ S, x i := by
  simp only [reducedGame, ↓reduceIte, ite_eq_right_iff]
  intro h
  rw [← Finset.sum_coe_sort S, h, Finset.sum_empty]

/-- The excess of a coalition in the reduced game is the largest excess that it reaches with players
outside `S`. -/
theorem isGreatest_excess_reducedGame (h : R.Nonempty) (h' : R ≠ Finset.univ) :
    IsGreatest {a | ∃ Q ⊆ Sᶜ, G.excess x (liftCoalition R ∪ Q) = a}
      ((G.reducedGame S x).excess (fun i => x i) R) := by
  have key {Q : Finset N} (hQ : Q ⊆ Sᶜ) : G.excess x (liftCoalition R ∪ Q) =
      G.worth (liftCoalition R ∪ Q) - ∑ i ∈ Q, x i - ∑ i ∈ R, x i := by
    rw [excess, Finset.sum_union (disjoint_liftCoalition hQ), sum_liftCoalition]
    ring
  have hw : (G.reducedGame S x).worth R = Sᶜ.powerset.sup' ⟨∅, Finset.empty_mem_powerset _⟩
      fun Q => G.worth (liftCoalition R ∪ Q) - ∑ i ∈ Q, x i := by
    simp only [reducedGame, h.ne_empty, h', ↓reduceIte]
  constructor
  · obtain ⟨Q, hQ, hmax⟩ := Finset.exists_mem_eq_sup' (s := Sᶜ.powerset)
      ⟨∅, Finset.empty_mem_powerset _⟩ fun Q => G.worth (liftCoalition R ∪ Q) - ∑ i ∈ Q, x i
    rw [Finset.mem_powerset] at hQ
    exact ⟨Q, hQ, by rw [key hQ, excess, hw, hmax]⟩
  · rintro _ ⟨Q, hQ, rfl⟩
    rw [key hQ, excess, hw]
    exact sub_le_sub_right (Finset.le_sup'
      (fun Q => G.worth (liftCoalition R ∪ Q) - ∑ i ∈ Q, x i) (Finset.mem_powerset.2 hQ)) _

private theorem excess_reducedGame_univ :
    (G.reducedGame S x).excess (fun i => x i) Finset.univ = 0 := by
  rw [excess, worth_reducedGame_univ, Finset.sum_coe_sort S, sub_self]

/-- **The core is consistent.**

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Theorem 18.48. -/
theorem restrict_mem_core_reducedGame (hx : x ∈ G.core) (S : Finset N) :
    (fun i : S => x i) ∈ (G.reducedGame S x).core := by
  refine ⟨by rw [worth_reducedGame_univ, Finset.sum_coe_sort S], fun R => sub_nonpos.1 ?_⟩
  change (G.reducedGame S x).excess (fun i => x i) R ≤ 0
  rcases R.eq_empty_or_nonempty with rfl | h
  · exact (excess_empty _ _).le
  · by_cases h' : R = Finset.univ
    · rw [h', excess_reducedGame_univ]
    · obtain ⟨Q, -, hQ⟩ := (isGreatest_excess_reducedGame (G := G) (x := x) h h').1
      rw [← hQ]
      exact sub_nonpos.2 (hx.2 _)

/-- **Two players at a time.** An efficient payoff vector is in the core if its part for any two
players is in the core of their reduced game.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Theorem 18.50. -/
theorem mem_core_of_forall_pair (hx : ∑ i, x i = G.worth Finset.univ)
    (h : ∀ i j, i ≠ j → (fun k : ({i, j} : Finset N) => x k) ∈ (G.reducedGame {i, j} x).core) :
    x ∈ G.core := by
  refine ⟨hx, fun S => sub_nonpos.1 ?_⟩
  change G.excess x S ≤ 0
  rcases S.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
  · exact (excess_empty _ _).le
  by_cases hS : ∀ j, j ∈ S
  · rw [Finset.eq_univ_iff_forall.2 hS, excess, hx, sub_self]
  push Not at hS
  obtain ⟨j, hj⟩ := hS
  have hij : i ≠ j := fun h => hj (h ▸ hi)
  let i' : ({i, j} : Finset N) := ⟨i, by simp⟩
  let j' : ({i, j} : Finset N) := ⟨j, by simp⟩
  have hne : ({i'} : Finset ({i, j} : Finset N)) ≠ Finset.univ := fun h => by
    have : j' ∈ ({i'} : Finset ({i, j} : Finset N)) := h ▸ Finset.mem_univ _
    exact hij (congrArg Subtype.val (Finset.mem_singleton.1 this)).symm
  have hle := (isGreatest_excess_reducedGame (G := G) (x := x)
    (Finset.singleton_nonempty i') hne).2 ⟨S.erase i, fun k hk => ?_, rfl⟩
  · have hS' : liftCoalition {i'} ∪ S.erase i = S := by
      simp [liftCoalition, i', Finset.insert_erase hi]
    rw [hS'] at hle
    exact hle.trans (sub_nonpos.2 ((h i j hij).2 _))
  · have := Finset.mem_erase.1 hk
    simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨this.1, fun h => hj (h ▸ this.2)⟩

/-- **The prenucleolus is consistent.**

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Theorem 21.36. -/
theorem restrict_mem_prenucleolus_reducedGame (hx : x ∈ G.prenucleolus) (S : Finset N) :
    (fun i : S => x i) ∈ (G.reducedGame S x).prenucleolus := by
  refine mem_prenucleolus_iff.2 ⟨by rw [worth_reducedGame_univ, Finset.sum_coe_sort S],
    fun a ⟨R₀, hR₀⟩ => ?_⟩
  refine (isBalancedCollection_iff ⟨R₀, hR₀, (mem_excessLevel.1 hR₀).1⟩).2 fun y hy hD R hR => ?_
  -- Transfers between the players in `S` are also transfers in the whole game.
  let z (i : N) : ℝ := if h : i ∈ S then y ⟨i, h⟩ else 0
  have hzS (R : Finset S) {Q : Finset N} (hQ : Q ⊆ Sᶜ) :
      ∑ i ∈ liftCoalition R ∪ Q, z i = ∑ i ∈ R, y i := by
    rw [Finset.sum_union (disjoint_liftCoalition hQ), sum_liftCoalition,
      Finset.sum_eq_zero fun i hi => dite_eq_right (Finset.mem_compl.1 (hQ hi)), add_zero]
    exact Finset.sum_congr rfl fun i _ => dite_eq_left i.2
  have hsplit (T : Finset N) : ∃ (R : Finset S) (Q : Finset N), Q ⊆ Sᶜ ∧
      liftCoalition R ∪ Q = T := by
    refine ⟨T.subtype (· ∈ S), T \ S, fun i hi => ?_, ?_⟩
    · exact Finset.mem_compl.2 (Finset.mem_sdiff.1 hi).2
    · ext i
      simp only [liftCoalition, Finset.subtype_map, Finset.mem_union, Finset.mem_filter,
        Finset.mem_sdiff]
      tauto
  have hz : ∑ i, z i = 0 := by
    obtain ⟨R, Q, hQ, hT⟩ := hsplit Finset.univ
    rw [← hT, hzS R hQ]
    have : R = Finset.univ := Finset.eq_univ_iff_forall.2 fun i => by
      have hi : (i : N) ∈ liftCoalition R ∪ Q := hT ▸ Finset.mem_univ _
      rcases Finset.mem_union.1 hi with hi | hi
      · simpa [liftCoalition] using hi
      · exact absurd i.2 (Finset.mem_compl.1 (hQ hi))
    rw [this, hy]
  have hpos : ∀ T ∈ G.excessLevel x a, 0 ≤ ∑ i ∈ T, z i := by
    intro T hT
    obtain ⟨R, Q, hQ, rfl⟩ := hsplit T
    rw [hzS R hQ]
    rcases R.eq_empty_or_nonempty with rfl | h
    · simp
    · by_cases h' : R = Finset.univ
      · rw [h', hy]
      · exact hD R (mem_excessLevel.2 ⟨h, (mem_excessLevel.1 hT).2.trans
          ((isGreatest_excess_reducedGame h h').2 ⟨Q, hQ, rfl⟩)⟩)
  by_cases h' : R = Finset.univ
  · rw [h', hy]
  obtain ⟨h, ha⟩ := mem_excessLevel.1 hR
  obtain ⟨Q, hQ, hmax⟩ := (isGreatest_excess_reducedGame (G := G) (x := x) h h').1
  have hne : (liftCoalition R ∪ Q).Nonempty := (h.map (f := Function.Embedding.subtype _)).mono
    Finset.subset_union_left
  have hT : liftCoalition R ∪ Q ∈ G.excessLevel x a := mem_excessLevel.2 ⟨hne, hmax ▸ ha⟩
  rw [← hzS R hQ]
  exact (isBalancedCollection_iff ⟨_, hT, hne⟩).1
    ((mem_prenucleolus_iff.1 hx).2 a ⟨_, hT⟩) z hz hpos _ hT

end

end GameTheoryLib.CoalitionalGame
