module

public import GameTheoryLib.Coalitional.CoreAxioms
public import GameTheoryLib.Coalitional.Kernel
public import GameTheoryLib.Coalitional.ShapleyConsistency

import Mathlib.Tactic.Linarith

/-!
# The prekernel in reduced games

In the reduced game of Davis and Maschler, two players have the same surplus against each other as
in the whole game (`surplus_reducedAlong`). So the prekernel is consistent
(`comp_mem_prekernel_reducedAlong`), and it is enough to check the reduced games of all pairs of
players (`mem_prekernel_top_iff_forall_pair`).

Peleg's theorem says that the prekernel is the only solution with these properties, if the solution
is also nonempty, efficient, symmetric and covariant (`satisfiesPrekernelAxioms_iff`).

Reference: Maschler, *The Bargaining Set, Kernel, and Nucleolus*, in: *Handbook of Game Theory* 1
(1992), ch. 18, §6.
-/

namespace GameTheoryLib

public section

open Finset CoalitionalGame

namespace CoalitionalGame

variable {M N : Type*} [Fintype M] [DecidableEq M] [Fintype N] [DecidableEq N]
  {G : CoalitionalGame N ℝ} {ι : M ↪ N} {x : N → ℝ}

/-- **The reduced game keeps the surpluses.** -/
theorem surplus_reducedAlong {i j : M} (hij : i ≠ j) :
    (G.reducedAlong ι x).surplus (x ∘ ι) i j = G.surplus x (ι i) (ι j) := by
  have hmem {R : Finset M} {Q : Finset N} (hQ : Q ⊆ (univ.map ι)ᶜ) (k : M) :
      ι k ∈ R.map ι ∪ Q ↔ k ∈ R := by
    have : ι k ∉ Q := fun h => mem_compl.1 (hQ h) (mem_map_of_mem ι (mem_univ k))
    simp [this]
  have hsum {R : Finset M} {Q : Finset N} (hQ : Q ⊆ (univ.map ι)ᶜ) :
      ∑ k ∈ R.map ι ∪ Q, x k = ∑ k ∈ R, x (ι k) + ∑ k ∈ Q, x k := by
    rw [sum_union (disjoint_left.2 fun k hk hk' => ?_), sum_map]
    exact mem_compl.1 (hQ hk') (map_subset_map.2 (subset_univ R) hk)
  refine le_antisymm ((surplus_le_iff hij).2 fun R hi hj => ?_)
    ((surplus_le_iff (ι.injective.ne hij)).2 fun T hi hj => ?_)
  · rw [excess, sub_le_iff_le_add]
    refine worth_reducedAlong_le ⟨i, hi⟩ (fun h => hj (h ▸ mem_univ j)) fun Q hQ => ?_
    have h₁ := excess_le_surplus (G := G) (x := x) ((hmem (R := R) hQ i).2 hi)
      fun h => hj ((hmem hQ j).1 h)
    rw [excess, hsum hQ] at h₁
    simp only [Function.comp_apply]
    linarith
  · have hi' : i ∈ univ.filter fun k => ι k ∈ T := by simpa using hi
    have hj' : j ∉ univ.filter fun k => ι k ∈ T := by simpa using hj
    have hQ : T \ univ.map ι ⊆ (univ.map ι)ᶜ := fun k hk => mem_compl.2 (mem_sdiff.1 hk).2
    have hT : (univ.filter fun k => ι k ∈ T).map ι ∪ T \ univ.map ι = T := by
      ext k
      by_cases hk : ∃ m, ι m = k
      · obtain ⟨m, rfl⟩ := hk
        simp
      · have h₁ (m : M) : ι m ≠ k := fun h => hk ⟨m, h⟩
        simp [h₁]
    have h₁ := le_worth_reducedAlong (G := G) (x := x) ⟨i, hi'⟩
      (fun h => hj' (eq_univ_iff_forall.1 h j)) hQ
    have h₂ := hsum (R := univ.filter fun k => ι k ∈ T) hQ
    have h₃ := excess_le_surplus (G := G.reducedAlong ι x) (x := x ∘ ι) hi' hj'
    rw [hT] at h₁ h₂
    rw [excess] at h₃ ⊢
    simp only [Function.comp_apply] at h₃
    linarith

/-- The players in a reduced game share its worth. -/
theorem sum_comp_eq_worth_reducedAlong (hx : ∑ i, x i = G.worth univ) (ι : M ↪ N) :
    ∑ m, (x ∘ ι) m = (G.reducedAlong ι x).worth univ := by
  rcases isEmpty_or_nonempty M with h | h
  · simp [univ_eq_empty]
  · have h₁ := sum_add_sum_compl (univ.map ι) x
    rw [sum_map] at h₁
    rw [worth_reducedAlong_univ, ← hx, ← h₁, add_sub_cancel_right]
    rfl

/-- **The prekernel is consistent.** If `x` shares the worth of all players, then the reduced game
is the one of Davis and Maschler, see `reducedAlong_subtype`.

Reference: Maschler, *The Bargaining Set, Kernel, and Nucleolus*, in: *Handbook of Game Theory* 1
(1992), ch. 18, Theorem 6.5. -/
theorem comp_mem_prekernel_reducedAlong (hx : x ∈ G.prekernel ⊤) (ι : M ↪ N) :
    x ∘ ι ∈ (G.reducedAlong ι x).prekernel ⊤ := by
  rw [mem_prekernel_top] at hx
  refine mem_prekernel_top.2 ⟨sum_comp_eq_worth_reducedAlong hx.1 ι, fun i j hij => ?_⟩
  rw [surplus_reducedAlong hij, surplus_reducedAlong hij.symm]
  exact hx.2 _ _ (ι.injective.ne hij)

/-- **Pairs of players are enough.** A payoff vector that shares the worth of all players is in the
prekernel if and only if, for each pair of players, its part is in the prekernel of the reduced
game.

Reference: Maschler, *The Bargaining Set, Kernel, and Nucleolus*, in: *Handbook of Game Theory* 1
(1992), ch. 18, Theorem 6.5. -/
theorem mem_prekernel_top_iff_forall_pair (hx : ∑ i, x i = G.worth univ) :
    x ∈ G.prekernel ⊤ ↔ ∀ i j, i ≠ j →
      (fun k : ({i, j} : Finset N) => x k) ∈ (G.reducedGame {i, j} x).prekernel ⊤ := by
  simp only [← reducedAlong_subtype hx]
  refine ⟨fun h i j _ => comp_mem_prekernel_reducedAlong h _,
    fun h => mem_prekernel_top.2 ⟨hx, fun i j hij => ?_⟩⟩
  have hne : (⟨i, by simp⟩ : ({i, j} : Finset N)) ≠ ⟨j, by simp⟩ := by simpa using hij
  have h₁ := (mem_prekernel_top.1 (h i j hij)).2 _ _ hne
  exact (surplus_reducedAlong hne).symm.trans (h₁.trans (surplus_reducedAlong hne.symm))

/-- In the prekernel, two players who are interchangeable get the same. -/
theorem AreInterchangeable.eq_of_mem_prekernel {i j : N} (h : G.AreInterchangeable i j)
    (hx : x ∈ G.prekernel ⊤) : x i = x j := by
  by_contra hne
  have hij : i ≠ j := fun h' => hne (h' ▸ rfl)
  have hs := (mem_prekernel_top.1 hx).2 i j hij
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · refine (surplus_lt_surplus_of_forall hij fun S hi hj => ?_).ne' hs
    rw [h S hi hj]
    linarith
  · refine (surplus_lt_surplus_of_forall hij.symm fun S hj hi => ?_).ne hs
    rw [h S hi hj]
    linarith

/-- If each player adds a fixed amount to every coalition, then the players get these amounts in
addition. -/
theorem add_mem_prekernel (hx : x ∈ G.prekernel ⊤) (a : N → ℝ) :
    x + a ∈ (G + additiveGame a).prekernel ⊤ := by
  have hs (i j : N) : (G + additiveGame a).surplus (x + a) i j = G.surplus x i j := by
    refine iSup_congr fun S => ?_
    simp only [excess, worth_add, additiveGame, Pi.add_apply, sum_add_distrib]
    exact add_sub_add_right_eq_sub _ _ _
  rw [mem_prekernel_top] at hx ⊢
  refine ⟨?_, fun i j hij => by rw [hs, hs, hx.2 i j hij]⟩
  simp only [Pi.add_apply, sum_add_distrib, hx.1, worth_add, additiveGame]

end CoalitionalGame

namespace CoalitionalSolution

variable {U : Type*} [DecidableEq U]

/-- The properties of the prekernel in Peleg's theorem.

Reference: Maschler, *The Bargaining Set, Kernel, and Nucleolus*, in: *Handbook of Game Theory* 1
(1992), ch. 18, Theorem 6.5. Less is assumed here. Covariance is only for additive games that are
added, and not for a change of the unit, and reduced games are only for two players. -/
structure SatisfiesPrekernelAxioms (σ : CoalitionalSolution U) : Prop where
  /-- There is a solution for each game. -/
  nonempty : ∀ N G, (σ N G).Nonempty
  /-- The players share what all of them are worth. -/
  sum_eq : ∀ N G, ∀ x ∈ σ N G, ∑ i, x i = G.worth univ
  /-- Players who are interchangeable get the same. -/
  eq_of_areInterchangeable : ∀ N G, ∀ x ∈ σ N G, ∀ i j, G.AreInterchangeable i j → x i = x j
  /-- If each player adds a fixed amount to every coalition, then the players get these amounts in
  addition. -/
  add_additiveGame : ∀ N G, ∀ x ∈ σ N G, ∀ a, x + a ∈ σ N (G + additiveGame a)
  /-- What two players get is a solution of their reduced game. -/
  consistent : ∀ N G, ∀ x ∈ σ N G, ∀ (S : Finset U) (h : S ⊆ N), S.card = 2 →
    x ∘ inclusion h ∈ σ S (G.reducedAlong (inclusion h) x)
  /-- If this is true for each pair of players, then the payoff vector is a solution. -/
  converse_consistent : ∀ N G x, ∑ i, x i = G.worth univ →
    (∀ (S : Finset U) (h : S ⊆ N), S.card = 2 →
      x ∘ inclusion h ∈ σ S (G.reducedAlong (inclusion h) x)) → x ∈ σ N G

/-- The prekernel has all the properties. -/
theorem satisfiesPrekernelAxioms_prekernel :
    SatisfiesPrekernelAxioms fun (N : Finset U) (G : CoalitionalGame N ℝ) => G.prekernel ⊤ where
  nonempty _ G := G.existsUnique_mem_prenucleolus.exists.imp fun _ h =>
    prenucleolus_subset_prekernel h
  sum_eq _ _ _ hx := (mem_prekernel_top.1 hx).1
  eq_of_areInterchangeable _ _ _ hx _ _ h := h.eq_of_mem_prekernel hx
  add_additiveGame _ _ _ hx a := add_mem_prekernel hx a
  consistent _ _ _ hx _ _ _ := comp_mem_prekernel_reducedAlong hx _
  converse_consistent N G x hx h := by
    refine mem_prekernel_top.2 ⟨hx, fun i j hij => ?_⟩
    have hS : ({(i : U), (j : U)} : Finset U) ⊆ N :=
      insert_subset_iff.2 ⟨i.2, singleton_subset_iff.2 j.2⟩
    have hne : (⟨i, by simp⟩ : ({(i : U), (j : U)} : Finset U)) ≠ ⟨j, by simp⟩ :=
      fun h' => hij (Subtype.ext (Subtype.mk.inj h'))
    have h₁ := (mem_prekernel_top.1
      (h _ hS (card_pair fun h' => hij (Subtype.ext h')))).2 _ _ hne
    exact (surplus_reducedAlong hne).symm.trans (h₁.trans (surplus_reducedAlong hne.symm))

variable {σ τ : CoalitionalSolution U}

/-- Two players get more or less than their own worth by the same amount. -/
private theorem SatisfiesPrekernelAxioms.pair (h : SatisfiesPrekernelAxioms σ) {S : Finset U}
    (hS : S.card = 2) {G : CoalitionalGame S ℝ} {x : S → ℝ} (hx : x ∈ σ S G) (i j : S) :
    x i - G.worth {i} = x j - G.worth {j} := by
  by_cases hij : i = j
  · rw [hij]
  have huniv : ({i, j} : Finset S) = univ :=
    eq_univ_of_card _ (by rw [card_pair hij, Fintype.card_coe, hS])
  have h₁ := h.eq_of_areInterchangeable S _ _
    (h.add_additiveGame S G x hx fun k => -G.worth {k}) i j fun T hi hj => by
      have hT : T = ∅ := by
        refine eq_empty_of_forall_notMem fun k hk => ?_
        have : k ∈ ({i, j} : Finset S) := huniv ▸ mem_univ k
        rcases mem_insert.1 this with rfl | hk'
        · exact hi hk
        · exact hj (mem_singleton.1 hk' ▸ hk)
      simp [hT, additiveGame]
  simpa [sub_eq_add_neg] using h₁

private theorem SatisfiesPrekernelAxioms.subset (hσ : SatisfiesPrekernelAxioms σ)
    (hτ : SatisfiesPrekernelAxioms τ) (N : Finset U) (G : CoalitionalGame N ℝ) :
    σ N G ⊆ τ N G := by
  refine fun x hx => hτ.converse_consistent N G x (hσ.sum_eq N G x hx) fun S hS hcard => ?_
  have hy := hσ.consistent N G x hx S hS hcard
  obtain ⟨z, hz⟩ := hτ.nonempty S (G.reducedAlong (inclusion hS) x)
  -- For two players, both solutions have only one element, and it is the same.
  convert hz using 1
  funext i
  have h₁ := (hσ.sum_eq _ _ _ hy).trans (hτ.sum_eq _ _ _ hz).symm
  have h₂ (j : S) : (x ∘ inclusion hS) j - z j = (x ∘ inclusion hS) i - z i := by
    linarith [hσ.pair hcard hy i j, hτ.pair hcard hz i j]
  have h₃ : ∑ j, ((x ∘ inclusion hS) j - z j) = 0 := by rw [sum_sub_distrib, h₁, sub_self]
  rw [sum_congr rfl fun j _ => h₂ j, sum_const, card_univ, Fintype.card_coe, hcard] at h₃
  simpa [sub_eq_zero] using h₃

/-- **Peleg's theorem for the prekernel.** The prekernel is the only solution that is nonempty,
efficient, symmetric, covariant and consistent, and for which it is enough to check the reduced
games of two players.

Reference: Maschler, *The Bargaining Set, Kernel, and Nucleolus*, in: *Handbook of Game Theory* 1
(1992), ch. 18, Theorem 6.5. -/
theorem satisfiesPrekernelAxioms_iff :
    SatisfiesPrekernelAxioms σ ↔
      ∀ (N : Finset U) (G : CoalitionalGame N ℝ), σ N G = G.prekernel ⊤ := by
  refine ⟨fun h N G => (h.subset satisfiesPrekernelAxioms_prekernel N G).antisymm
    (satisfiesPrekernelAxioms_prekernel.subset h N G), fun h => ?_⟩
  have : σ = fun (N : Finset U) (G : CoalitionalGame N ℝ) => G.prekernel ⊤ :=
    funext fun N => funext (h N)
  exact this ▸ satisfiesPrekernelAxioms_prekernel

end CoalitionalSolution

end

end GameTheoryLib
