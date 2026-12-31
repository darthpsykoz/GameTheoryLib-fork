module

public import GameTheoryLib.Coalitional.ReducedGame

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The properties that single out the core

A solution assigns a set of payoff vectors to each game whose players are a finite set of people
from `U`. The core has these properties:

* it is not empty (for games with a nonempty core);
* nobody gets less than what they are worth alone;
* payoffs for two games can be added, and they are then payoffs for the sum of the games;
* what one or two players get is also a solution of their reduced game.

Peleg's theorem says that no other solution has all of them, if there are at least three people.

The reduced game here gives all players of `S` together what the others leave over. For a payoff
vector that shares the worth of all players, this is the reduced game in
`GameTheoryLib.Coalitional.ReducedGame`.
-/

namespace GameTheoryLib

namespace CoalitionalGame

public section

section Reduced

variable {M N : Type*} [Fintype M] [DecidableEq M] [Fintype N] [DecidableEq N]

/-- The **reduced game** for the players in `M`, who are some of the players in `N`, at a payoff
vector `x`. The payoffs in `x` do not have to share the worth of all players. A coalition of `M`,
except for `M` itself, can hire other players for the payoffs in `x`. All of `M` get what the
others leave over.

Reference: Peleg, *Axiomatizations of the Core*, Definition 2.1.6. -/
@[expose]
def reducedAlong (G : CoalitionalGame N ℝ) (ι : M ↪ N) (x : N → ℝ) : CoalitionalGame M ℝ where
  worth R := if R = ∅ then 0 else if R = Finset.univ then
      G.worth Finset.univ - ∑ i ∈ (Finset.univ.map ι)ᶜ, x i else
    (Finset.univ.map ι)ᶜ.powerset.sup' ⟨∅, Finset.empty_mem_powerset _⟩
      fun Q => G.worth (R.map ι ∪ Q) - ∑ i ∈ Q, x i
  worth_empty := ite_eq_left rfl

variable {G : CoalitionalGame N ℝ} {ι : M ↪ N} {x : N → ℝ} {y : M → ℝ} {R : Finset M}

/-- If `x` shares the worth of all players, then this is the reduced game of Davis and Maschler. -/
theorem reducedAlong_subtype (hx : ∑ i, x i = G.worth Finset.univ) (S : Finset N) :
    G.reducedAlong (Function.Embedding.subtype (· ∈ S)) x = G.reducedGame S x := by
  have hS : Finset.univ.map (Function.Embedding.subtype (· ∈ S)) = S := by
    ext i
    simp
  ext R
  have := Finset.sum_add_sum_compl S x
  simp only [reducedAlong, reducedGame, hS, liftCoalition,
    show G.worth Finset.univ - ∑ i ∈ Sᶜ, x i = ∑ i ∈ S, x i by linarith]

theorem worth_reducedAlong_univ [Nonempty M] :
    (G.reducedAlong ι x).worth Finset.univ =
      G.worth Finset.univ - ∑ i ∈ (Finset.univ.map ι)ᶜ, x i := by
  simp [reducedAlong, Finset.univ_nonempty.ne_empty]

/-- A coalition of the reduced game can work with any other players. -/
theorem le_worth_reducedAlong (h : R.Nonempty) (h' : R ≠ Finset.univ) {Q : Finset N}
    (hQ : Q ⊆ (Finset.univ.map ι)ᶜ) :
    G.worth (R.map ι ∪ Q) - ∑ i ∈ Q, x i ≤ (G.reducedAlong ι x).worth R := by
  simp only [reducedAlong, h.ne_empty, h', ↓reduceIte]
  exact Finset.le_sup' (fun Q => G.worth (R.map ι ∪ Q) - ∑ i ∈ Q, x i) (Finset.mem_powerset.2 hQ)

theorem worth_reducedAlong_le (h : R.Nonempty) (h' : R ≠ Finset.univ) {a : ℝ}
    (ha : ∀ Q ⊆ (Finset.univ.map ι)ᶜ, G.worth (R.map ι ∪ Q) - ∑ i ∈ Q, x i ≤ a) :
    (G.reducedAlong ι x).worth R ≤ a := by
  simp only [reducedAlong, h.ne_empty, h', ↓reduceIte]
  exact Finset.sup'_le _ _ fun Q hQ => ha Q (Finset.mem_powerset.1 hQ)

omit [DecidableEq M] in
private theorem sum_comp_add_sum_compl (ι : M ↪ N) (x : N → ℝ) :
    ∑ m, x (ι m) + ∑ i ∈ (Finset.univ.map ι)ᶜ, x i = ∑ i, x i := by
  rw [← Finset.sum_map Finset.univ ι x, Finset.sum_add_sum_compl]

omit [DecidableEq M] in
private theorem disjoint_map {Q : Finset N} (hQ : Q ⊆ (Finset.univ.map ι)ᶜ) :
    Disjoint (R.map ι) Q :=
  Finset.disjoint_left.2 fun _ hi hi' => Finset.mem_compl.1 (hQ hi')
    (Finset.map_subset_map.2 (Finset.subset_univ R) hi)

/-- **The core is consistent**, for these reduced games.

Reference: Peleg, *Axiomatizations of the Core*, Remark 2.1.11. -/
theorem comp_mem_core_reducedAlong (hx : x ∈ G.core) (ι : M ↪ N) :
    x ∘ ι ∈ (G.reducedAlong ι x).core := by
  have huniv : ∑ m, x (ι m) = (G.reducedAlong ι x).worth Finset.univ := by
    rcases isEmpty_or_nonempty M with h | h
    · simp [Finset.univ_eq_empty]
    · rw [worth_reducedAlong_univ, ← hx.1, ← sum_comp_add_sum_compl ι x, add_sub_cancel_right]
  refine ⟨huniv, fun R => ?_⟩
  rcases R.eq_empty_or_nonempty with rfl | h
  · simp
  by_cases h' : R = Finset.univ
  · rw [h', ← huniv]
    rfl
  · refine worth_reducedAlong_le h h' fun Q hQ => ?_
    have := hx.2 (R.map ι ∪ Q)
    rw [Finset.sum_union (disjoint_map hQ), Finset.sum_map] at this
    simp only [Function.comp_apply]
    linarith

omit [DecidableEq M] [Fintype N] in
private theorem sum_extend (T : Finset N) : ∑ i ∈ T, Function.extend ι y x i =
    ∑ m with ι m ∈ T, y m + ∑ i ∈ T \ Finset.univ.map ι, x i := by
  rw [← Finset.sum_inter_add_sum_sdiff T (Finset.univ.map ι)]
  congr 1
  · have : T ∩ Finset.univ.map ι = (Finset.univ.filter fun m => ι m ∈ T).map ι := by
      ext i
      simp only [Finset.mem_inter, Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_filter]
      constructor
      · rintro ⟨h, m, rfl⟩
        exact ⟨m, h, rfl⟩
      · rintro ⟨m, h, rfl⟩
        exact ⟨h, m, rfl⟩
    rw [this, Finset.sum_map]
    exact Finset.sum_congr rfl fun m _ => ι.injective.extend_apply _ _ _
  · refine Finset.sum_congr rfl fun i hi => Function.extend_apply' _ _ _ ?_
    rintro ⟨m, rfl⟩
    exact (Finset.mem_sdiff.1 hi).2 (Finset.mem_map_of_mem _ (Finset.mem_univ m))

omit [DecidableEq M] [Fintype N] in
private theorem map_filter_union (T : Finset N) :
    (Finset.univ.filter fun m => ι m ∈ T).map ι ∪ T \ Finset.univ.map ι = T := by
  ext i
  simp only [Finset.mem_union, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_sdiff]
  constructor
  · rintro (⟨m, h, rfl⟩ | h)
    exacts [h, h.1]
  · intro h
    by_cases h' : ∃ m, ι m = i
    · obtain ⟨m, rfl⟩ := h'
      exact .inl ⟨m, h, rfl⟩
    · exact .inr ⟨h, h'⟩

/-- Some players can share their part of a core payoff in another way, if the new shares are in the
core of their reduced game. The result is again in the core. -/
theorem extend_mem_core (hx : x ∈ G.core) (hy : y ∈ (G.reducedAlong ι x).core) :
    Function.extend ι y x ∈ G.core := by
  have hsum : ∑ m, y m = ∑ m, x (ι m) := hy.1.trans (comp_mem_core_reducedAlong hx ι).1.symm
  refine ⟨?_, fun T => ?_⟩
  · rw [sum_extend, ← hx.1, ← sum_comp_add_sum_compl ι x, Finset.compl_eq_univ_sdiff]
    simp [hsum]
  · have hT := hx.2 T
    have hQ : T \ Finset.univ.map ι ⊆ (Finset.univ.map ι)ᶜ := fun i hi =>
      Finset.mem_compl.2 (Finset.mem_sdiff.1 hi).2
    rw [sum_extend]
    rw [← map_filter_union (ι := ι) T, Finset.sum_union (disjoint_map hQ), Finset.sum_map,
      map_filter_union] at hT
    set R := Finset.univ.filter fun m => ι m ∈ T with hR
    rcases R.eq_empty_or_nonempty with h | h
    · rw [h] at hT ⊢
      simpa using hT
    by_cases h' : R = Finset.univ
    · rw [h'] at hT ⊢
      linarith
    · have h₁ := le_worth_reducedAlong (G := G) (x := x) h h' hQ
      rw [hR, map_filter_union, ← hR] at h₁
      linarith [hy.2 R]

omit [DecidableEq N] in
/-- The sum of two core payoffs is in the core of the sum of the games. -/
theorem add_mem_core {H : CoalitionalGame N ℝ} {z : N → ℝ} (hx : x ∈ G.core) (hz : z ∈ H.core) :
    x + z ∈ (G + H).core := by
  refine ⟨?_, fun S => ?_⟩ <;> simp only [Pi.add_apply, Finset.sum_add_distrib, worth_add]
  · rw [hx.1, hz.1]
  · exact add_le_add (hx.2 S) (hz.2 S)

omit [DecidableEq N] in
/-- For at least three players, a game with a core payoff `x` is the sum of a game whose core is
only `x` and a game whose core is only `0`.

Reference: Peleg, *Axiomatizations of the Core*, Lemma 2.2.4. -/
theorem exists_add_eq_core_singleton (h : 3 ≤ Fintype.card N) (hx : x ∈ G.core) :
    ∃ H K : CoalitionalGame N ℝ, H + K = G ∧ H.core = {x} ∧ K.core = {0} := by
  classical
  -- Coalitions of at least two players get in `H` what `x` gives them.
  let H : CoalitionalGame N ℝ :=
    ⟨fun S => if S.card ≤ 1 then G.worth S else ∑ i ∈ S, x i, by simp⟩
  have huniv : H.worth Finset.univ = G.worth Finset.univ := by
    simp only [H, Finset.card_univ, show ¬ Fintype.card N ≤ 1 by omega, ↓reduceIte, hx.1]
  have hle (S : Finset N) : G.worth S ≤ H.worth S ∧ H.worth S ≤ ∑ i ∈ S, x i := by
    by_cases hS : S.card ≤ 1
    · simp only [H, hS, ↓reduceIte, le_refl, true_and]
      exact hx.2 S
    · simp only [H, hS, ↓reduceIte, le_refl, and_true]
      exact hx.2 S
  refine ⟨H, G - H, add_sub_cancel _ _, ?_, ?_⟩
  · refine Set.eq_singleton_iff_unique_mem.2 ⟨⟨by rw [huniv, hx.1], fun S => (hle S).2⟩,
      fun y hy => ?_⟩
    have hyx (i : N) : y i ≤ x i := by
      have h₁ := hy.2 (Finset.univ.erase i)
      have hc : ¬ (Finset.univ.erase i).card ≤ 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]
        omega
      simp only [H, hc, ↓reduceIte] at h₁
      have h₂ := Finset.add_sum_erase _ y (Finset.mem_univ i)
      have h₃ := Finset.add_sum_erase _ x (Finset.mem_univ i)
      have h₄ := hy.1
      rw [huniv, ← hx.1] at h₄
      linarith
    exact funext fun i => (Finset.sum_eq_sum_iff_of_le fun i _ => hyx i).1
      (by rw [hy.1, huniv, hx.1]) i (Finset.mem_univ i)
  · refine Set.eq_singleton_iff_unique_mem.2 ⟨⟨by simp [huniv], fun S => ?_⟩, fun y hy => ?_⟩
    · simpa using (hle S).1
    · have hpos (i : N) : 0 ≤ y i := by
        have := hy.2 {i}
        simpa [H] using this
      have hsum : ∑ i, y i = 0 := by simpa [huniv] using hy.1
      exact funext fun i => (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hpos i).1 hsum i
        (Finset.mem_univ i)

/-- The game in which players outside `M` do not matter. -/
private def extendAlong (G : CoalitionalGame M ℝ) (ι : M ↪ N) : CoalitionalGame N ℝ where
  worth T := G.worth (Finset.univ.filter fun m => ι m ∈ T)
  worth_empty := by simp

omit [DecidableEq M] [Fintype N] in
private theorem filter_map_union {Q : Finset N} (hQ : ∀ m, ι m ∉ Q) :
    (Finset.univ.filter fun m => ι m ∈ R.map ι ∪ Q) = R := by
  ext m
  simp [hQ m]

omit [DecidableEq M] in
private theorem extend_mem_core_extendAlong {G : CoalitionalGame M ℝ} (hy : y ∈ G.core) :
    Function.extend ι y 0 ∈ (G.extendAlong ι).core := by
  refine ⟨?_, fun T => ?_⟩ <;> rw [sum_extend] <;> simp only [Pi.zero_apply,
    Finset.sum_const_zero, add_zero, extendAlong]
  · simpa using hy.1
  · exact hy.2 _

private theorem reducedAlong_extendAlong (G : CoalitionalGame M ℝ) :
    (G.extendAlong ι).reducedAlong ι (Function.extend ι y 0) = G := by
  have hout {i : N} (hi : i ∈ (Finset.univ.map ι)ᶜ) : (∀ m, ι m ≠ i) := fun m hm =>
    Finset.mem_compl.1 hi (hm ▸ Finset.mem_map_of_mem _ (Finset.mem_univ m))
  have hzero {Q : Finset N} (hQ : Q ⊆ (Finset.univ.map ι)ᶜ) :
      ∑ i ∈ Q, Function.extend ι y 0 i = 0 := Finset.sum_eq_zero fun i hi =>
    Function.extend_apply' _ _ _ fun ⟨m, hm⟩ => hout (hQ hi) m hm
  ext R
  rcases R.eq_empty_or_nonempty with rfl | h
  · simp
  by_cases h' : R = Finset.univ
  · have : Nonempty M := ⟨h.choose⟩
    rw [h', worth_reducedAlong_univ, hzero subset_rfl]
    simp [extendAlong]
  have hval {Q : Finset N} (hQ : Q ⊆ (Finset.univ.map ι)ᶜ) :
      (G.extendAlong ι).worth (R.map ι ∪ Q) - ∑ i ∈ Q, Function.extend ι y 0 i = G.worth R := by
    rw [hzero hQ, sub_zero]
    exact congrArg G.worth (filter_map_union fun m hm => hout (hQ hm) m rfl)
  exact le_antisymm (worth_reducedAlong_le h h' fun Q hQ => (hval hQ).le)
    ((hval (Finset.empty_subset _)).ge.trans (le_worth_reducedAlong h h' (Finset.empty_subset _)))

end Reduced

end

end CoalitionalGame

public section

open CoalitionalGame

variable {U : Type*} [DecidableEq U]

/-- A **solution** assigns a set of payoff vectors to each game whose players are a finite set of
people from `U`.

Reference: Peleg, *Axiomatizations of the Core*, Definition 2.1.1. There, the payoff vectors have
to be feasible. Here this is the property `CoalitionalSolution.IsFeasible`. -/
abbrev CoalitionalSolution (U : Type*) : Type _ :=
  ∀ N : Finset U, CoalitionalGame N ℝ → Set (N → ℝ)

namespace CoalitionalSolution

/-- The players in `S` as some of the players in `N`. -/
@[expose]
def inclusion {S N : Finset U} (h : S ⊆ N) : S ↪ N := Subtype.impEmbedding _ _ h

/-! The properties below are about the games whose core is not empty. -/

section Properties

variable (σ : CoalitionalSolution U)

omit [DecidableEq U] in
/-- The players do not share more than what all of them are worth. -/
@[expose]
def IsFeasible : Prop := ∀ (N : Finset U) (G : CoalitionalGame N ℝ), G.core.Nonempty →
  ∀ x ∈ σ N G, ∑ i, x i ≤ G.worth Finset.univ

omit [DecidableEq U] in
/-- There is a solution for each game.

Reference: Peleg, *Axiomatizations of the Core*, Definition 2.1.16. -/
@[expose]
def IsNonempty : Prop := ∀ (N : Finset U) (G : CoalitionalGame N ℝ), G.core.Nonempty →
  (σ N G).Nonempty

omit [DecidableEq U] in
/-- Nobody gets less than what they are worth alone.

Reference: Peleg, *Axiomatizations of the Core*, Definition 2.1.3. -/
@[expose]
def IsIndividuallyRational : Prop := ∀ (N : Finset U) (G : CoalitionalGame N ℝ),
  G.core.Nonempty → ∀ x ∈ σ N G, ∀ i, G.worth {i} ≤ x i

omit [DecidableEq U] in
/-- Solutions of two games add up to a solution of the sum of the games.

Reference: Peleg, *Axiomatizations of the Core*, Definition 2.1.5. -/
@[expose]
def IsSuperadditive : Prop := ∀ (N : Finset U) (G H : CoalitionalGame N ℝ), G.core.Nonempty →
  H.core.Nonempty → ∀ x ∈ σ N G, ∀ y ∈ σ N H, x + y ∈ σ N (G + H)

/-- What one or two players get is also a solution of their reduced game. The core of the reduced
game must not be empty.

Reference: Peleg, *Axiomatizations of the Core*, Definition 2.1.13, the weak reduced game
property. -/
@[expose]
def IsWeaklyConsistent : Prop := ∀ (N : Finset U) (G : CoalitionalGame N ℝ), G.core.Nonempty →
  ∀ x ∈ σ N G, ∀ (S : Finset U) (h : S ⊆ N), S.Nonempty → S.card ≤ 2 →
    (G.reducedAlong (inclusion h) x).core.Nonempty ∧
      x ∘ inclusion h ∈ σ S (G.reducedAlong (inclusion h) x)

end Properties

variable {σ : CoalitionalSolution U}

/-- A feasible, individually rational and weakly consistent solution only has core payoffs.

Reference: Peleg, *Axiomatizations of the Core*, Lemma 2.2.2. -/
theorem subset_core (hf : IsFeasible σ) (hr : IsIndividuallyRational σ) (hc : IsWeaklyConsistent σ)
    {N : Finset U} {G : CoalitionalGame N ℝ} (hG : G.core.Nonempty) : σ N G ⊆ G.core := by
  intro x hx
  -- One player gets what the others leave over, so nothing is lost.
  have hle : G.worth Finset.univ ≤ ∑ i, x i := by
    rcases isEmpty_or_nonempty N with h | ⟨⟨i⟩⟩
    · simp [Finset.univ_eq_empty]
    have hS : ({i.1} : Finset U) ⊆ N := Finset.singleton_subset_iff.2 i.2
    obtain ⟨h₁, h₂⟩ := hc N G hG x hx {i.1} hS (Finset.singleton_nonempty _) (by simp)
    let i' : ({i.1} : Finset U) := ⟨i.1, Finset.mem_singleton_self _⟩
    have : Nonempty ({i.1} : Finset U) := ⟨i'⟩
    have hu : ({i'} : Finset ({i.1} : Finset U)) = Finset.univ :=
      (Finset.eq_univ_iff_forall.2 fun j => Finset.mem_singleton.2 (Subtype.ext
        (Finset.mem_singleton.1 j.2)))
    have h₃ := hr _ _ h₁ _ h₂ i'
    rw [hu, worth_reducedAlong_univ, ← hu] at h₃
    have h₄ := sum_comp_add_sum_compl (inclusion hS) x
    rw [← hu, Finset.sum_singleton] at h₄
    simp only [Function.comp_apply] at h₃
    linarith
  have heff := le_antisymm (hf N G hG x hx) hle
  refine ⟨heff, fun T => ?_⟩
  rcases T.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
  · simp
  by_cases hT : ∀ j, j ∈ T
  · rw [Finset.eq_univ_iff_forall.2 hT, heff]
  push Not at hT
  obtain ⟨j, hj⟩ := hT
  -- Player `i` can hire the other players in `T`, in the reduced game with player `j`.
  have hij : i ≠ j := fun h => hj (h ▸ hi)
  have hS : ({i.1, j.1} : Finset U) ⊆ N := by
    simp [Finset.insert_subset_iff]
  obtain ⟨h₁, h₂⟩ := hc N G hG x hx {i.1, j.1} hS (Finset.insert_nonempty _ _) Finset.card_le_two
  let i' : ({i.1, j.1} : Finset U) := ⟨i.1, by simp⟩
  let j' : ({i.1, j.1} : Finset U) := ⟨j.1, by simp⟩
  have hne : ({i'} : Finset ({i.1, j.1} : Finset U)) ≠ Finset.univ := fun h => by
    have : j' ∈ ({i'} : Finset ({i.1, j.1} : Finset U)) := h ▸ Finset.mem_univ _
    exact hij (Subtype.ext (congrArg Subtype.val (Finset.mem_singleton.1 this)).symm)
  have hQ : T.erase i ⊆ (Finset.univ.map (inclusion hS))ᶜ := by
    intro k hk
    obtain ⟨hki, hkT⟩ := Finset.mem_erase.1 hk
    refine Finset.mem_compl.2 fun h => ?_
    obtain ⟨m, -, rfl⟩ := Finset.mem_map.1 h
    rcases Finset.mem_insert.1 m.2 with h | h
    · exact hki (Subtype.ext h)
    · exact hj ((Subtype.ext (Finset.mem_singleton.1 h) : inclusion hS m = j) ▸ hkT)
  have h₃ := le_worth_reducedAlong (G := G) (x := x) (Finset.singleton_nonempty i') hne hQ
  have hT' : ({i'} : Finset ({i.1, j.1} : Finset U)).map (inclusion hS) ∪ T.erase i = T := by
    rw [Finset.map_singleton]
    exact Finset.insert_erase hi
  rw [hT'] at h₃
  have h₄ : _ ≤ x i := hr _ _ h₁ _ h₂ i'
  linarith [Finset.add_sum_erase _ x hi]

/-- The properties of the core in Peleg's theorem. -/
structure SatisfiesCoreAxioms (σ : CoalitionalSolution U) : Prop where
  feasible : IsFeasible σ
  nonempty : IsNonempty σ
  individuallyRational : IsIndividuallyRational σ
  superadditive : IsSuperadditive σ
  weaklyConsistent : IsWeaklyConsistent σ

/-- The core has all the properties. -/
theorem satisfiesCoreAxioms_core :
    SatisfiesCoreAxioms fun (N : Finset U) (G : CoalitionalGame N ℝ) => G.core where
  feasible _ _ _ _ hx := hx.1.le
  nonempty _ _ h := h
  individuallyRational _ _ _ _ hx := (core_subset_imputations hx).2
  superadditive _ _ _ _ _ _ hx _ hy := add_mem_core hx hy
  weaklyConsistent _ _ _ _ hx _ _ _ _ :=
    ⟨⟨_, comp_mem_core_reducedAlong hx _⟩, comp_mem_core_reducedAlong hx _⟩

private theorem SatisfiesCoreAxioms.eq_core_of_three_le (h : SatisfiesCoreAxioms σ) {N : Finset U}
    (hN : 3 ≤ N.card) {G : CoalitionalGame N ℝ} (hG : G.core.Nonempty) : σ N G = G.core := by
  refine (subset_core h.feasible h.individuallyRational h.weaklyConsistent hG).antisymm
    fun x hx => ?_
  have hsingle {H : CoalitionalGame N ℝ} {y : N → ℝ} (hH : H.core = {y}) :
      H.core.Nonempty ∧ y ∈ σ N H := by
    have hne : H.core.Nonempty := hH ▸ Set.singleton_nonempty y
    obtain ⟨z, hz⟩ := h.nonempty N H hne
    have := subset_core h.feasible h.individuallyRational h.weaklyConsistent hne hz
    rw [hH, Set.mem_singleton_iff] at this
    exact ⟨hne, this ▸ hz⟩
  obtain ⟨H, K, rfl, hH, hK⟩ := exists_add_eq_core_singleton (by simpa using hN) hx
  have := h.superadditive N H K (hsingle hH).1 (hsingle hK).1 _ (hsingle hH).2 _ (hsingle hK).2
  rwa [add_zero] at this

/-- **Peleg's theorem.** Let there be at least three people. The core is the only solution on the
games with a nonempty core that is feasible, nonempty, individually rational, superadditive and
weakly consistent.

Reference: Peleg, *Axiomatizations of the Core*, Theorem 2.2.1. -/
theorem satisfiesCoreAxioms_iff (hU : ∃ T : Finset U, T.card = 3) : SatisfiesCoreAxioms σ ↔
    ∀ (N : Finset U) (G : CoalitionalGame N ℝ), G.core.Nonempty → σ N G = G.core := by
  constructor
  · intro h N G hG
    rcases le_or_gt 3 N.card with hN | hN
    · exact h.eq_core_of_three_le hN hG
    refine (subset_core h.feasible h.individuallyRational h.weaklyConsistent hG).antisymm
      fun x hx => ?_
    rcases N.eq_empty_or_nonempty with rfl | hne
    · obtain ⟨y, hy⟩ := h.nonempty ∅ G hG
      exact Subsingleton.elim y x ▸ hy
    -- Add players who do not matter, and go back to the reduced game.
    obtain ⟨T, hT⟩ := hU
    obtain ⟨M, hNM, -, hM⟩ := Finset.exists_subsuperset_card_eq
      (Finset.subset_union_left (s₁ := N) (s₂ := T)) hN.le
      (hT.symm.le.trans (Finset.card_le_card Finset.subset_union_right))
    have hx' := extend_mem_core_extendAlong (ι := inclusion hNM) hx
    have := (h.weaklyConsistent M _ ⟨_, hx'⟩ _
      ((h.eq_core_of_three_le hM.ge ⟨_, hx'⟩).symm ▸ hx') N hNM hne (by omega)).2
    rwa [reducedAlong_extendAlong, Function.extend_comp (inclusion hNM).injective] at this
  · intro h
    have hcore := satisfiesCoreAxioms_core (U := U)
    exact
      { feasible := fun N G hG x hx => hcore.feasible N G hG x (h N G hG ▸ hx)
        nonempty := fun N G hG => (h N G hG).symm ▸ hG
        individuallyRational := fun N G hG x hx =>
          hcore.individuallyRational N G hG x (h N G hG ▸ hx)
        superadditive := fun N G H hG hH x hx y hy => by
          rw [h N G hG] at hx
          rw [h N H hH] at hy
          have := add_mem_core hx hy
          rwa [h N _ ⟨_, this⟩]
        weaklyConsistent := fun N G hG x hx S hS _ _ => by
          rw [h N G hG] at hx
          have := comp_mem_core_reducedAlong hx (inclusion hS)
          exact ⟨⟨_, this⟩, (h S _ ⟨_, this⟩).symm ▸ this⟩ }

end CoalitionalSolution

end

end GameTheoryLib
