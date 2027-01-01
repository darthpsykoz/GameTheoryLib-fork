module

public import GameTheoryLib.Information.Knowledge.Consistency
public import GameTheoryLib.NormalForm.MixedStrategy

/-!
# What players must know to reach an equilibrium

In each state of the world, every player has a belief about the state, an action, and a payoff
function. The players know their own action and their own payoff function. The conjecture of a
player is their belief about the actions of the others.

Rational players who know the actions of the others play a Nash equilibrium. If the players do not
know the actions, then the conjectures can be an equilibrium in mixed strategies. This is true if
all players know the game, the conjectures, and that all are rational, and if the conjectures fit
together. Two conditions make them fit: any two players have the same conjecture about a third one,
and the actions of the others are independent in every conjecture.

With two players, the conjectures always fit. With a common prior, they fit if the conjectures are
common belief.
-/

namespace GameTheoryLib

public section

open Convexity MathlibExtras

/-- A belief space in which every state also describes the action and the payoff function of every
player. The players know their own action and their own payoff function.

Reference: Hillas & Kohlberg, *Foundations of strategic equilibrium*, in: Handbook of Game Theory 3
(2002), Section 15, after Aumann and Brandenburger (1995). -/
structure ActionBeliefs (N : Type*) (S : N → Type*) (Y : Type*) extends BeliefSpace N Y where
  /-- The actions that the players choose in a state. -/
  act : Y → ∀ i, S i
  /-- The payoffs in a state, for all action profiles. -/
  payoff : Y → (∀ i, S i) → N → ℝ
  /-- The players know their own action. -/
  act_eq : ∀ i ω ω', (belief i ω).weights ω' ≠ 0 → act ω' i = act ω i
  /-- The players know their own payoff function. -/
  payoff_eq : ∀ i ω ω', (belief i ω).weights ω' ≠ 0 → ∀ a, payoff ω' a i = payoff ω a i

namespace ActionBeliefs

variable {N Y : Type*} {S : N → Type*} (M : ActionBeliefs N S Y) {i j : N} {ω ω' : Y}

/-- The game that is played in a state. -/
abbrev game (ω : Y) : StrategicGame N ℝ where
  strategy := S
  payoff := M.payoff ω

/-- The conjecture of player `i`: the probability that the others play as in `a`. -/
@[expose]
noncomputable def conjecture (i : N) (ω : Y) (a : ∀ i, S i) : ℝ :=
  eventWeight (M.belief i ω) {ω' | ∀ k ≠ i, M.act ω' k = a k}

/-- The conjecture of player `i` about the action of player `j` alone. -/
@[expose]
noncomputable def conjectureAbout (i : N) (ω : Y) (j : N) : StdSimplex ℝ (S j) :=
  (M.belief i ω).map fun ω' => M.act ω' j

/-- The actions of the others are independent in the conjecture of player `i`. -/
@[expose]
def HasIndependentConjecture [Fintype N] [DecidableEq N] (i : N) (ω : Y) : Prop :=
  ∀ a, M.conjecture i ω a = ∏ k ∈ Finset.univ.erase i, (M.conjectureAbout i ω k).weights (a k)

/-- Player `i` is rational in a state: given their belief, no other action has a larger expected
payoff than the one that they choose. -/
@[expose]
def IsRational [DecidableEq N] (i : N) (ω : Y) : Prop :=
  ∀ b : S i, ((M.belief i ω).iConvexComb fun ω' =>
    M.payoff ω (Function.update (M.act ω') i b) i) ≤
      (M.belief i ω).iConvexComb fun ω' => M.payoff ω (M.act ω') i

section Nash

variable [DecidableEq N]

variable {M} in
/-- **Rational players who know the actions of the others play a Nash equilibrium.**

Reference: Hillas & Kohlberg, *Foundations of strategic equilibrium*, in: Handbook of Game Theory 3
(2002), Theorem 10, after Aumann and Brandenburger (1995). -/
theorem isNashEquilibrium_act (hr : ∀ i, M.IsRational i ω)
    (ha : ∀ i, ω ∈ M.believes i {ω' | M.act ω' = M.act ω}) :
    (M.game ω).IsNashEquilibrium (M.act ω) := by
  intro i b
  have h := hr i b
  have hconst (f : (∀ i, S i) → ℝ) :
      ((M.belief i ω).iConvexComb fun ω' => f (M.act ω')) = f (M.act ω) :=
    (iConvexComb_congr fun ω' hω' => congrArg f (ha i hω')).trans (iConvexComb_const _ _)
  rw [hconst fun a => M.payoff ω (Function.update a i b) i, hconst fun a => M.payoff ω a i] at h
  exact h

private theorem weights_map {X : Type*} (p : StdSimplex ℝ Y) (f : Y → X) (x : X) :
    (p.map f).weights x = eventWeight p {ω | f ω = x} := by
  classical
  rw [← iConvexComb_weights_single, iConvexComb_map, eventWeight]
  refine iConvexComb_congr fun ω _ => ?_
  by_cases h : f ω = x <;> simp [h]

/-- The law of the actions if player `i` plays `b`. -/
private theorem weights_map_update (i : N) (ω : Y) (b : S i) (s : ∀ i, S i) [Decidable (s i = b)] :
    ((M.belief i ω).map fun ω' => Function.update (M.act ω') i b).weights s =
      if s i = b then M.conjecture i ω s else 0 := by
  rw [weights_map]
  split_ifs with h
  · rw [conjecture]
    congr 1
    ext ω'
    simp only [Set.mem_ofPred_eq, Function.update_eq_iff]
    exact ⟨fun h' => h'.2, fun h' => ⟨h.symm, h'⟩⟩
  · rw [show {ω' | Function.update (M.act ω') i b = s} = ∅ from
      Set.eq_empty_of_forall_notMem fun ω' h' => h (by rw [← h']; simp)]
    simp [eventWeight]

variable [Fintype N]

private theorem iConvexComb_update (σ : ∀ i, StdSimplex ℝ (S i))
    (hσ : ∀ a, M.conjecture i ω a = ∏ k ∈ Finset.univ.erase i, (σ k).weights (a k)) (b : S i)
    (g : (∀ i, S i) → ℝ) :
    ((M.belief i ω).iConvexComb fun ω' => g (Function.update (M.act ω') i b)) =
      (independentProduct (Function.update σ i (.single b))).iConvexComb g := by
  classical
  have h : (M.belief i ω).map (fun ω' => Function.update (M.act ω') i b) =
      independentProduct (Function.update σ i (.single b)) := by
    refine StdSimplex.weights_inj.mp (Finsupp.ext fun s => ?_)
    rw [weights_map_update, independentProduct_weights, ← Finset.mul_prod_erase _ _
      (Finset.mem_univ i), Function.update_self, hσ]
    have h₁ : ∏ k ∈ Finset.univ.erase i, (σ k).weights (s k) =
        ∏ k ∈ Finset.univ.erase i, (Function.update σ i (.single b) k).weights (s k) :=
      Finset.prod_congr rfl fun k hk => by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
    rw [← h₁]
    by_cases hb : s i = b
    · simp [hb]
    · simp [hb]
  rw [← h, iConvexComb_map]

variable {M} in
/-- **Conjectures that fit together are an equilibrium.** All players know the game, the conjectures
of the others, and that all are rational. All conjectures about the action of player `j` are equal
to `σ j`, and the actions of the others are independent in every conjecture. Then `σ` is a Nash
equilibrium in mixed strategies.

Reference: Hillas & Kohlberg, *Foundations of strategic equilibrium*, in: Handbook of Game Theory 3
(2002), Theorem 11, after Aumann and Brandenburger (1995). -/
theorem isNashEquilibrium_conjectureAbout [Nontrivial N] {σ : ∀ i, StdSimplex ℝ (S i)}
    (hg : ∀ i, ω ∈ M.believes i {ω' | M.payoff ω' = M.payoff ω})
    (hr : ∀ i j, ω ∈ M.believes i {ω' | M.IsRational j ω'})
    (hc : ∀ i j, ω ∈ M.believes i {ω' | M.conjecture j ω' = M.conjecture j ω})
    (hσ : ∀ i j, i ≠ j → M.conjectureAbout i ω j = σ j)
    (hind : ∀ i, M.HasIndependentConjecture i ω) :
    (M.game ω).mixedExtension.IsNashEquilibrium σ := by
  classical
  refine ((M.game ω).isNashEquilibrium_mixedExtension_iff σ).mpr fun j a ha b => ?_
  obtain ⟨i, hij⟩ := exists_ne j
  -- Player `i` considers a state possible in which player `j` plays `a`.
  obtain ⟨ω', hω', haω⟩ : ∃ ω' ∈ M.possible i ω, M.act ω' j = a := by
    by_contra! h
    rw [Finsupp.mem_support_iff, ← hσ i j hij, conjectureAbout, weights_map, eventWeight] at ha
    refine ha ((iConvexComb_congr fun ω' hω' => ?_).trans (iConvexComb_const _ (0 : ℝ)))
    exact Set.indicator_of_notMem (h ω' hω') _
  have hconj (s : ∀ i, S i) :
      M.conjecture j ω' s = ∏ k ∈ Finset.univ.erase j, (σ k).weights (s k) := by
    rw [show M.conjecture j ω' = M.conjecture j ω from hc i j hω', hind j s]
    exact Finset.prod_congr rfl fun k hk => by rw [hσ j k (Finset.ne_of_mem_erase hk).symm]
  have hpay (c : S j) : ((M.belief j ω').iConvexComb fun x =>
      M.payoff ω' (Function.update (M.act x) j c) j) =
        (M.game ω).expectedPayoff (StrategicGame.deviate (G := (M.game ω).mixedExtension) σ j
          (StdSimplex.single c)) j := by
    rw [M.iConvexComb_update σ hconj c fun s => M.payoff ω' s j, iConvexComb_independentProduct,
      show M.payoff ω' = M.payoff ω from hg i hω']
    rfl
  rw [← hpay, ← hpay]
  refine (hr i j hω' b).trans_eq (iConvexComb_congr fun x hx => ?_)
  rw [← haω, ← M.act_eq j ω' x hx, Function.update_eq_self]

/-- With two players, there is only one other player, and so a conjecture is independent. -/
theorem hasIndependentConjecture_of_card_eq_two (hN : Fintype.card N = 2) (i : N) (ω : Y) :
    M.HasIndependentConjecture i ω := by
  intro a
  obtain ⟨j, hj⟩ := Finset.card_eq_one.mp
    (show (Finset.univ.erase i).card = 1 by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, hN])
  rw [hj, Finset.prod_singleton, conjectureAbout, weights_map, conjecture]
  congr 1
  ext ω'
  have h (k : N) : k ≠ i ↔ k = j := by
    rw [← Finset.mem_singleton, ← hj, Finset.mem_erase, and_iff_left (Finset.mem_univ k)]
  simp [h]

variable {M} in
/-- **With two players, the conjectures are an equilibrium** if both players know the game, the
conjecture of the other, and that both are rational.

Reference: Hillas & Kohlberg, *Foundations of strategic equilibrium*, in: Handbook of Game Theory 3
(2002), Corollary 12, after Aumann and Brandenburger (1995). -/
theorem isNashEquilibrium_of_card_eq_two (hN : Fintype.card N = 2) {σ : ∀ i, StdSimplex ℝ (S i)}
    (hg : ∀ i, ω ∈ M.believes i {ω' | M.payoff ω' = M.payoff ω})
    (hr : ∀ i j, ω ∈ M.believes i {ω' | M.IsRational j ω'})
    (hc : ∀ i j, ω ∈ M.believes i {ω' | M.conjecture j ω' = M.conjecture j ω})
    (hσ : ∀ i j, i ≠ j → M.conjectureAbout i ω j = σ j) :
    (M.game ω).mixedExtension.IsNashEquilibrium σ :=
  have : Nontrivial N := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  isNashEquilibrium_conjectureAbout hg hr hc hσ
    fun i => M.hasIndependentConjecture_of_card_eq_two hN i ω

end Nash

section CommonPrior

variable {M} {P : StdSimplex ℝ Y} {Z : Set Y}

/-- On a belief subspace, the prior is the average of the beliefs. -/
private theorem iConvexComb_indicator_belief (hP : M.IsConsistent P) (hZ : M.IsSubspace Z) (i : N)
    (f : Y → ℝ) : P.iConvexComb (Z.indicator f) =
      P.iConvexComb (Z.indicator fun ω => (M.belief i ω).iConvexComb f) := by
  have h₀ := iConvexComb_assoc P (M.belief i) (Z.indicator f)
  rw [hP i] at h₀
  rw [← h₀]
  refine iConvexComb_congr fun ω hω => ?_
  by_cases h : ω ∈ Z
  · rw [Set.indicator_of_mem h]
    exact iConvexComb_congr fun ω' hω' => Set.indicator_of_mem (hZ ω h i hω') f
  · rw [Set.indicator_of_notMem h]
    refine (iConvexComb_congr fun ω' hω' => ?_).trans (iConvexComb_const _ (0 : ℝ))
    refine Set.indicator_of_notMem (fun h' => h (hZ ω' h' i ?_)) f
    rw [BeliefSpace.possible_eq (M := M.toBeliefSpace) hω']
    exact hP.mem_possible hω i

/-- The event that the players in `s` play as in `a`. -/
private def plays (M : ActionBeliefs N S Y) (s : Finset N) (a : ∀ i, S i) : Set Y :=
  {ω | ∀ k ∈ s, M.act ω k = a k}

/-- Equal conjectures give equal probabilities to what the others do. -/
private theorem eventWeight_plays_congr {s : Finset N} (hi : i ∉ s)
    (a : ∀ i, S i) (h : M.conjecture i ω' = M.conjecture i ω) :
    eventWeight (M.belief i ω') (M.plays s a) = eventWeight (M.belief i ω) (M.plays s a) := by
  classical
  have hmap : (M.belief i ω').map (fun x => Function.update (M.act x) i (a i)) =
      (M.belief i ω).map fun x => Function.update (M.act x) i (a i) := by
    refine StdSimplex.weights_inj.mp (Finsupp.ext fun s => ?_)
    rw [weights_map_update, weights_map_update, h]
  have key (x : Y) : eventWeight (M.belief i x) (M.plays s a) =
      ((M.belief i x).map fun x => Function.update (M.act x) i (a i)).iConvexComb
        ({t | ∀ k ∈ s, t k = a k}.indicator fun _ => 1) := by
    rw [iConvexComb_map, eventWeight]
    refine iConvexComb_congr fun y _ => ?_
    have : y ∈ M.plays s a ↔
        Function.update (M.act y) i (a i) ∈ {t : ∀ i, S i | ∀ k ∈ s, t k = a k} :=
      forall₂_congr fun k hk => by
        rw [Function.update_of_ne (ne_of_mem_of_not_mem hk hi)]
    by_cases hy : y ∈ M.plays s a
    · rw [Set.indicator_of_mem hy, Set.indicator_of_mem (this.mp hy)]
    · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem fun h => hy (this.mpr h)]
  rw [key, key, hmap]

variable [Fintype N] [DecidableEq N]

/-- **A common prior makes commonly known conjectures fit together.** If the players have a common
prior and their conjectures are common belief, then the actions of the others are independent in
every conjecture, and any two players have the same conjecture about a third one. The true state
must have a positive probability.

Reference: Hillas & Kohlberg, *Foundations of strategic equilibrium*, in: Handbook of Game Theory 3
(2002), Corollary 13, after Aumann and Brandenburger (1995). -/
theorem conjectures_fit_of_isCommonBelief (hP : M.IsConsistent P) (hω : P.weights ω ≠ 0)
    (hc : M.IsCommonBelief {ω' | ∀ j, M.conjecture j ω' = M.conjecture j ω} ω) :
    (∀ i, M.HasIndependentConjecture i ω) ∧
      ∀ i i' j, i ≠ j → i' ≠ j → M.conjectureAbout i ω j = M.conjectureAbout i' ω j := by
  classical
  let Z := M.minimal ω
  have hZ : M.IsSubspace Z := (M.isLeast_minimal ω).1.1
  have hωZ : ω ∈ Z := (M.isLeast_minimal ω).1.2
  have hcZ (x : Y) (hx : x ∈ Z) (j : N) : M.conjecture j x = M.conjecture j ω := by
    rcases Relation.reflTransGen_iff_eq_or_transGen.mp hx with rfl | h
    · rfl
    · exact M.isCommonBelief_iff.mp hc x h j
  let m : ℝ := P.iConvexComb (Z.indicator fun _ => 1)
  have hm : m ≠ 0 := by
    change P.iConvexComb (Z.indicator fun _ => 1) ≠ 0
    rw [iConvexComb_indicator]
    refine (Finset.sum_pos' (fun x _ => by simp) ⟨ω, ?_, ?_⟩).ne'
    · exact Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr hω, hωZ⟩
    · simpa using (P.weights_nonneg ω).lt_of_ne' hω
  let q (a : ∀ i, S i) (s : Finset N) : ℝ :=
    P.iConvexComb (Z.indicator ((M.plays s a).indicator fun _ => 1))
  -- What a player does is independent of what the others do.
  have hins (a : ∀ i, S i) {i : N} {s : Finset N} (hi : i ∉ s) (A : Set Y)
      (hA : ∀ x y, y ∈ M.possible i x → (y ∈ A ↔ x ∈ A)) :
      P.iConvexComb (Z.indicator ((A ∩ M.plays s a).indicator fun _ => 1)) =
        P.iConvexComb (Z.indicator (A.indicator fun _ => 1)) *
          eventWeight (M.belief i ω) (M.plays s a) := by
    rw [iConvexComb_indicator_belief hP hZ i, mul_comm, ← iConvexComb_const_mul]
    refine iConvexComb_congr fun x _ => ?_
    by_cases hx : x ∈ Z
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
      by_cases hxA : x ∈ A
      · rw [Set.indicator_of_mem hxA, mul_one, ← eventWeight_plays_congr hi a (hcZ x hx i),
          eventWeight]
        refine iConvexComb_congr fun y hy => ?_
        have hyA := (hA x y hy).mpr hxA
        by_cases hy' : y ∈ M.plays s a
        · rw [Set.indicator_of_mem hy',
            Set.indicator_of_mem (Set.mem_inter hyA hy')]
        · rw [Set.indicator_of_notMem hy',
            Set.indicator_of_notMem fun h => hy' (Set.mem_of_mem_inter_right h)]
      · rw [Set.indicator_of_notMem hxA, mul_zero]
        refine (iConvexComb_congr fun y hy => ?_).trans (iConvexComb_const _ (0 : ℝ))
        exact Set.indicator_of_notMem
          (fun h => hxA ((hA x y hy).mp (Set.mem_of_mem_inter_left h))) _
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, mul_zero]
  have hq (a : ∀ i, S i) {i : N} {s : Finset N} (hi : i ∉ s) :
      q a s = m * eventWeight (M.belief i ω) (M.plays s a) := by
    have h := hins a hi Set.univ fun _ _ _ => by simp
    rwa [Set.univ_inter, Set.indicator_univ] at h
  have hqi (a : ∀ i, S i) {i : N} {s : Finset N} (hi : i ∉ s) :
      q a (insert i s) = q a {i} * eventWeight (M.belief i ω) (M.plays s a) := by
    have h := hins a hi (M.plays {i} a) fun x y hy => by
      simp only [plays, Finset.mem_singleton, forall_eq, Set.mem_ofPred_eq]
      rw [M.act_eq i x y hy]
    rw [← h]
    change P.iConvexComb (Z.indicator ((M.plays (insert i s) a).indicator fun _ => 1)) = _
    congr 3
    ext x
    simp [plays]
  have hprod (a : ∀ i, S i) (s : Finset N) : q a s = m * ∏ k ∈ s, (q a {k} / m) := by
    induction s using Finset.induction_on with
    | empty => simp [q, m, plays]
    | insert i s hi ih =>
      have h := ih.symm.trans (hq a hi)
      rw [hqi a hi, Finset.prod_insert hi, ← mul_left_cancel₀ hm h]
      field_simp
  have habout (a : ∀ i, S i) {i j : N} (hij : i ≠ j) :
      (M.conjectureAbout i ω j).weights (a j) = q a {j} / m := by
    rw [hq a (i := i) (by simpa using hij), mul_div_cancel_left₀ _ hm, conjectureAbout,
      weights_map]
    congr 1
    ext x
    simp [plays]
  refine ⟨fun i a => ?_, fun i i' j hi hi' => ?_⟩
  · have h := (hq a (Finset.notMem_erase i Finset.univ)).symm.trans (hprod a _)
    rw [Finset.prod_congr rfl fun k hk => habout a (Finset.ne_of_mem_erase hk).symm,
      ← mul_left_cancel₀ hm h, conjecture]
    congr 1
    ext x
    simp [plays]
  · refine StdSimplex.weights_inj.mp (Finsupp.ext fun b => ?_)
    have h := (habout (Function.update (M.act ω) j b) hi).trans (habout _ hi').symm
    simpa using h

/-- **Common prior and equilibrium.** The players have a common prior, and the true state has a
positive probability. All players know the game and know that all are rational, and the conjectures
are common belief. Then any two players have the same conjecture about a third one, and these
conjectures are a Nash equilibrium in mixed strategies.

Reference: Hillas & Kohlberg, *Foundations of strategic equilibrium*, in: Handbook of Game Theory 3
(2002), Corollary 13, after Aumann and Brandenburger (1995). -/
theorem exists_isNashEquilibrium_of_isCommonBelief [Nontrivial N] (hP : M.IsConsistent P)
    (hω : P.weights ω ≠ 0) (hg : ∀ i, ω ∈ M.believes i {ω' | M.payoff ω' = M.payoff ω})
    (hr : ∀ i j, ω ∈ M.believes i {ω' | M.IsRational j ω'})
    (hc : M.IsCommonBelief {ω' | ∀ j, M.conjecture j ω' = M.conjecture j ω} ω) :
    ∃ σ : ∀ i, StdSimplex ℝ (S i), (∀ i j, i ≠ j → M.conjectureAbout i ω j = σ j) ∧
      (M.game ω).mixedExtension.IsNashEquilibrium σ := by
  obtain ⟨hind, hagree⟩ := conjectures_fit_of_isCommonBelief hP hω hc
  choose other hother using fun j : N => exists_ne j
  have hσ (i j : N) (hij : i ≠ j) :
      M.conjectureAbout i ω j = M.conjectureAbout (other j) ω j := hagree i _ j hij (hother j)
  exact ⟨fun j => M.conjectureAbout (other j) ω j, hσ, isNashEquilibrium_conjectureAbout hg hr
    (fun i j _ h => hc [i] (by simp) h j) hσ hind⟩

end CommonPrior

end ActionBeliefs

end

end GameTheoryLib
