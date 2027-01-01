module

public import GameTheoryLib.Information.Knowledge.CommonKnowledge
public import GameTheoryLib.Information.Knowledge.InformationErrors
public import Mathlib.Data.Set.Pairwise.Lattice

import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Linarith

/-!
# Common knowledge of actions, and no speculation

Players with different information act differently. But if their actions are common knowledge, then
the differences of information do not explain anything: some event would lead to the same actions if
all players only knew this event. In an equilibrium, the players could as well have the same
information.

In the second part, each player has a safe action, and the safe actions of all players are
efficient. Then the players do not speculate: the safe actions are the only equilibrium, for all
kinds of private information. Here the actions do not have to be common knowledge.
-/

namespace GameTheoryLib

public section

open Convexity MathlibExtras Function

variable {N Ω : Type*} {ω : Ω}

section SureThing

variable {A : Type*}

/-- **The sure-thing principle.** If a rule takes the action `a` for each of some disjoint events,
then it also takes the action `a` if it only knows that one of these events occurs.

Reference: Geanakoplos, *Common Knowledge* (1994), Section 6. -/
@[expose] def IsSureThing (ψ : Set Ω → A) : Prop :=
  ∀ (a : A) (C : Set (Set Ω)), C.Nonempty → C.PairwiseDisjoint id → (∀ S ∈ C, ψ S = a) →
    ψ (⋃₀ C) = a

/-- **Common knowledge of actions negates differences of information.** Each player has a rule with
the sure-thing principle. If it is common knowledge in the state `ω` that each player `i` takes the
action `a i`, then the finest public event at `ω` leads to the same actions.

Reference: Geanakoplos, *Common Knowledge* (1994), Section 6. -/
theorem IsSureThing.apply_class_eq {A : N → Type*} {ψ : ∀ i, Set Ω → A i}
    (hψ : ∀ i, IsSureThing (ψ i)) {F : N → Setoid Ω} {a : ∀ i, A i}
    (h : ∀ i, IsCommonKnowledge F {ω' | ψ i {x | F i ω' x} = a i} ω) (i : N) :
    ψ i {ω' | (⨆ i, F i) ω ω'} = a i := by
  have hunion : {ω' | (⨆ i, F i) ω ω'} =
      ⋃₀ ((fun ω' => {x | F i ω' x}) '' {ω' | (⨆ i, F i) ω ω'}) := by
    refine Set.Subset.antisymm (fun x hx => ⟨_, ⟨x, hx, rfl⟩, (F i).refl x⟩) ?_
    rintro x ⟨_, ⟨y, hy, rfl⟩, hx⟩
    exact (⨆ i, F i).trans hy (le_iSup F i hx)
  rw [hunion]
  refine hψ i (a i) _ ⟨_, ω, (⨆ i, F i).refl ω, rfl⟩ ?_ ?_
  · rintro _ ⟨x, -, rfl⟩ _ ⟨y, -, rfl⟩ hne
    refine Set.disjoint_left.2 fun z (hz : F i x z) (hz' : F i y z) => hne (Set.ext fun w => ?_)
    have hxy : F i x y := (F i).trans hz ((F i).symm hz')
    exact ⟨fun hw => (F i).trans ((F i).symm hxy) hw, fun hw => (F i).trans hxy hw⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact isCommonKnowledge_iff.1 (h i) x hx

/-- **Players with the same rule cannot agree to act differently.**

Reference: Geanakoplos, *Common Knowledge* (1994), Section 6. -/
theorem IsSureThing.eq_of_isCommonKnowledge {ψ : Set Ω → A} (hψ : IsSureThing ψ)
    {F : N → Setoid Ω} {a : N → A}
    (h : ∀ i, IsCommonKnowledge F {ω' | ψ {x | F i ω' x} = a i} ω) (i j : N) : a i = a j :=
  (IsSureThing.apply_class_eq (fun _ => hψ) h i).symm.trans
    (IsSureThing.apply_class_eq (fun _ => hψ) h j)

/-- To accept a bet if and only if it has a positive expectation satisfies the sure-thing
principle.

Reference: Geanakoplos, *Common Knowledge* (1994), Section 6. -/
theorem isSureThing_expectation_pos [Finite Ω] (p : StdSimplex ℝ Ω) (x : Ω → ℝ) :
    IsSureThing fun S : Set Ω => 0 < p.iConvexComb (S.indicator x) := by
  classical
  have := Fintype.ofFinite Ω
  intro a C hne hC ha
  have hsum : p.iConvexComb ((⋃₀ C).indicator x) =
      ∑ S ∈ C.toFinset, p.iConvexComb (S.indicator x) := by
    simp only [iConvexComb_eq_univ_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [← Finset.mul_sum]
    congr 1
    by_cases h : ω ∈ ⋃₀ C
    · obtain ⟨S, hS, hω⟩ := h
      rw [Set.indicator_of_mem (Set.mem_sUnion.2 ⟨S, hS, hω⟩), Finset.sum_eq_single S]
      · rw [Set.indicator_of_mem hω]
      · intro T hT hTS
        exact Set.indicator_of_notMem (fun h' => Set.disjoint_left.1
          (hC (Set.mem_toFinset.1 hT) hS hTS) h' hω) _
      · exact fun h' => absurd (Set.mem_toFinset.2 hS) h'
    · rw [Set.indicator_of_notMem h, Finset.sum_eq_zero]
      exact fun S hS => Set.indicator_of_notMem
        (fun h' => h ⟨S, Set.mem_toFinset.1 hS, h'⟩) _
  obtain ⟨S₀, hS₀⟩ := hne
  beta_reduce
  rw [hsum]
  by_cases h : a
  · rw [eq_true h]
    refine eq_true (Finset.sum_pos (fun S hS => ?_) ⟨S₀, Set.mem_toFinset.2 hS₀⟩)
    exact (ha S (Set.mem_toFinset.1 hS)).mpr h
  · rw [eq_false h]
    refine eq_false (Finset.sum_nonpos fun S hS => ?_).not_gt
    exact not_lt.1 fun h' => h ((ha S (Set.mem_toFinset.1 hS)).mp h')

end SureThing

section Equilibrium

variable [DecidableEq N] {A : N → Type*} {P : N → Ω → Set Ω} {p : N → StdSimplex ℝ Ω}
  {u : N → (∀ i, A i) → Ω → ℝ} {s : Ω → ∀ i, A i}

/-- An equilibrium of a game with private information. In the state `ω`, player `i` thinks that the
states in `P i ω` are possible, has the prior `p i`, and takes the action `s ω i`. It only depends
on the information, and is best against the actions of the others. The payoff can depend on the
state.

Reference: Geanakoplos, *Common Knowledge* (1994), Section 9. -/
@[expose] def IsInformationEquilibrium (P : N → Ω → Set Ω) (p : N → StdSimplex ℝ Ω)
    (u : N → (∀ i, A i) → Ω → ℝ) (s : Ω → ∀ i, A i) : Prop :=
  ∀ i, IsOptimalRule (P i) (p i) (fun a ω => u i (update (s ω) i a) ω) fun ω => s ω i

/-- **The same equilibrium with the same information.** Let it be common knowledge in the state `ω`
which actions the players take. Then there are other partitions such that all players have the same
information in `ω`, and the same actions are still an equilibrium.

Reference: Geanakoplos, *Common Knowledge* (1994), Section 9. -/
theorem IsInformationEquilibrium.exists_same_information [Finite Ω] {F : N → Setoid Ω}
    (hs : IsInformationEquilibrium (fun i ω => {ω' | F i ω ω'}) p u s) {a : ∀ i, A i}
    (h : IsCommonKnowledge F {ω' | s ω' = a} ω) :
    ∃ G : N → Setoid Ω, (∀ i j, {ω' | G i ω ω'} = {ω' | G j ω ω'}) ∧
      IsInformationEquilibrium (fun i ω => {ω' | G i ω ω'}) p u s := by
  set E : Set Ω := {ω' | (⨆ i, F i) ω ω'}
  have hω : ω ∈ E := (⨆ i, F i).refl ω
  have hE (i : N) {x y : Ω} (hxy : F i x y) : x ∈ E ↔ y ∈ E :=
    ⟨fun hx => (⨆ i, F i).trans hx (le_iSup F i hxy),
      fun hy => (⨆ i, F i).trans hy (le_iSup F i ((F i).symm hxy))⟩
  have ha {x : Ω} (hx : x ∈ E) : s x = a := isCommonKnowledge_iff.1 h x hx
  let G (i : N) : Setoid Ω :=
    { r := fun x y => (x ∈ E ∧ y ∈ E) ∨ (x ∉ E ∧ F i x y)
      iseqv := by
        refine ⟨fun x => ?_, ?_, ?_⟩
        · by_cases hx : x ∈ E
          · exact .inl ⟨hx, hx⟩
          · exact .inr ⟨hx, (F i).refl x⟩
        · rintro x y (h | h)
          · exact .inl h.symm
          · exact .inr ⟨fun hy => h.1 ((hE i h.2).2 hy), (F i).symm h.2⟩
        · rintro x y z (h | h) (h' | h')
          · exact .inl ⟨h.1, h'.2⟩
          · exact absurd h.2 h'.1
          · exact absurd ((hE i h.2).2 h'.1) h.1
          · exact .inr ⟨h.1, (F i).trans h.2 h'.2⟩ }
  have hin (i : N) {x : Ω} (hx : x ∈ E) : {y | G i x y} = E :=
    Set.ext fun y => ⟨fun h => h.elim (fun h => h.2) fun h => absurd hx h.1,
      fun hy => .inl ⟨hx, hy⟩⟩
  have hout (i : N) {x : Ω} (hx : x ∉ E) : {y | G i x y} = {y | F i x y} :=
    Set.ext fun y => ⟨fun h => h.elim (fun h => absurd h.1 hx) fun h => h.2,
      fun hy => .inr ⟨hx, hy⟩⟩
  refine ⟨G, fun i j => by rw [hin i hω, hin j hω], fun i => ⟨fun x y hxy => ?_, fun x b => ?_⟩⟩
  · have hxy' : G i x y := (Set.ext_iff.1 hxy y).2 ((G i).refl y)
    rcases hxy' with h | h
    · exact (congrFun (ha h.1) i).trans (congrFun (ha h.2) i).symm
    · exact (hs i).1 x y (Set.ext fun z => ⟨fun hz => (F i).trans ((F i).symm h.2) hz,
        fun hz => (F i).trans h.2 hz⟩)
  · by_cases hx : x ∈ E
    · beta_reduce
      rw [hin i hx]
      refine ((hs i).iConvexComb_indicator_le (isNondeluded_setoid _) (knowsThatKnows_setoid _)
        (isNested_setoid _) (fun y hy z hz => (hE i hz).1 hy) b).trans_eq ?_
      refine congrArg (p i).iConvexComb (Set.indicator_congr fun y hy => ?_)
      rw [ha hx, ha hy]
    · beta_reduce
      rw [hout i hx]
      exact (hs i).2 x b

variable {z : ∀ i, A i} {v : N → ℝ}

/-- **No speculation.** Each player `i` has a safe action `z i`, which gives them `v i` on average,
for all actions of the others. The safe actions are efficient: if each player gets at least `v i` on
average, then all players use their safe actions in all states. Then the safe actions are the only
equilibrium.

The information does not have to be a partition. It is enough that the players never exclude the
true state, know what they know, and have nested information.

Reference: Geanakoplos, *Common Knowledge* (1994), Section 10. -/
theorem isInformationEquilibrium_iff_eq_safe [Finite Ω] (h0 : ∀ i, IsNondeluded (P i))
    (hK : ∀ i, KnowsThatKnows (P i)) (hN : ∀ i, IsNested (P i))
    (hsafe : ∀ i (g : Ω → ∀ i, A i),
      ((p i).iConvexComb fun ω => u i (update (g ω) i (z i)) ω) = v i)
    (heff : ∀ g : Ω → ∀ i, A i, (∀ i, v i ≤ (p i).iConvexComb fun ω => u i (g ω) ω) →
      g = fun _ => z) :
    IsInformationEquilibrium P p u s ↔ s = fun _ => z := by
  classical
  have := Fintype.ofFinite Ω
  constructor
  · -- Each player could ignore the information and take the safe action.
    refine fun hs => heff s fun i => ?_
    have h := (hs i).iConvexComb_le (h0 i) (hK i) (hN i) (r := ⊤) (fun _ _ _ => trivial)
      (g := fun _ => z i) fun _ _ _ => rfl
    simpa only [update_eq_self, hsafe i s] using h
  · rintro rfl i
    refine ⟨fun _ _ _ => rfl, fun ω a => ?_⟩
    by_contra! hlt
    simp only [update_eq_self] at hlt
    -- Use the better action exactly for this information.
    let g (ω' : Ω) : ∀ i, A i := if ω' ∈ P i ω then update z i a else z
    have hsplit (y : Ω → ℝ) : (p i).iConvexComb y =
        (p i).iConvexComb ((P i ω).indicator y) + (p i).iConvexComb ((P i ω)ᶜ.indicator y) := by
      rw [← iConvexComb_add]
      exact congrArg (p i).iConvexComb
        (funext fun x => (Set.indicator_self_add_compl_apply _ y x).symm)
    have hgi : v i ≤ (p i).iConvexComb fun ω' => u i (g ω') ω' := by
      have h₁ := hsafe i fun _ => z
      simp only [update_eq_self] at h₁
      rw [hsplit] at h₁ ⊢
      have e₁ : (P i ω).indicator (fun ω' => u i (g ω') ω') =
          (P i ω).indicator fun ω' => u i (update z i a) ω' :=
        Set.indicator_congr fun x hx => by simp [g, hx]
      have e₂ : (P i ω)ᶜ.indicator (fun ω' => u i (g ω') ω') =
          (P i ω)ᶜ.indicator fun ω' => u i z ω' :=
        Set.indicator_congr fun x hx => by simp [g, Set.notMem_of_mem_compl hx]
      rw [e₁, e₂]
      linarith
    have hg : g = fun _ => z := by
      refine heff g fun j => ?_
      rcases eq_or_ne j i with rfl | hj
      · exact hgi
      · refine (hsafe j g).ge.trans_eq (congrArg (p j).iConvexComb (funext fun x => ?_))
        rw [show z j = g x j by
          by_cases hx : x ∈ P i ω <;> simp [g, hx, hj], update_eq_self]
    refine hlt.ne (congrArg (p i).iConvexComb (Set.indicator_congr fun x hx => ?_))
    have := congrFun hg x
    simp only [g, hx, ite_true] at this
    rw [this]

end Equilibrium

end

end GameTheoryLib
