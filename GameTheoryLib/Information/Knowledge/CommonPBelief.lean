module

public import GameTheoryLib.Information.Knowledge.Agreement
public import GameTheoryLib.Information.Knowledge.CommonActions
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Topology.Algebra.Module.Basic
public import Mathlib.Topology.Instances.Real.Lemmas

import GameTheoryLib.NormalForm.Existence
import Mathlib.Algebra.Order.Group.Indicator
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Approximate common knowledge

Messages can get lost, so an event is almost never common knowledge. And to know that the others
know, to know that they know this, and so on for many levels, is not close to common knowledge. In
games, another notion is the right one: each player gives the event a probability of at least `q`,
and also gives a probability of at least `q` to some event in which this is always so.

With this notion, small mistakes have small effects. Players with the same prior can only disagree
a little. If the actions in an equilibrium are almost common knowledge, then private information
almost does not matter. And if it is almost common knowledge which game is played, then each
equilibrium of this game can still be played, and the players lose almost nothing.
-/

namespace GameTheoryLib

public section

open Convexity MathlibExtras Function

variable {N Ω : Type*} {ω : Ω} {q : ℝ}

/-- The states in which a player with the prior `p` and the information `r` gives the event `A` a
probability of at least `q`. The inequality is multiplied by the probability of the information, so
it always holds if the information has probability zero.

Reference: Geanakoplos, *Common Knowledge* (1994), Section 14. -/
@[expose] def pBelief (q : ℝ) (p : StdSimplex ℝ Ω) (r : Setoid Ω) (A : Set Ω) : Set Ω :=
  {ω | q * eventWeight p {ω' | r ω ω'} ≤ eventWeight p ({ω' | r ω ω'} ∩ A)}

/-- **Common `q`-belief.** There is an event `E` that contains the state `ω`. Whenever `E` occurs,
all players give `E` and also `A` a probability of at least `q`.

Reference: Geanakoplos, *Common Knowledge* (1994), Section 14, after Monderer and Samet. -/
@[expose] def IsCommonPBelief (q : ℝ) (p : N → StdSimplex ℝ Ω) (F : N → Setoid Ω) (A : Set Ω)
    (ω : Ω) : Prop :=
  ∃ E, ω ∈ E ∧ ∀ i, E ⊆ pBelief q (p i) (F i) E ∧ E ⊆ pBelief q (p i) (F i) A

section Basic

variable {p : StdSimplex ℝ Ω} {r : Setoid Ω} {A B : Set Ω}

private theorem eventWeight_mono (p : StdSimplex ℝ Ω) (h : A ⊆ B) :
    eventWeight p A ≤ eventWeight p B :=
  iConvexComb_mono fun _ _ => Set.indicator_le_indicator_of_subset h (fun _ => zero_le_one) _

private theorem eventWeight_nonneg (p : StdSimplex ℝ Ω) (A : Set Ω) : 0 ≤ eventWeight p A := by
  have h := eventWeight_mono p (Set.empty_subset A)
  rwa [eventWeight, Set.indicator_empty, iConvexComb_const] at h

private theorem eventWeight_pos (h : 0 < p.weights ω) (hω : ω ∈ A) : 0 < eventWeight p A := by
  classical
  rw [eventWeight, iConvexComb_indicator]
  refine Finset.sum_pos' (fun x _ => mul_nonneg (p.weights_nonneg x) zero_le_one) ⟨ω, ?_, ?_⟩
  · exact Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr h.ne', hω⟩
  · rwa [mul_one]

private theorem weights_pos (h : ω ∈ p.support) : 0 < p.weights ω :=
  (p.weights_nonneg ω).lt_of_ne' (Finsupp.mem_support_iff.mp h)

/-- A larger event has a larger probability. -/
theorem pBelief_mono (h : A ⊆ B) : pBelief q p r A ⊆ pBelief q p r B :=
  fun _ hω => le_trans hω (eventWeight_mono p (Set.inter_subset_inter_right _ h))

/-- What is a common belief for an event is also a common belief for each larger event. -/
theorem IsCommonPBelief.mono {p : N → StdSimplex ℝ Ω} {F : N → Setoid Ω}
    (h : IsCommonPBelief q p F A ω) (hAB : A ⊆ B) : IsCommonPBelief q p F B ω :=
  h.imp fun _ h => ⟨h.1, fun i => ⟨(h.2 i).1, (h.2 i).2.trans (pBelief_mono hAB)⟩⟩

/-- Common knowledge is common `q`-belief for each `q ≤ 1`. -/
theorem IsCommonKnowledge.isCommonPBelief {F : N → Setoid Ω} (h : IsCommonKnowledge F A ω)
    (p : N → StdSimplex ℝ Ω) (hq : q ≤ 1) : IsCommonPBelief q p F A ω := by
  have key (i : N) {x : Ω} (hx : (⨆ i, F i) ω x) {B : Set Ω}
      (hB : ∀ y, (⨆ i, F i) ω y → y ∈ B) : x ∈ pBelief q (p i) (F i) B := by
    have hsub : {y | F i x y} ∩ B = {y | F i x y} := Set.inter_eq_left.2 fun y hy =>
      hB y ((⨆ i, F i).trans hx (le_iSup F i hy))
    change q * _ ≤ eventWeight (p i) ({y | F i x y} ∩ B)
    rw [hsub]
    exact mul_le_of_le_one_left (eventWeight_nonneg _ _) hq
  exact ⟨{x | (⨆ i, F i) ω x}, (⨆ i, F i).refl ω, fun i => ⟨fun x hx => key i hx fun _ hy => hy,
    fun x hx => key i hx (isCommonKnowledge_iff.1 h)⟩⟩

/-- The states that a player cannot distinguish from some state in `E`. -/
private def hull (r : Setoid Ω) (E : Set Ω) : Set Ω := {ω | ∃ x ∈ E, r x ω}

private theorem subset_hull (r : Setoid Ω) (E : Set Ω) : E ⊆ hull r E :=
  fun x hx => ⟨x, hx, r.refl x⟩

private theorem hull_closed (r : Setoid Ω) (E : Set Ω) :
    ∀ ω ∈ hull r E, ∀ ω', r ω ω' → ω' ∈ hull r E :=
  fun _ ⟨x, hx, h⟩ _ h' => ⟨x, hx, r.trans h h'⟩

/-- If the sum over each information set is not positive, then the total sum is not positive. -/
private theorem iConvexComb_indicator_nonpos {C : Set Ω} (hC : ∀ ω ∈ C, ∀ ω', r ω ω' → ω' ∈ C)
    {g : Ω → ℝ} (hg : ∀ ω ∈ C, p.iConvexComb ({ω' | r ω ω'}.indicator g) ≤ 0) :
    p.iConvexComb (C.indicator g) ≤ 0 := by
  rw [← iConvexComb_indicator_posteriorMean p r g hC, ← iConvexComb_const p (0 : ℝ)]
  refine iConvexComb_mono fun ω hω => ?_
  replace hω := weights_pos hω
  by_cases h : ω ∈ C
  · rw [Set.indicator_of_mem h]
    have hpos := eventWeight_pos (A := {ω' | r ω ω'}) hω (r.refl ω)
    have := hg ω h
    rw [(posteriorMean_eq_iff hω).1 rfl] at this
    exact nonpos_of_mul_nonpos_right this hpos
  · rw [Set.indicator_of_notMem h]

/-- A player who gives `A` a probability of at least `q` in each state of `E` also does so on
average. -/
private theorem mul_eventWeight_hull_le {E : Set Ω} (h : E ⊆ pBelief q p r A) :
    q * eventWeight p (hull r E) ≤ eventWeight p (hull r E ∩ A) := by
  have hsum (S : Set Ω) : p.iConvexComb (S.indicator fun x => q - A.indicator (fun _ => 1) x) =
      q * eventWeight p S - eventWeight p (S ∩ A) := by
    rw [eventWeight, eventWeight, ← iConvexComb_const_mul, ← iConvexComb_sub]
    congr 1 with x
    by_cases hS : x ∈ S <;> by_cases hA : x ∈ A <;> simp [hS, hA]
  have := iConvexComb_indicator_nonpos (p := p) (hull_closed r E)
    (g := fun x => q - A.indicator (fun _ => 1) x) fun ω ⟨x, hx, hxω⟩ => by
      rw [hsum]
      have hcl : {y | r ω y} = {y | r x y} := Set.ext fun y =>
        ⟨fun hy => r.trans hxω hy, fun hy => r.trans (r.symm hxω) hy⟩
      rw [hcl]
      exact sub_nonpos.2 (h hx)
  rw [hsum] at this
  exact sub_nonpos.1 this

end Basic

section Agreement

/-- **The players can only disagree a little.** All players have the same prior, and `f` has values
between zero and one, for example the indicator function of an event. If it is common `q`-belief
that each player `i` expects `a i`, then these numbers differ by at most `1 - q`.

Reference: Geanakoplos, *Common Knowledge* (1994), Section 14, where the bound is
`2 * √((1 - q) / q)`. -/
theorem IsCommonPBelief.abs_sub_le {p : StdSimplex ℝ Ω} {F : N → Setoid Ω} {f : Ω → ℝ} {a : N → ℝ}
    (hω : 0 < p.weights ω) (hq : 0 < q) (hf₀ : ∀ x, 0 ≤ f x) (hf₁ : ∀ x, f x ≤ 1)
    (h : IsCommonPBelief q (fun _ => p) F {x | ∀ i, posteriorMean p (F i) f x = a i} ω) (i j : N) :
    |a i - a j| ≤ 1 - q := by
  obtain ⟨E, hE, hev⟩ := h
  set e := eventWeight p E
  set m := p.iConvexComb (E.indicator f)
  have he : 0 < e := eventWeight_pos hω hE
  have hm₀ : 0 ≤ m := by
    rw [← iConvexComb_const p (0 : ℝ)]
    exact iConvexComb_mono fun x _ => Set.indicator_nonneg (fun x _ => hf₀ x) x
  have hm₁ : m ≤ e := iConvexComb_mono fun x _ => Set.indicator_le_indicator (hf₁ x)
  have key (i : N) : q * m ≤ a i * e ∧ a i * e ≤ e - q * (e - m) := by
    set S := hull (F i) E
    set t := eventWeight p S
    have hES : E ⊆ S := subset_hull (F i) E
    have het : e ≤ t := eventWeight_mono p hES
    have hqt : q * t ≤ e := (mul_eventWeight_hull_le (hev i).1).trans
      (eventWeight_mono p Set.inter_subset_right)
    -- In all states of `S` with positive probability, player `i` expects `a i`.
    have hS : a i * t = p.iConvexComb (S.indicator f) := by
      rw [← iConvexComb_indicator_posteriorMean p (F i) f (hull_closed (F i) E)]
      change a i * p.iConvexComb _ = _
      rw [← iConvexComb_const_mul]
      have hpt (x : Ω) (hx : 0 < p.weights x) : a i * S.indicator (fun _ => (1 : ℝ)) x =
          S.indicator (posteriorMean p (F i) f) x := by
        by_cases hxS : x ∈ S
        · obtain ⟨y, hy, hyx⟩ : ∃ y ∈ E, F i y x := id hxS
          have hb : q * eventWeight p {z | F i y z} ≤ _ := (hev i).2 hy
          have hpos := hb.trans_lt' (mul_pos hq (eventWeight_pos (A := {z | F i y z}) hx hyx))
          have hne : ({z | F i y z} ∩ {x | ∀ i, posteriorMean p (F i) f x = a i}).Nonempty := by
            rw [Set.nonempty_iff_ne_empty]
            intro h0
            rw [h0, eventWeight, Set.indicator_empty, iConvexComb_const] at hpos
            exact hpos.false
          obtain ⟨z, hz, hza⟩ := hne
          rw [Set.indicator_of_mem hxS, Set.indicator_of_mem hxS, mul_one, ← hza i]
          exact posteriorMean_congr p ((F i).trans ((F i).symm hz) hyx)
        · rw [Set.indicator_of_notMem hxS, Set.indicator_of_notMem hxS, mul_zero]
      exact le_antisymm (iConvexComb_mono fun x hx => (hpt x (weights_pos hx)).le)
        (iConvexComb_mono fun x hx => (hpt x (weights_pos hx)).ge)
    have h₁ : m ≤ a i * t := by
      rw [hS]
      exact iConvexComb_mono fun x _ => Set.indicator_le_indicator_of_subset hES hf₀ x
    have h₂ : a i * t ≤ m + (t - e) := by
      rw [hS]
      change _ ≤ m + (p.iConvexComb _ - p.iConvexComb _)
      rw [← iConvexComb_sub, ← iConvexComb_add]
      refine iConvexComb_mono fun x _ => ?_
      by_cases hxE : x ∈ E
      · simp [hxE, hES hxE]
      · by_cases hxS : x ∈ S <;> simp [hxE, hxS, hf₁ x]
    have ht : 0 < t := he.trans_le het
    constructor
    · refine le_of_mul_le_mul_right ?_ ht
      nlinarith [mul_le_mul_of_nonneg_left hqt hm₀, mul_le_mul_of_nonneg_left h₁ he.le]
    · refine le_of_mul_le_mul_right ?_ ht
      nlinarith [mul_le_mul_of_nonneg_left hqt (sub_nonneg.2 hm₁),
        mul_le_mul_of_nonneg_left h₂ he.le]
  have hle (i j : N) : a i - a j ≤ 1 - q := by
    refine le_of_mul_le_mul_right ?_ he
    nlinarith [(key i).2, (key j).1]
  exact abs_sub_le_iff.2 ⟨hle i j, hle j i⟩

end Agreement

section Equilibrium

variable [DecidableEq N]

/-- **Private information almost does not matter.** Let it be common `q`-belief in the state `ω` in
an equilibrium that the players take the actions `a`. If one player changes the own action, then
their payoff changes by at most `M`. All states have a positive probability.

Then there are partitions `G` such that all players have the same information in `ω`, and the same
actions are possible with this information. For each player `i` there is an event `S` with a
probability of at least `q` that contains `ω`. In `S`, player `i` expects to gain at most
`(1 - q) / q * M` from another action.

Reference: Geanakoplos, *Common Knowledge* (1994), Section 14. -/
theorem IsInformationEquilibrium.exists_same_information_of_isCommonPBelief {A : N → Type*}
    {F : N → Setoid Ω} {p : N → StdSimplex ℝ Ω} {u : N → (∀ i, A i) → Ω → ℝ} {s : Ω → ∀ i, A i}
    {a : ∀ i, A i} {M : ℝ} (hp : ∀ i x, 0 < (p i).weights x) (hq : 0 < q)
    (hM : ∀ i x b, |u i (update (s x) i b) x - u i (s x) x| ≤ M)
    (hs : IsInformationEquilibrium (fun i ω => {ω' | F i ω ω'}) p u s)
    (h : IsCommonPBelief q p F {ω' | s ω' = a} ω) :
    ∃ G : N → Setoid Ω, (∀ i j, {ω' | G i ω ω'} = {ω' | G j ω ω'}) ∧
      ∀ i, (∀ x y, G i x y → s x i = s y i) ∧
        ∃ S, ω ∈ S ∧ q ≤ eventWeight (p i) S ∧ ∀ x ∈ S, ∀ b,
          q * (p i).iConvexComb ({y | G i x y}.indicator fun y =>
            u i (update (s y) i b) y - u i (s y) y) ≤
              (1 - q) * M * eventWeight (p i) {y | G i x y} := by
  obtain ⟨E, hE, hev⟩ := h
  have hmeas (i : N) {x y : Ω} (hxy : F i x y) : s x i = s y i := (hs i).1 x y <|
    Set.ext fun z => ⟨fun hz => (F i).trans ((F i).symm hxy) hz, fun hz => (F i).trans hxy hz⟩
  -- The equilibrium condition for one information set.
  have hopt (i : N) (x : Ω) (b : A i) : (p i).iConvexComb ({y | F i x y}.indicator fun y =>
      u i (update (s y) i b) y - u i (s y) y) ≤ 0 := by
    have h := sub_nonpos.2 ((hs i).2 x b)
    rw [← iConvexComb_sub] at h
    refine le_of_eq_of_le ?_ h
    congr 1 with y
    by_cases hy : F i x y
    · simp [hy, hmeas i hy]
    · simp [hy]
  have ha (i : N) {x : Ω} (hx : x ∈ E) : s x i = a i := by
    have hb : q * eventWeight (p i) {z | F i x z} ≤ _ := (hev i).2 hx
    have hpos := hb.trans_lt' (mul_pos hq (eventWeight_pos (hp i x) ((F i).refl x)))
    have hne : ({z | F i x z} ∩ {ω' | s ω' = a}).Nonempty := by
      rw [Set.nonempty_iff_ne_empty]
      intro h0
      rw [h0, eventWeight, Set.indicator_empty, iConvexComb_const] at hpos
      exact hpos.false
    obtain ⟨z, hz, hza⟩ := hne
    exact (hmeas i hz).trans (congrFun hza i)
  let G (i : N) : Setoid Ω :=
    { r := fun x y => (x ∈ E ∧ y ∈ E) ∨ (x ∉ E ∧ y ∉ E ∧ F i x y)
      iseqv := by
        refine ⟨fun x => ?_, ?_, ?_⟩
        · by_cases hx : x ∈ E
          · exact .inl ⟨hx, hx⟩
          · exact .inr ⟨hx, hx, (F i).refl x⟩
        · rintro x y (h | h)
          · exact .inl h.symm
          · exact .inr ⟨h.2.1, h.1, (F i).symm h.2.2⟩
        · rintro x y z (h | h) (h' | h')
          · exact .inl ⟨h.1, h'.2⟩
          · exact absurd h.2 h'.1
          · exact absurd h'.1 h.2.1
          · exact .inr ⟨h.1, h'.2.1, (F i).trans h.2.2 h'.2.2⟩ }
  have hin (i : N) {x : Ω} (hx : x ∈ E) : {y | G i x y} = E :=
    Set.ext fun y => ⟨fun h => h.elim (fun h => h.2) fun h => absurd hx h.1,
      fun hy => .inl ⟨hx, hy⟩⟩
  have hhull (i : N) : q * eventWeight (p i) (hull (F i) E) ≤ eventWeight (p i) E :=
    (mul_eventWeight_hull_le (hev i).1).trans (eventWeight_mono _ Set.inter_subset_right)
  refine ⟨G, fun i j => by rw [hin i hE, hin j hE], fun i => ⟨?_, E ∪ (hull (F i) E)ᶜ, .inl hE,
    ?_, ?_⟩⟩
  · rintro x y (h | h)
    · rw [ha i h.1, ha i h.2]
    · exact hmeas i h.2.2
  all_goals
    have hEh : eventWeight (p i) E ≤ eventWeight (p i) (hull (F i) E) :=
      eventWeight_mono _ (subset_hull (F i) E)
    have hEpos : 0 < eventWeight (p i) E := eventWeight_pos (hp i ω) hE
    have hq₁ : q ≤ 1 := by
      refine le_of_mul_le_mul_right ?_ (hEpos.trans_le hEh)
      rw [one_mul]
      exact (hhull i).trans hEh
  · have hsum : eventWeight (p i) (E ∪ (hull (F i) E)ᶜ) =
        1 - eventWeight (p i) (hull (F i) E) + eventWeight (p i) E := by
      rw [← eventWeight_univ (p i), eventWeight, eventWeight, eventWeight, eventWeight,
        ← iConvexComb_sub, ← iConvexComb_add]
      congr 1 with x
      by_cases hxE : x ∈ E
      · simp [hxE, subset_hull (F i) E hxE]
      · by_cases hxS : x ∈ hull (F i) E <;> simp [hxE, hxS]
    have h₁ : eventWeight (p i) (hull (F i) E) ≤ 1 :=
      (eventWeight_mono _ (Set.subset_univ _)).trans_eq (eventWeight_univ _)
    rw [hsum]
    nlinarith [hhull i, mul_nonneg (sub_nonneg.2 hq₁) (sub_nonneg.2 h₁)]
  · rintro x hx b
    have hM₀ : 0 ≤ M := (abs_nonneg _).trans (hM i x b)
    by_cases hxE : x ∈ E
    · rw [hin i hxE]
      set g : Ω → ℝ := fun y => u i (update (s y) i b) y - u i (s y) y
      have h₁ : (p i).iConvexComb ((hull (F i) E).indicator g) ≤ 0 :=
        iConvexComb_indicator_nonpos (hull_closed (F i) E) fun y _ => hopt i y b
      have h₂ : (p i).iConvexComb (E.indicator g) ≤ (p i).iConvexComb ((hull (F i) E).indicator g) +
          M * (eventWeight (p i) (hull (F i) E) - eventWeight (p i) E) := by
        rw [eventWeight, eventWeight, ← iConvexComb_sub, ← iConvexComb_const_mul,
          ← iConvexComb_add]
        refine iConvexComb_mono fun y _ => ?_
        by_cases hyE : y ∈ E
        · simp [hyE, subset_hull (F i) E hyE]
        · by_cases hyS : y ∈ hull (F i) E
          · simpa [hyE, hyS] using neg_le_iff_add_nonneg.1 (abs_le.1 (hM i y b)).1
          · simp [hyE, hyS]
      nlinarith [mul_le_mul_of_nonneg_left (h₂.trans (add_le_add_left h₁ _)) hq.le,
        mul_le_mul_of_nonneg_left (hhull i) hM₀]
    · have hxh : x ∉ hull (F i) E := hx.resolve_left hxE
      have hout : {y | G i x y} = {y | F i x y} := Set.ext fun y =>
        ⟨fun h => h.elim (fun h => absurd h.1 hxE) fun h => h.2.2,
          fun hy => .inr ⟨hxE, fun hyE => hxh ⟨y, hyE, (F i).symm hy⟩, hy⟩⟩
      rw [hout]
      exact (mul_nonpos_of_nonneg_of_nonpos hq.le (hopt i x b)).trans
        (mul_nonneg (mul_nonneg (sub_nonneg.2 hq₁) hM₀) (eventWeight_nonneg _ _))

end Equilibrium

section Robustness

variable [DecidableEq N] [Finite N] [Finite Ω] {V : N → Type*} [∀ i, AddCommGroup (V i)]
  [∀ i, Module ℝ (V i)] [∀ i, TopologicalSpace (V i)] [∀ i, IsTopologicalAddGroup (V i)]
  [∀ i, ContinuousSMul ℝ (V i)] [∀ i, T2Space (V i)] {K : ∀ i, Set (V i)}
  {F : N → Setoid Ω} {p : N → StdSimplex ℝ Ω} {u : N → (∀ i, V i) → Ω → ℝ} {a : ∀ i, V i} {M : ℝ}

/-- The general version. Here `E` is the event in which the players take the actions `a`. -/
private theorem exists_equilibrium_eq_on (ω : Ω) (hc : ∀ i, IsCompact (K i))
    (hcont : ∀ i x, ContinuousOn (fun y => u i y x) (Set.univ.pi K))
    (hconc : ∀ i x, ∀ y ∈ Set.univ.pi K, ConcaveOn ℝ (K i) fun b => u i (update y i b) x)
    (hM : ∀ i x, ∀ y ∈ Set.univ.pi K, ∀ b ∈ K i, u i (update y i b) x - u i y x ≤ M) (hq : q ≤ 1)
    (ha : ∀ i, a i ∈ K i) {E C : Set Ω}
    (hE : ∀ i, E ⊆ pBelief q (p i) (F i) (E ∩ C))
    (hC : ∀ x ∈ C, ∀ i, ∀ b ∈ K i, u i (update a i b) x ≤ u i a x) :
    ∃ s : Ω → ∀ i, V i, (∀ x i, s x i ∈ K i) ∧ (∀ i x y, F i x y → s x i = s y i) ∧
      (∀ x ∈ E, s x = a) ∧ ∀ i x, ∀ b ∈ K i,
        (p i).iConvexComb ({y | F i x y}.indicator fun y =>
          u i (update (s y) i b) y - u i (s y) y) ≤
            (1 - q) * M * eventWeight (p i) {y | F i x y} := by
  classical
  have := Fintype.ofFinite Ω
  -- The actions of the players in `E` are fixed. The remaining game has an equilibrium.
  let H : ConstrainedGame N (fun i => Ω → V i) ℝ :=
    { actions := fun i => {f | (∀ x, f x ∈ K i) ∧ (∀ x y, F i x y → f x = f y) ∧
        ∀ x ∈ E, f x = a i}
      payoff := fun g i => ∑ x, (p i).weights x * u i (fun j => g j x) x }
  have hmem {g : ∀ i, Ω → V i} (hg : g ∈ Set.univ.pi H.actions) (x : Ω) :
      (fun j => g j x) ∈ Set.univ.pi K := fun j _ => (hg j (Set.mem_univ j)).1 x
  have hupd (g : ∀ i, Ω → V i) (i : N) (f : Ω → V i) (x : Ω) :
      (fun j => update g i f j x) = update (fun j => g j x) i (f x) := by
    ext1 j
    exact apply_update (fun j (h : Ω → V j) => h x) g i f j
  have hKv (i : N) : Convex ℝ (K i) := (hconc i ω a fun j _ => ha j).1
  obtain ⟨σ, hσ⟩ := ConstrainedGame.exists_isNashEquilibrium_of_concaveOn (G := H)
    (fun i => ⟨fun _ => a i, fun _ => ha i, fun _ _ _ => rfl, fun _ _ => rfl⟩)
    (fun i => by
      have hcl : IsClosed {f : Ω → V i | (∀ x y, F i x y → f x = f y) ∧ ∀ x ∈ E, f x = a i} := by
        simp only [Set.ofPred_and, Set.ofPred_forall]
        refine .inter (isClosed_iInter fun x => isClosed_iInter fun y => isClosed_iInter fun _ =>
          isClosed_eq (continuous_apply x) (continuous_apply y))
          (isClosed_iInter fun x => isClosed_iInter fun _ =>
            isClosed_eq (continuous_apply x) continuous_const)
      convert (isCompact_univ_pi fun _ : Ω => hc i).inter_right hcl using 1
      ext f
      simp [H])
    (fun i => continuousOn_finsetSum _ fun x _ => continuousOn_const.mul <|
      (hcont i x).comp (by fun_prop) fun g hg => hmem hg x)
    (fun g hg i => by
      refine ⟨fun f hf f' hf' α β hα hβ hαβ => ⟨fun x => hKv i (hf.1 x) (hf'.1 x) hα hβ hαβ,
        fun x y h => ?_, fun x hx => ?_⟩, fun f hf f' hf' α β hα hβ hαβ => ?_⟩
      · simp only [Pi.add_apply, Pi.smul_apply, hf.2.1 x y h, hf'.2.1 x y h]
      · simp only [Pi.add_apply, Pi.smul_apply, hf.2.2 x hx, hf'.2.2 x hx, ← add_smul, hαβ,
          one_smul]
      · simp only [ConstrainedGame.ownPayoff, H, hupd, smul_eq_mul, Finset.mul_sum]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun x _ => ?_
        have h := (hconc i x _ (hmem hg x)).2 (hf.1 x) (hf'.1 x) hα hβ hαβ
        have h' := mul_le_mul_of_nonneg_left h ((p i).weights_nonneg x)
        simp only [smul_eq_mul] at h'
        refine le_of_eq_of_le ?_ h'
        ring)
  have hs : (fun i => (σ i).val) ∈ Set.univ.pi H.actions := fun i _ => (σ i).2
  refine ⟨fun x i => (σ i).val x, fun x i => (σ i).2.1 x, fun i => (σ i).2.2.1,
    fun x hx => funext fun i => (σ i).2.2.2 x hx, fun i x b hb => ?_⟩
  have hM₀ : 0 ≤ M := by
    have h := hM i ω a (fun j _ => ha j) (a i) (ha i)
    rwa [update_eq_self, sub_self] at h
  by_cases hx : ∃ y ∈ E, F i y x
  · -- Here the action is fixed, and the others probably also take the actions `a`.
    obtain ⟨y, hy, hyx⟩ := hx
    have hcl : {z | F i y z} = {z | F i x z} := Set.ext fun z =>
      ⟨fun hz => (F i).trans ((F i).symm hyx) hz, fun hz => (F i).trans hyx hz⟩
    have hb' : q * eventWeight (p i) {z | F i y z} ≤ _ := hE i hy
    rw [hcl] at hb'
    have h₂ : (p i).iConvexComb ({z | F i x z}.indicator fun z =>
        u i (update (fun j => (σ j).val z) i b) z - u i (fun j => (σ j).val z) z) ≤
        M * (eventWeight (p i) {z | F i x z} -
          eventWeight (p i) ({z | F i x z} ∩ (E ∩ C))) := by
      rw [eventWeight, eventWeight, ← iConvexComb_sub, ← iConvexComb_const_mul]
      refine iConvexComb_mono fun z _ => ?_
      by_cases hz : F i x z
      · by_cases hzE : z ∈ E ∩ C
        · have hza : (fun j => (σ j).val z) = a := funext fun j => (σ j).2.2.2 z hzE.1
          simpa [hz, hzE, hza] using hC z hzE.2 i b hb
        · simpa [hz, hzE] using hM i z _ (hmem hs z) b hb
      · simp [hz]
    nlinarith [mul_le_mul_of_nonneg_left hb' hM₀]
  · -- Here the player is free, and does the best.
    push Not at hx
    let f : Ω → V i := fun z => if F i x z then b else (σ i).val z
    have hf : f ∈ H.actions i := by
      refine ⟨fun z => ?_, fun y z hyz => ?_, fun z hz => ?_⟩
      · by_cases hz : F i x z
        · simpa [f, hz] using hb
        · simpa [f, hz] using (σ i).2.1 z
      · by_cases hy : F i x y
        · simp [f, hy, (F i).trans hy hyz]
        · have hz : ¬ F i x z := fun hz => hy ((F i).trans hz ((F i).symm hyz))
          simpa [f, hy, hz] using (σ i).2.2.1 y z hyz
      · have hz' : ¬ F i x z := fun h => hx z hz ((F i).symm h)
        simpa [f, hz'] using (σ i).2.2.2 z hz
    have h := hσ i ⟨f, hf⟩
    have hdev : (fun j => (StrategicGame.deviate (G := H.toStrategicGame) σ i ⟨f, hf⟩ j).val) =
        update (fun j => (σ j).val) i f := by
      ext1 j
      exact apply_update (fun j (y : H.actions j) => y.val) _ i _ j
    change H.payoff _ i ≤ H.payoff _ i at h
    rw [hdev] at h
    simp only [H, hupd] at h
    refine le_trans ?_ (mul_nonneg (mul_nonneg (sub_nonneg.2 hq) hM₀) (eventWeight_nonneg _ _))
    rw [iConvexComb_eq_univ_sum]
    refine le_of_eq_of_le ?_ (sub_nonpos.2 h)
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases hz : F i x z
    · simp [f, hz, mul_sub]
    · simp [f, hz]

/-- **Equilibria survive if the game is almost common knowledge.** There are finitely many players
and states. The action sets are compact and convex, and the payoffs are continuous, concave in the
own action, and no player gains more than `M` from a change of the own action. In each state of `C`,
the actions `a` are an equilibrium of the game that is played there. Whenever `C` occurs, each
player gives `C` a probability of at least `q`.

Then there are strategies `s` that only use the private information. The players take the actions
`a` whenever `C` occurs. In all states, no player expects to gain more than `(1 - q) * M` from
another action.

Reference: Geanakoplos, *Common Knowledge* (1994), Section 14, after Monderer and Samet. -/
theorem exists_approx_equilibrium_of_pBelief (hc : ∀ i, IsCompact (K i))
    (hcont : ∀ i x, ContinuousOn (fun y => u i y x) (Set.univ.pi K))
    (hconc : ∀ i x, ∀ y ∈ Set.univ.pi K, ConcaveOn ℝ (K i) fun b => u i (update y i b) x)
    (hM : ∀ i x, ∀ y ∈ Set.univ.pi K, ∀ b ∈ K i, u i (update y i b) x - u i y x ≤ M) (hq : q ≤ 1)
    (ha : ∀ i, a i ∈ K i) {C : Set Ω} (hE : ∀ i, C ⊆ pBelief q (p i) (F i) C)
    (hC : ∀ x ∈ C, ∀ i, ∀ b ∈ K i, u i (update a i b) x ≤ u i a x) :
    ∃ s : Ω → ∀ i, V i, (∀ x i, s x i ∈ K i) ∧ (∀ i x y, F i x y → s x i = s y i) ∧
      (∀ x ∈ C, s x = a) ∧ ∀ i x, ∀ b ∈ K i,
        (p i).iConvexComb ({y | F i x y}.indicator fun y =>
          u i (update (s y) i b) y - u i (s y) y) ≤
            (1 - q) * M * eventWeight (p i) {y | F i x y} :=
  (isEmpty_or_nonempty Ω).elim
    (fun _ => ⟨isEmptyElim, isEmptyElim, fun _ x => isEmptyElim x, isEmptyElim,
      fun _ x => isEmptyElim x⟩)
    fun ⟨ω⟩ => exists_equilibrium_eq_on ω hc hcont hconc hM hq ha
      (fun i => by rw [Set.inter_self]; exact hE i) hC

/-- **The version with common `q`-belief.** Let it only be common `q`-belief in the state `ω` that
the actions `a` are an equilibrium of the game that is played. Then the players take the actions `a`
in the state `ω`, and no player expects to gain more than `2 * (1 - q) * M` in any state.

Reference: Geanakoplos, *Common Knowledge* (1994), Section 14, after Monderer and Samet. -/
theorem IsCommonPBelief.exists_approx_equilibrium (hc : ∀ i, IsCompact (K i))
    (hcont : ∀ i x, ContinuousOn (fun y => u i y x) (Set.univ.pi K))
    (hconc : ∀ i x, ∀ y ∈ Set.univ.pi K, ConcaveOn ℝ (K i) fun b => u i (update y i b) x)
    (hM : ∀ i x, ∀ y ∈ Set.univ.pi K, ∀ b ∈ K i, u i (update y i b) x - u i y x ≤ M) (hq : q ≤ 1)
    (ha : ∀ i, a i ∈ K i)
    (h : IsCommonPBelief q p F {x | ∀ i, ∀ b ∈ K i, u i (update a i b) x ≤ u i a x} ω) :
    ∃ s : Ω → ∀ i, V i, (∀ x i, s x i ∈ K i) ∧ (∀ i x y, F i x y → s x i = s y i) ∧ s ω = a ∧
      ∀ i x, ∀ b ∈ K i, (p i).iConvexComb ({y | F i x y}.indicator fun y =>
        u i (update (s y) i b) y - u i (s y) y) ≤
          2 * (1 - q) * M * eventWeight (p i) {y | F i x y} := by
  obtain ⟨E, hE, hev⟩ := h
  set C := {x | ∀ i, ∀ b ∈ K i, u i (update a i b) x ≤ u i a x}
  have hEC (i : N) : E ⊆ pBelief (2 * q - 1) (p i) (F i) (E ∩ C) := by
    intro x hx
    -- Two events of probability at least `q` occur together with probability `2 * q - 1`.
    have hb₁ : q * eventWeight (p i) {y | F i x y} ≤ _ := (hev i).1 hx
    have hb₂ : q * eventWeight (p i) {y | F i x y} ≤ _ := (hev i).2 hx
    set D := {y | F i x y}
    change (2 * q - 1) * eventWeight (p i) D ≤ eventWeight (p i) (D ∩ (E ∩ C))
    have hadd : eventWeight (p i) (D ∩ E) + eventWeight (p i) (D ∩ C) ≤
        eventWeight (p i) D + eventWeight (p i) (D ∩ (E ∩ C)) := by
      rw [eventWeight, eventWeight, eventWeight, eventWeight, ← iConvexComb_add,
        ← iConvexComb_add]
      refine iConvexComb_mono fun y _ => ?_
      by_cases hD : y ∈ D <;> by_cases hyE : y ∈ E <;> by_cases hyC : y ∈ C <;>
        simp [hD, hyE, hyC]
    linarith
  obtain ⟨s, h₁, h₂, h₃, h₄⟩ := exists_equilibrium_eq_on ω hc hcont hconc hM (by linarith) ha hEC
    fun x hx => hx
  exact ⟨s, h₁, h₂, h₃ ω hE, fun i x b hb => (h₄ i x b hb).trans_eq (by ring)⟩

end Robustness

end

end GameTheoryLib
