module

public import GameTheoryLib.ExtensiveForm.Kuhn
public import GameTheoryLib.ExtensiveForm.Sequential

import Mathlib.Tactic.Linarith

/-!
# Changes of a plan from an information set on

A player with perfect recall has a plan, and changes it from the information set `g` on. Then the
probability to reach `g` stays the same, and the gain in the whole game is the gain at `g`, weighted
by the probabilities of its nodes (`behavioralPayoff_sub_of_onlyBelow`).

The information sets that can come after `g` are the *followers* of `g`. With perfect recall, play
meets a follower only after `g` (`PerfectRecall.onlyBelow_followers`).

These are tools for quasi-perfect equilibria.
-/

namespace GameTheoryLib

@[expose] public section

open Convexity MathlibExtras

universe u v w

variable {N : Type u}

namespace GameTree

variable {I : InformationSets.{u, v, w} N} {i : N} {g : I.label i}

/-- Sums over the visits to an information set only depend on the values at its nodes. -/
theorem visitSum_mono_node {b : I.BehavioralProfile} {t : GameTree I} {F F' : GameTree I → ℝ}
    (h : ∀ x : t.Node i g, F (t.subtree x) ≤ F' (t.subtree x)) :
    t.visitSum b i g F ≤ t.visitSum b i g F' := by
  let := Fintype.ofFinite (t.Node i g)
  rw [visitSum_eq_sum, visitSum_eq_sum]
  exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (t.reachProb_nonneg b x)

/-- Sums over the visits are equal if the values at all nodes are equal. -/
theorem visitSum_congr_node {b : I.BehavioralProfile} {t : GameTree I} {F F' : GameTree I → ℝ}
    (h : ∀ x : t.Node i g, F (t.subtree x) = F' (t.subtree x)) :
    t.visitSum b i g F = t.visitSum b i g F' :=
  (visitSum_mono_node fun x => (h x).le).antisymm (visitSum_mono_node fun x => (h x).ge)

/-- An average can be taken inside the sum over the visits. -/
theorem visitSum_iConvexComb {ι : Type*} (b : I.BehavioralProfile) (t : GameTree I)
    (p : StdSimplex ℝ ι) (F : ι → GameTree I → ℝ) :
    (t.visitSum b i g fun r => p.iConvexComb fun a => F a r) =
      p.iConvexComb fun a => t.visitSum b i g (F a) := by
  let := Fintype.ofFinite (t.Node i g)
  simp only [visitSum_eq_sum, iConvexComb_finsetSum, iConvexComb_const_mul]

/-- A finite sum can be taken inside the sum over the visits. -/
theorem visitSum_finsetSum {ι : Type*} (b : I.BehavioralProfile) (t : GameTree I)
    (s : Finset ι) (F : ι → GameTree I → ℝ) :
    (t.visitSum b i g fun r => ∑ k ∈ s, F k r) = ∑ k ∈ s, t.visitSum b i g (F k) := by
  let := Fintype.ofFinite (t.Node i g)
  simp only [visitSum_eq_sum, Finset.mul_sum]
  exact Finset.sum_comm

/-- The trees at the nodes inherit that no information set is met twice. -/
theorem NoAbsentMindedness.subtree {t : GameTree I} (ht : t.NoAbsentMindedness i)
    (x : t.Node i g) : (t.subtree x).NoAbsentMindedness i := by
  induction t with
  | terminal => exact x.elim
  | chance p next ih => exact ih _ (ht _) x.2
  | decision j k next ih =>
    obtain x | x := x
    · exact ht
    · exact ih _ (ht _).2 x.2

/-- At a node of `g`, the sum over the visits to `g` only contains this node, if no information set
is met twice. -/
theorem visitSum_decision_self {next : I.action i g → GameTree I}
    (hi : (GameTree.decision i g next).NoAbsentMindedness i) (b : I.BehavioralProfile)
    (F : GameTree I → ℝ) :
    (GameTree.decision i g next).visitSum b i g F = F (.decision i g next) := by
  have hz (a) : (next a).visitSum b i g F = 0 := visitSum_of_not_occurs ((hi a).1 rfl)
  simp only [visitSum, hz, iConvexComb_const, add_zero, ite_true]

/-- Play meets the information sets in `B` only after a visit to `g`. -/
def OnlyBelow (g : I.label i) (B : Set (I.label i)) : GameTree I → Prop
  | .terminal _ => True
  | .chance (finite := _) _ next => ∀ c, (next c).OnlyBelow g B
  | .decision j k next => (⟨j, k⟩ : Σ j, I.label j) = ⟨i, g⟩ ∨
      (∀ h, (⟨j, k⟩ : Σ j, I.label j) = ⟨i, h⟩ → h ∉ B) ∧ ∀ a, (next a).OnlyBelow g B

variable [DecidableEq N]

section Change

variable {B : Set (I.label i)} {β β' : I.BehavioralStrategy i}

private theorem update_eq_update (b : I.BehavioralProfile) (hβ : ∀ h ∉ B, β' h = β h) {j : N}
    {k : I.label j} (hk : ∀ h, (⟨j, k⟩ : Σ j, I.label j) = ⟨i, h⟩ → h ∉ B) :
    Function.update b i β' j k = Function.update b i β j k := by
  by_cases hj : j = i
  · subst hj
    rw [Function.update_self, Function.update_self, hβ k (hk k rfl)]
  · rw [Function.update_of_ne hj, Function.update_of_ne hj]

/-- A change after `g` does not change how `g` is reached. -/
theorem visitSum_eq_of_onlyBelow (b : I.BehavioralProfile) (hβ : ∀ h ∉ B, β' h = β h)
    {t : GameTree I} (ht : t.OnlyBelow g B) (hi : t.NoAbsentMindedness i)
    (F : GameTree I → ℝ) :
    t.visitSum (Function.update b i β') i g F = t.visitSum (Function.update b i β) i g F := by
  induction t with
  | terminal => rfl
  | chance p next ih => simp only [visitSum, fun c => ih c (ht c) (hi c)]
  | decision j k next ih =>
    obtain hk | ⟨hk, hn⟩ := ht
    · cases hk
      rw [visitSum_decision_self hi, visitSum_decision_self hi]
    · simp only [visitSum, fun a => ih a (hn a) (hi a).2, update_eq_update b hβ hk]

/-- **The gain from a change after `g`** is the gain at the nodes of `g`, weighted by the
probabilities to reach them. -/
theorem behavioralPayoff_sub_of_onlyBelow (b : I.BehavioralProfile) (hβ : ∀ h ∉ B, β' h = β h)
    {t : GameTree I} (ht : t.OnlyBelow g B) (hi : t.NoAbsentMindedness i) :
    t.behavioralPayoff (Function.update b i β') i - t.behavioralPayoff (Function.update b i β) i =
      t.visitSum (Function.update b i β) i g fun r =>
        r.behavioralPayoff (Function.update b i β') i -
          r.behavioralPayoff (Function.update b i β) i := by
  induction t with
  | terminal => exact sub_self _
  | chance p next ih =>
    simp only [visitSum, behavioralPayoff, ← fun c => ih c (ht c) (hi c), iConvexComb_sub]
  | decision j k next ih =>
    by_cases hg : (⟨j, k⟩ : Σ j, I.label j) = ⟨i, g⟩
    · cases hg
      rw [visitSum_decision_self hi]
    · obtain ⟨hk, hn⟩ := ht.resolve_left hg
      simp only [visitSum, behavioralPayoff, hg, ite_false, zero_add,
        ← fun a => ih a (hn a) (hi a).2, update_eq_update b hβ hk, iConvexComb_sub]

end Change

/-! ### Followers of an information set -/

/-- The **followers** of `g`: the set `g` and all information sets of the player that have a node
after `g`. -/
def followers (t : GameTree I) (g : I.label i) : Set (I.label i) :=
  {k | k = g ∨ ∃ e a, t.Experience i k [] e ∧ (⟨g, a⟩ : I.Move i) ∈ e}

private theorem onlyBelow_aux {B : Set (I.label i)} {t : GameTree I} {e : List (I.Move i)}
    (he : ∀ a, (⟨g, a⟩ : I.Move i) ∉ e)
    (hB : ∀ k ∈ B, k ≠ g → ∀ e', t.Experience i k e e' → ∃ a, (⟨g, a⟩ : I.Move i) ∈ e') :
    t.OnlyBelow g B := by
  induction t generalizing e with
  | terminal => trivial
  | chance p next ih => exact fun c => ih c he fun k hk hkg e' h => hB k hk hkg e' ⟨c, h⟩
  | decision j k next ih =>
    by_cases hk : (⟨j, k⟩ : Σ j, I.label j) = ⟨i, g⟩
    · exact Or.inl hk
    refine Or.inr ⟨fun h hh hhB => ?_, fun a => ih a (e := I.record i k a e) (fun c hc => ?_)
      fun k' hk' hkg e' h => hB k' hk' hkg e' (Or.inr ⟨a, h⟩)⟩
    · obtain ⟨a, ha⟩ := hB h hhB (fun hg => hk (hh.trans (hg ▸ rfl))) e (Or.inl ⟨hh, rfl⟩)
      exact he a ha
    · by_cases hj : j = i
      · subst hj
        rw [I.record_self, List.mem_append, List.mem_singleton] at hc
        obtain hc | hc := hc
        · exact he c hc
        · exact hk (by rw [(Sigma.mk.inj_iff.1 hc).1])
      · rw [I.record_of_ne hj] at hc
        exact he c hc

/-- With perfect recall, play meets the followers of `g` only after a visit to `g`. -/
theorem PerfectRecall.onlyBelow_followers {t : GameTree I} (ht : t.PerfectRecall i)
    (g : I.label i) : t.OnlyBelow g (t.followers g) := by
  refine onlyBelow_aux (e := []) (fun _ => List.not_mem_nil) fun k hk hkg e' he' => ?_
  obtain hk | ⟨e, a, he, ha⟩ := hk
  · exact (hkg hk).elim
  · exact ⟨a, ht k e e' he he' ▸ ha⟩

private theorem exists_mem_of_occurs_subtree {k : I.label i} {t : GameTree I} (x : t.Node i g)
    (hx : (t.subtree x).Occurs ⟨i, k⟩) (e : List (I.Move i)) :
    k = g ∨ ∃ e' a, t.Experience i k e e' ∧ (⟨g, a⟩ : I.Move i) ∈ e' := by
  induction t generalizing e with
  | terminal => exact x.elim
  | chance p next ih =>
    exact (ih _ x.2 hx e).imp_right fun ⟨e', a, h, ha⟩ => ⟨e', a, ⟨x.1, h⟩, ha⟩
  | decision j k' next ih =>
    obtain ⟨_, hk⟩ | x := x
    · cases hk
      obtain hx | ⟨a, ha⟩ := hx
      · exact Or.inl (eq_of_heq (Sigma.mk.inj_iff.1 hx).2)
      · obtain ⟨e', he'⟩ := exists_experience_of_occurs ha (I.record i g a e)
        refine Or.inr ⟨e', a, Or.inr ⟨a, he'⟩, he'.prefix.subset ?_⟩
        simp
    · exact (ih _ x.2 hx _).imp_right fun ⟨e', a, h, ha⟩ => ⟨e', a, Or.inr ⟨x.1, h⟩, ha⟩

/-- All information sets of the player in the tree at a node of `g` are followers of `g`. -/
theorem mem_followers_of_occurs_subtree {k : I.label i} {t : GameTree I} (x : t.Node i g)
    (hx : (t.subtree x).Occurs ⟨i, k⟩) : k ∈ t.followers g :=
  exists_mem_of_occurs_subtree x hx []

private theorem exists_experience_lt {k : I.label i} {t : GameTree I} {e e' : List (I.Move i)}
    (h : t.Experience i k e e') {a : I.action i g} (ha : (⟨g, a⟩ : I.Move i) ∈ e')
    (he : (⟨g, a⟩ : I.Move i) ∉ e) : ∃ e₁, t.Experience i g e e₁ ∧ e₁.length < e'.length := by
  induction t generalizing e with
  | terminal => exact h.elim
  | chance p next ih =>
    obtain ⟨c, hc⟩ := h
    obtain ⟨e₁, h₁, hl⟩ := ih c hc he
    exact ⟨e₁, ⟨c, h₁⟩, hl⟩
  | decision j k' next ih =>
    obtain ⟨-, rfl⟩ | ⟨c, hc⟩ := h
    · exact (he ha).elim
    by_cases hr : (⟨g, a⟩ : I.Move i) ∈ I.record i k' c e
    · by_cases hj : j = i
      · subst hj
        rw [I.record_self, List.mem_append, List.mem_singleton] at hr
        obtain rfl : g = k' := (Sigma.mk.inj_iff.1 (hr.resolve_left he)).1
        refine ⟨e, Or.inl ⟨rfl, rfl⟩, ?_⟩
        have := hc.prefix.length_le
        rw [I.record_self, List.length_append, List.length_singleton] at this
        exact this
      · rw [I.record_of_ne hj] at hr
        exact (he hr).elim
    · obtain ⟨e₁, h₁, hl⟩ := ih c hc hr
      exact ⟨e₁, Or.inr ⟨c, h₁⟩, hl⟩

/-- With perfect recall, the information sets of a player have a depth that is larger for the
followers of an information set. -/
theorem PerfectRecall.exists_depth {t : GameTree I} (ht : t.PerfectRecall i)
    (hocc : ∀ k, t.Occurs ⟨i, k⟩) :
    ∃ d : I.label i → ℕ, ∀ g, ∀ k ∈ t.followers g, k ≠ g → d g < d k := by
  choose r hr using fun k => exists_experience_of_occurs (hocc k) []
  refine ⟨fun k => (r k).length, fun g k hk hkg => ?_⟩
  obtain hk | ⟨e, a, he, ha⟩ := hk
  · exact (hkg hk).elim
  obtain ⟨e₁, h₁, hl⟩ := exists_experience_lt he ha List.not_mem_nil
  change (r g).length < (r k).length
  rwa [ht g _ _ (hr g) h₁, ht k _ _ (hr k) he]

/-! ### Complete plans -/

private theorem iConvexComb_pos {ι : Type*} (p : StdSimplex ℝ ι) {f : ι → ℝ} (hf : ∀ i, 0 ≤ f i)
    {i : ι} (hp : 0 < p.weights i) (hi : 0 < f i) : 0 < p.iConvexComb f := by
  classical
  refine (mul_pos hp hi).trans_le ((iConvexComb_ite p i (f i)).symm.trans_le ?_)
  refine iConvexComb_mono fun j _ => ?_
  split_ifs with hj
  · rw [hj]
  · exact hf j

private theorem visitSum_pos_of_experience {b : I.BehavioralProfile}
    (hb : ∀ i h a, 0 < (b i h).weights a) {s : I.Strategy i} {t : GameTree I}
    (hchance : t.HasFullChance) {e e' : List (I.Move i)} (he : t.Experience i g e e')
    (hs : s ∈ I.agreeing e') :
    0 < t.visitSum (Function.update b i (I.toBehavioral s)) i g fun _ => 1 := by
  have h₀ (t : GameTree I) :
      0 ≤ t.visitSum (Function.update b i (I.toBehavioral s)) i g fun _ => 1 :=
    visitSum_nonneg (fun _ => zero_le_one) t
  induction t generalizing e with
  | terminal => exact he.elim
  | chance p next ih =>
    obtain ⟨c, hc⟩ := he
    exact iConvexComb_pos p (fun c => h₀ _) (hchance c).1 (ih c (hchance c).2 hc)
  | decision j k next ih =>
    have hsum : 0 ≤ (Function.update b i (I.toBehavioral s) j k).iConvexComb fun a =>
        (next a).visitSum (Function.update b i (I.toBehavioral s)) i g fun _ => 1 :=
      (iConvexComb_const _ 0).symm.trans_le (iConvexComb_mono fun a _ => h₀ _)
    obtain ⟨hk, -⟩ | ⟨a, ha⟩ := he
    · simp only [visitSum, hk, ite_true]
      linarith
    · refine add_pos_of_nonneg_of_pos (by split_ifs <;> simp) ?_
      refine iConvexComb_pos _ (fun c => h₀ _) ?_ (ih a (hchance a) ha)
      by_cases hj : j = i
      · subst hj
        have hm : (⟨k, a⟩ : I.Move j) ∈ e' := ha.prefix.subset (by simp)
        have : s k = a := hs _ hm
        simp [InformationSets.toBehavioral, this]
      · rw [Function.update_of_ne hj]
        exact hb j k a

private theorem exists_experience_of_visitSum_ne {b : I.BehavioralProfile} {s : I.Strategy i}
    {t : GameTree I} {e : List (I.Move i)} (hs : s ∈ I.agreeing e)
    (h : t.visitSum (Function.update b i (I.toBehavioral s)) i g (fun _ => 1) ≠ 0) :
    ∃ e', t.Experience i g e e' ∧ s ∈ I.agreeing e' := by
  induction t generalizing e with
  | terminal => exact (h rfl).elim
  | chance p next ih =>
    by_contra! hno
    refine h ?_
    have hz (c) :
        (next c).visitSum (Function.update b i (I.toBehavioral s)) i g (fun _ => 1) = 0 := by
      by_contra hc
      obtain ⟨e', he', hs'⟩ := ih c hs hc
      exact hno e' ⟨c, he'⟩ hs'
    simp only [visitSum, hz, iConvexComb_const]
  | decision j k next ih =>
    by_contra! hno
    refine h ?_
    have hk : (⟨j, k⟩ : Σ j, I.label j) ≠ ⟨i, g⟩ := fun hk => hno e (Or.inl ⟨hk, rfl⟩) hs
    simp only [visitSum, hk, ite_false, zero_add]
    have hz (a) (ha : s ∈ I.agreeing (I.record i k a e)) :
        (next a).visitSum (Function.update b i (I.toBehavioral s)) i g (fun _ => 1) = 0 := by
      by_contra hc
      obtain ⟨e', he', hs'⟩ := ih a ha hc
      exact hno e' (Or.inr ⟨a, he'⟩) hs'
    by_cases hj : j = i
    · subst hj
      rw [Function.update_self, InformationSets.toBehavioral, iConvexComb_single]
      refine hz _ ?_
      rw [I.record_self, I.agreeing_append_singleton]
      exact ⟨hs, rfl⟩
    · have hz' (a) := hz a (by rwa [I.record_of_ne hj])
      simp only [hz', iConvexComb_const]

/-- A plan does not exclude an information set if and only if it is reached with a positive
probability, when the other players use all actions. -/
theorem mem_reaching_iff {b : I.BehavioralProfile} (hb : ∀ i h a, 0 < (b i h).weights a)
    {t : GameTree I} (hchance : t.HasFullChance) {s : I.Strategy i} :
    s ∈ t.reaching i g ↔
      0 < t.visitSum (Function.update b i (I.toBehavioral s)) i g fun _ => 1 :=
  ⟨fun ⟨_, he, hs⟩ => visitSum_pos_of_experience hb hchance he hs, fun h =>
    exists_experience_of_visitSum_ne (by simp) h.ne'⟩

private theorem exists_agreeing_of_experience {h : I.label i} {t : GameTree I}
    (hi : t.NoAbsentMindedness i) {e e' : List (I.Move i)} (he : t.Experience i h e e')
    (hno : ∀ x ∈ e, ¬ t.Occurs ⟨i, x.1⟩) {s : I.Strategy i} (hs : s ∈ I.agreeing e) :
    ∃ s' ∈ I.agreeing e', ∀ x ∈ e', x.1 ≠ h := by
  classical
  induction t generalizing e s with
  | terminal => exact he.elim
  | chance p next ih =>
    obtain ⟨c, hc⟩ := he
    exact ih c (hi c) hc (fun x hx hocc => hno x hx ⟨c, hocc⟩) hs
  | decision j k next ih =>
    obtain ⟨hk, rfl⟩ | ⟨a, ha⟩ := he
    · exact ⟨s, hs, fun x hx hxh => hno x hx (Or.inl (by rw [hxh, hk]))⟩
    by_cases hj : j = i
    · subst hj
      rw [I.record_self] at ha
      refine ih a (hi a).2 ha (s := Function.update s k a) (fun x hx => ?_) ?_
      · rw [List.mem_append, List.mem_singleton] at hx
        obtain hx | rfl := hx
        · exact fun hocc => hno x hx (Or.inr ⟨a, hocc⟩)
        · exact (hi a).1 rfl
      · rw [I.agreeing_append_singleton]
        refine ⟨fun x hx => ?_, Function.update_self _ _ _⟩
        have hxk : x.1 ≠ k := fun hxk => hno x hx (Or.inl (by rw [hxk]))
        rw [Function.update_of_ne hxk]
        exact hs x hx
    · rw [I.record_of_ne hj] at ha
      exact ih a (hi a).2 ha (fun x hx hocc => hno x hx (Or.inr ⟨a, hocc⟩)) hs

/-- For each action at an information set, some plan takes it and does not exclude the information
set. -/
theorem exists_mem_reaching {h : I.label i} {t : GameTree I} (hi : t.NoAbsentMindedness i)
    (hocc : t.Occurs ⟨i, h⟩) (a : I.action i h) : ∃ s ∈ t.reaching i h, s h = a := by
  classical
  obtain ⟨e, he⟩ := exists_experience_of_occurs hocc []
  obtain ⟨s, hs, hne⟩ := exists_agreeing_of_experience (s := fun _ => Classical.arbitrary _) hi he
    (fun _ hx => absurd hx List.not_mem_nil) (by simp)
  refine ⟨Function.update s h a, ⟨e, he, fun x hx => ?_⟩, Function.update_self _ _ _⟩
  rw [Function.update_of_ne (hne x hx)]
  exact hs x hx

/-- The payoff of a behavioral strategy is the average payoff of the complete plans that are drawn
from it before play. -/
theorem behavioralPayoff_eq_iConvexComb {t : GameTree I} (ht : t.NoAbsentMindedness i)
    (b : I.BehavioralProfile) (β : I.BehavioralStrategy i) :
    t.behavioralPayoff (Function.update b i β) i = (I.mixedOfBehavioral β).iConvexComb fun s =>
      t.behavioralPayoff (Function.update b i (I.toBehavioral s)) i := by
  simp only [behavioralPayoff_eq]
  rw [(realizationEquivalent_mixedOfBehavioral ht β).behavioralOutcome_update b]
  exact (iConvexComb_assoc _ _ _).symm

/-- At an information set, some complete plan is at least as good as a behavioral strategy. -/
theorem exists_visitSum_le_toBehavioral {t : GameTree I} (ht : t.NoAbsentMindedness i)
    (b : I.BehavioralProfile) (β : I.BehavioralStrategy i) (g : I.label i) :
    ∃ s : I.Strategy i, (t.visitSum b i g fun r => r.behavioralPayoff (Function.update b i β) i) ≤
      t.visitSum b i g fun r => r.behavioralPayoff (Function.update b i (I.toBehavioral s)) i := by
  let := Fintype.ofFinite (I.Strategy i)
  obtain ⟨s, -, hs⟩ := Finset.univ.exists_max_image (fun s : I.Strategy i =>
    t.visitSum b i g fun r => r.behavioralPayoff (Function.update b i (I.toBehavioral s)) i)
    Finset.univ_nonempty
  refine ⟨s, ?_⟩
  rw [visitSum_congr_node (F' := fun r => (I.mixedOfBehavioral β).iConvexComb fun s =>
    r.behavioralPayoff (Function.update b i (I.toBehavioral s)) i)
    fun x => behavioralPayoff_eq_iConvexComb (ht.subtree x) b β, visitSum_iConvexComb]
  exact (iConvexComb_mono fun s' _ => hs s' (Finset.mem_univ s')).trans_eq (iConvexComb_const _ _)

/-- The probability of a terminal history depends continuously on the behavioral strategy. -/
theorem continuous_realization (t : GameTree I) (z : t.Leaf) :
    Continuous fun β : I.BehavioralStrategy i => t.realization i β z := by
  induction t with
  | terminal => exact continuous_const
  | chance p next ih => exact ih _ _
  | decision j k next ih =>
    obtain ⟨a, z⟩ := z
    simp only [realization_decision]
    refine .mul ?_ (ih a z)
    by_cases hj : j = i
    · subst hj
      simp only [I.localWeight_self]
      exact (StdSimplex.continuous_weights_apply ℝ a).comp (continuous_apply k)
    · simp only [I.localWeight_of_ne hj]
      exact continuous_const

end GameTree

end

end GameTheoryLib
