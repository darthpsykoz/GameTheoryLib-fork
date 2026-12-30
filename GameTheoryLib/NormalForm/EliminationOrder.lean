module

public import GameTheoryLib.NormalForm.Dominance
public import Mathlib.Data.Set.Basic
public import Mathlib.Logic.Relation

import Mathlib.Basic.Finite.Sigma
import Mathlib.Data.Fintype.Lattice
import Mathlib.Data.Fintype.Card

/-!
# The order of elimination

Dominated actions can be removed in many ways: one at a time, or several of them together. For
strict dominance the order does not matter. If no action is left to remove, then the result is the
set of actions that survive when everybody removes all dominated actions in each round. For weak
dominance the order can matter, but no order creates new equilibria.

Players who take turns with best replies also reach the surviving actions. So they find the
equilibrium of a game that is solved by strict dominance.
-/

namespace GameTheoryLib.StrategicGame

@[expose] public section

/-- If a transitive relation without loops explains each removal, then it also explains it with an
element that stays. -/
private theorem exists_mem_of_removed {X : Type*} [Finite X] {A B : Set X} {r : X → X → Prop}
    [IsTrans _ r] [Std.Irrefl r] (h : ∀ a ∈ A, a ∉ B → ∃ b ∈ A, r b a) {a : X} (ha : a ∈ A) :
    ∃ b ∈ B, b = a ∨ r b a := by
  obtain ⟨b, ⟨hbA, hba⟩, hb⟩ := (Finite.wellFounded_of_trans_of_irrefl r).has_min
    {b | b ∈ A ∧ (b = a ∨ r b a)} ⟨a, ha, .inl rfl⟩
  refine ⟨b, by_contra fun hbB => ?_, hba⟩
  obtain ⟨c, hc, hcb⟩ := h b hbA hbB
  refine hb c ⟨hc, .inr ?_⟩ hcb
  rcases hba with rfl | hba
  exacts [hcb, _root_.trans hcb hba]

variable {N U : Type*} [DecidableEq N]

section Defs

variable [Preorder U] (G : StrategicGame N U) (D : ∀ i, Set (G.strategy i))

/-- Action `b` weakly dominates action `a` against all profiles of actions in `D`: it is never
worse, and it is better at least once.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Definition 4.12. -/
def WeaklyDominates (i : N) (b a : G.strategy i) : Prop :=
  (∀ σ : G.Profile, (∀ j, σ j ∈ D j) →
    G.payoff (deviate σ i a) i ≤ G.payoff (deviate σ i b) i) ∧
  ∃ σ : G.Profile, (∀ j, σ j ∈ D j) ∧ G.payoff (deviate σ i a) i < G.payoff (deviate σ i b) i

/-- One step of the elimination of strictly dominated actions. Some of the actions in `D` that are
strictly dominated by an action in `D` are removed. -/
def EliminatesStrictly (D E : ∀ i, Set (G.strategy i)) : Prop :=
  (∀ i, E i ⊆ D i) ∧ ∀ i, ∀ a ∈ D i, a ∉ E i → G.StrictlyDominated (fun j => (· ∈ D j)) i a

/-- One step of the elimination of weakly dominated actions. -/
def EliminatesWeakly (D E : ∀ i, Set (G.strategy i)) : Prop :=
  (∀ i, E i ⊆ D i) ∧ ∀ i, ∀ a ∈ D i, a ∉ E i → ∃ b ∈ D i, G.WeaklyDominates D i b a

/-- A result of the elimination of strictly dominated actions, in some order and after finitely many
steps. No action in `D` is strictly dominated any more. -/
def IsStrictEliminationResult (D : ∀ i, Set (G.strategy i)) : Prop :=
  Relation.ReflTransGen G.EliminatesStrictly (fun _ => Set.univ) D ∧
    ∀ i, ∀ a ∈ D i, ¬ G.StrictlyDominated (fun j => (· ∈ D j)) i a

/-- A result of the elimination of weakly dominated actions, in some order and after finitely many
steps. No action in `D` is weakly dominated any more. -/
def IsWeakEliminationResult (D : ∀ i, Set (G.strategy i)) : Prop :=
  Relation.ReflTransGen G.EliminatesWeakly (fun _ => Set.univ) D ∧
    ∀ i, ∀ a ∈ D i, ∀ b ∈ D i, ¬ G.WeaklyDominates D i b a

end Defs

variable [Preorder U] {G : StrategicGame N U} {D E : ∀ i, Set (G.strategy i)} {σ : G.Profile}

section Order

variable [∀ i, Finite (G.strategy i)]

/-- Every removed action is strictly dominated by an action that stays. -/
private theorem exists_strictly_better (hD : ∀ i, (D i).Nonempty)
    (h : G.EliminatesStrictly D E) {i : N} {a : G.strategy i} (ha : a ∈ D i) :
    ∃ b ∈ E i, b = a ∨ ∀ σ : G.Profile, (∀ j, σ j ∈ D j) →
      G.payoff (deviate σ i a) i < G.payoff (deviate σ i b) i := by
  let r (b a : G.strategy i) : Prop := ∀ σ : G.Profile, (∀ j, σ j ∈ D j) →
    G.payoff (deviate σ i a) i < G.payoff (deviate σ i b) i
  have : IsTrans _ r := ⟨fun _ _ _ h₁ h₂ σ hσ => (h₂ σ hσ).trans (h₁ σ hσ)⟩
  choose τ hτ using hD
  have : Std.Irrefl r := ⟨fun _ h => lt_irrefl _ (h τ hτ)⟩
  exact exists_mem_of_removed (r := r) (h.2 i) ha

/-- After any number of steps, some action is left for each player, and every action of the game is
still there or strictly worse than one that is. -/
private theorem exists_strictly_better_of_reflTransGen [∀ i, Nonempty (G.strategy i)]
    (h : Relation.ReflTransGen G.EliminatesStrictly (fun _ => Set.univ) D) (i : N)
    (a : G.strategy i) : ∃ b ∈ D i, b = a ∨ ∀ σ : G.Profile, (∀ j, σ j ∈ D j) →
      G.payoff (deviate σ i a) i < G.payoff (deviate σ i b) i := by
  induction h generalizing i with
  | refl => exact ⟨a, Set.mem_univ a, .inl rfl⟩
  | tail _ h ih =>
    obtain ⟨b, hb, hba⟩ := ih i a
    obtain ⟨c, hc, hcb⟩ := exists_strictly_better
      (fun i => let ⟨b, hb, _⟩ := ih i (Classical.arbitrary _); ⟨b, hb⟩) h hb
    refine ⟨c, hc, ?_⟩
    rcases hcb with rfl | hcb
    · exact hba.imp_right fun hba σ hσ => hba σ fun j => h.1 j (hσ j)
    · refine .inr fun σ hσ => ?_
      have hσ' := fun j => h.1 j (hσ j)
      rcases hba with rfl | hba
      exacts [hcb σ hσ', (hba σ hσ').trans (hcb σ hσ')]

omit [∀ i, Finite (G.strategy i)] in
/-- The rounds in `Survives` are one way to eliminate actions. -/
theorem reflTransGen_survives (G : StrategicGame N U) (n : ℕ) :
    Relation.ReflTransGen G.EliminatesStrictly (fun _ => Set.univ)
      fun i => {a | G.Survives n i a} := by
  induction n with
  | zero =>
    have : (fun i => {a | G.Survives 0 i a}) = fun i => (Set.univ : Set (G.strategy i)) :=
      funext fun i => Set.eq_univ_of_forall fun _ => trivial
    rw [this]
  | succ n ih =>
    refine ih.tail ⟨fun i a ha => ha.1, fun i a ha hna => ?_⟩
    exact not_not.1 fun h => hna ⟨ha, h⟩

/-- No order is faster than the simultaneous elimination in `Survives`. If some actions can be left
after finitely many steps, then they contain all actions that survive a certain number of rounds. -/
theorem exists_survives_subset [∀ i, Nonempty (G.strategy i)]
    (h : Relation.ReflTransGen G.EliminatesStrictly (fun _ => Set.univ) D) :
    ∃ n, ∀ i a, G.Survives n i a → a ∈ D i := by
  induction h with
  | refl => exact ⟨0, fun _ _ _ => Set.mem_univ _⟩
  | tail _ h ih =>
    obtain ⟨n, hn⟩ := ih
    refine ⟨n + 1, fun i a ha => by_contra fun hna => ha.2 ?_⟩
    obtain ⟨b, -, hba⟩ := h.2 i a (hn i a ha.1) hna
    have hba' (σ : G.Profile) (hσ : ∀ j, G.Survives n j (σ j)) := hba σ fun j => hn j _ (hσ j)
    -- If `b` is already gone, then a better action is left.
    obtain ⟨c, hc, hcb⟩ := exists_strictly_better_of_reflTransGen (G.reflTransGen_survives n) i b
    refine ⟨c, hc, fun σ hσ => ?_⟩
    rcases hcb with rfl | hcb
    exacts [hba' σ hσ, (hba' σ hσ).trans (hcb σ hσ)]

/-- **The order of elimination does not matter for strict dominance.** Every order that ends leads
to the actions that survive all rounds of simultaneous elimination.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Exercise 4.10. -/
theorem IsStrictEliminationResult.eq_survives [∀ i, Nonempty (G.strategy i)]
    (hD : G.IsStrictEliminationResult D) (i : N) : D i = {a | ∀ n, G.Survives n i a} := by
  obtain ⟨hD, hmax⟩ := hD
  refine Set.Subset.antisymm (fun a ha n => ?_) fun a ha =>
    let ⟨n, hn⟩ := exists_survives_subset hD
    hn i a (ha n)
  induction n generalizing i with
  | zero => trivial
  | succ n ih =>
    refine ⟨ih i a ha, fun ⟨b, _, hba⟩ => hmax i a ha ?_⟩
    obtain ⟨c, hc, hcb⟩ := exists_strictly_better_of_reflTransGen hD i b
    refine ⟨c, hc, fun σ hσ => ?_⟩
    have h := hba σ fun j => ih j _ (hσ j)
    rcases hcb with rfl | hcb
    exacts [h, h.trans (hcb σ hσ)]

/-- Any two orders of elimination have the same result.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Exercise 4.10. -/
theorem IsStrictEliminationResult.unique [∀ i, Nonempty (G.strategy i)]
    (hD : G.IsStrictEliminationResult D) (hE : G.IsStrictEliminationResult E) : D = E :=
  funext fun i => (hD.eq_survives i).trans (hE.eq_survives i).symm

/-- With finitely many players and actions, the simultaneous elimination ends. -/
theorem exists_forall_survives [Finite N] (G : StrategicGame N U)
    [∀ i, Finite (G.strategy i)] :
    ∃ n, ∀ i a, G.Survives n i a → ∀ m, G.Survives m i a := by
  classical
  have h (x : Σ i, G.strategy i) : ∃ n, G.Survives n x.1 x.2 → ∀ m, G.Survives m x.1 x.2 := by
    by_cases hx : ∀ m, G.Survives m x.1 x.2
    · exact ⟨0, fun _ => hx⟩
    · push Not at hx
      obtain ⟨n, hn⟩ := hx
      exact ⟨n, fun h => absurd h hn⟩
  choose f hf using h
  rcases isEmpty_or_nonempty (Σ i, G.strategy i) with he | he
  · exact ⟨0, fun i a => (he.false ⟨i, a⟩).elim⟩
  · obtain ⟨x, hx⟩ := Finite.exists_max f
    exact ⟨f x, fun i a ha => hf ⟨i, a⟩ (ha.mono (hx ⟨i, a⟩))⟩

/-- The elimination of strictly dominated actions has a result. -/
theorem isStrictEliminationResult_survives [Finite N] (G : StrategicGame N U)
    [∀ i, Finite (G.strategy i)] :
    G.IsStrictEliminationResult fun i => {a | ∀ n, G.Survives n i a} := by
  obtain ⟨n, hn⟩ := G.exists_forall_survives
  have h : (fun i => {a | ∀ n, G.Survives n i a}) = fun i => {a | G.Survives n i a} :=
    funext fun i => Set.Subset.antisymm (fun a ha => ha n) fun a ha => hn i a ha
  rw [h]
  exact ⟨G.reflTransGen_survives n, fun i a ha hdom => (hn i a ha (n + 1)).2 hdom⟩

/-- **Weak dominance creates no equilibria.** If `σ` is an equilibrium among the actions that are
left after the elimination of weakly dominated actions, then it is an equilibrium of the game.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Theorem 4.32 and Corollary 4.33. -/
theorem isNashEquilibrium_of_eliminatesWeakly
    (h : Relation.ReflTransGen G.EliminatesWeakly (fun _ => Set.univ) D) (hσ : ∀ i, σ i ∈ D i)
    (hN : ∀ i, ∀ a ∈ D i, G.payoff (deviate σ i a) i ≤ G.payoff σ i) : G.IsNashEquilibrium σ := by
  induction h with
  | refl => exact fun i a => hN i a (Set.mem_univ a)
  | @tail D E _ h ih =>
    refine ih (fun i => h.1 i (hσ i)) fun i a ha => ?_
    have : IsTrans _ (G.WeaklyDominates D i) := ⟨fun _ _ _ ⟨h₁, _⟩ ⟨h₂, τ, hτ, hlt⟩ =>
      ⟨fun σ hσ => (h₂ σ hσ).trans (h₁ σ hσ), τ, hτ, hlt.trans_le (h₁ τ hτ)⟩⟩
    have : Std.Irrefl (G.WeaklyDominates D i) := ⟨fun _ ⟨_, _, _, h⟩ => lt_irrefl _ h⟩
    obtain ⟨b, hb, hba⟩ := exists_mem_of_removed (r := G.WeaklyDominates D i) (h.2 i) ha
    rcases hba with rfl | hba
    exacts [hN i b hb, (hba.1 σ fun j => h.1 j (hσ j)).trans (hN i b hb)]

end Order

section Paths

variable {p : ℕ → G.Profile} {mover : ℕ → N} {T : ℕ → ℕ}

/-- Players take turns and choose best replies. If everybody has a turn between the times `T n` and
`T (n + 1)`, then all actions after `T n` survive `n` rounds of elimination. -/
theorem survives_of_bestReplyPath
    (hbest : ∀ t, G.IsBestResponse (p t) (mover t) (p (t + 1) (mover t)))
    (hstay : ∀ t, ∀ j ≠ mover t, p (t + 1) j = p t j)
    (hturn : ∀ n i, ∃ t, T n ≤ t ∧ t < T (n + 1) ∧ mover t = i) (n : ℕ) :
    ∀ t, T n ≤ t → ∀ i, G.Survives n i (p t i) := by
  induction n with
  | zero => exact fun _ _ _ => trivial
  | succ n ih =>
    -- After a turn, the player only uses actions that survive one more round.
    have key (i : N) (s : ℕ) (hs : T n ≤ s) (hi : mover s = i) (t : ℕ) (ht : s + 1 ≤ t) :
        G.Survives (n + 1) i (p t i) := by
      induction t, ht using Nat.le_induction with
      | base => exact hi ▸ bestReply_survives_succ (ih s hs) (hbest s)
      | succ t ht iht =>
        by_cases h : i = mover t
        · subst h
          exact bestReply_survives_succ (ih t (by omega)) (hbest t)
        · rw [hstay t i h]
          exact iht
    intro t ht i
    obtain ⟨s, hs, hsT, hi⟩ := hturn n i
    exact key i s hs hi t (by omega)

/-- **Best replies find the equilibrium of a game that is solved by strict dominance.** If players
take turns with best replies, and nobody waits forever, then they reach the equilibrium after
finitely many steps and stay there. -/
theorem IsDominanceSolvable.exists_forall_eq_of_bestReplyPath [Finite N]
    [∀ i, Finite (G.strategy i)] (hG : G.IsDominanceSolvable)
    (hbest : ∀ t, G.IsBestResponse (p t) (mover t) (p (t + 1) (mover t)))
    (hstay : ∀ t, ∀ j ≠ mover t, p (t + 1) j = p t j)
    (hturn : ∀ s i, ∃ t, s ≤ t ∧ mover t = i) :
    ∃ σ, G.IsNashEquilibrium σ ∧ ∃ t₀, ∀ t, t₀ ≤ t → p t = σ := by
  obtain ⟨n, hn⟩ := G.exists_forall_survives
  -- After each time, there is a later time at which everybody had a turn.
  have hnext (s : ℕ) : ∃ s', ∀ i, ∃ t, s ≤ t ∧ t < s' ∧ mover t = i := by
    choose f hf hfm using hturn s
    rcases isEmpty_or_nonempty N with hN | hN
    · exact ⟨0, fun i => hN.elim i⟩
    · obtain ⟨j, hj⟩ := Finite.exists_max f
      exact ⟨f j + 1, fun i => ⟨f i, hf i, Nat.lt_succ_of_le (hj i), hfm i⟩⟩
  choose g hg using hnext
  have hsurv := survives_of_bestReplyPath (T := fun n => g^[n] 0) hbest hstay fun n i => by
    simpa only [Function.iterate_succ_apply'] using hg (g^[n] 0) i
  obtain ⟨σ, hσ, huniq⟩ := hG
  have heq (t : ℕ) (ht : g^[n] 0 ≤ t) : p t = σ :=
    huniq _ fun i => hn i _ (hsurv n t ht i)
  refine ⟨σ, isNashEquilibrium_iff_isBestResponse.2 fun i => ?_, _, heq⟩
  obtain ⟨t, ht, rfl⟩ := hturn (g^[n] 0) i
  have h := hbest t
  rwa [heq t ht, heq (t + 1) (by omega)] at h

end Paths

end

end GameTheoryLib.StrategicGame
