module

public import GameTheoryLib.NormalForm.Implementation

/-!
# Rules in several steps that lead to a goal

This continues `GameTheoryLib.NormalForm.Implementation`. A planner writes the rules of a game and
does not know the payoffs of the players. Here the players do not move at the same time. The rules
ask one player after another, and all earlier answers are public. The planner succeeds if, for all
possible payoffs, the outcomes of the subgame-perfect equilibria are exactly the good outcomes.

- In each step, a player looks ahead and chooses the best result. The outcomes that we find in this
  way are the outcomes of the subgame-perfect equilibria.
- Such rules can lead to goals that are not monotonic. But they need a chain of outcomes: from the
  good outcome to an outcome that some player likes less than before, compared to another one.
-/

namespace GameTheoryLib

@[expose] public section

universe u v w x

/-- Rules that ask one player after another. The set of possible answers can be infinite, but all
paths are finite. -/
inductive SequentialRules (N : Type u) (A : Type v) : Type (max u v (w + 1)) where
  /-- The game ends with this outcome. -/
  | result (a : A) : SequentialRules N A
  /-- Player `i` gives an answer, and then the game continues. -/
  | ask (i : N) (M : Type w) (next : M → SequentialRules N A) : SequentialRules N A

namespace SequentialRules

variable {N : Type u} {A : Type v} {U : Type x} {Θ : Type*}

/-- The outcome `a` is the result of looking ahead. For each answer there is a result `r m` of the
rest of the game, and the player chooses an answer with the best one. Player `i` values the outcome
`b` at `v i b`. -/
def IsResult [LE U] (v : N → A → U) : SequentialRules.{u, v, w} N A → A → Prop
  | .result b, a => a = b
  | .ask i M next, a => ∃ r : M → A, (∀ m, (next m).IsResult v (r m)) ∧
      ∃ m₀, (∀ m, v i (r m) ≤ v i (r m₀)) ∧ a = r m₀

/-- The rules implement the goal `F` if, in every state, the results of looking ahead are exactly
the good outcomes. By `isResult_iff`, these are the outcomes of the subgame-perfect equilibria.

Reference: Palfrey, *Implementation Theory*, in *Handbook of Game Theory* 3 (2002), §2.2.1 and
§2.2.4. -/
def Implements [LE U] (t : SequentialRules.{u, v, w} N A) (v : Θ → N → A → U) (F : Θ → Set A) :
    Prop := ∀ θ a, a ∈ F θ ↔ t.IsResult (v θ) a

/-- A plan gives an answer for each situation in which a player can be asked. -/
def Plan : SequentialRules.{u, v, w} N A → Type w
  | .result _ => PUnit
  | .ask _ M next => M × ((m : M) → (next m).Plan)

/-- The outcome if all players follow the plan. -/
def outcome : (t : SequentialRules.{u, v, w} N A) → t.Plan → A
  | .result a, _ => a
  | .ask _ _ next, p => (next p.1).outcome (p.2 p.1)

/-- The plans `p` and `q` are only different in the answers of player `i`. -/
def IsDeviation (i : N) : (t : SequentialRules.{u, v, w} N A) → t.Plan → t.Plan → Prop
  | .result _, _, _ => True
  | .ask j _ next, p, q => (j = i ∨ q.1 = p.1) ∧ ∀ m, (next m).IsDeviation i (p.2 m) (q.2 m)

/-- No player gains by another plan for the own answers. -/
def IsNashEquilibrium [LE U] (v : N → A → U) (t : SequentialRules.{u, v, w} N A) (p : t.Plan) :
    Prop := ∀ i q, t.IsDeviation i p q → v i (t.outcome q) ≤ v i (t.outcome p)

/-- The plan is a Nash equilibrium in each situation, also in those that are not reached. -/
def IsSubgamePerfect [LE U] (v : N → A → U) : (t : SequentialRules.{u, v, w} N A) → t.Plan → Prop
  | .result _, _ => True
  | .ask i M next, p =>
      (SequentialRules.ask i M next).IsNashEquilibrium v p ∧
        ∀ m, (next m).IsSubgamePerfect v (p.2 m)

theorem isDeviation_self (i : N) (t : SequentialRules.{u, v, w} N A) (p : t.Plan) :
    t.IsDeviation i p p := by
  induction t with
  | result => trivial
  | ask j M next ih => exact ⟨Or.inr rfl, fun m => ih m (p.2 m)⟩

theorem IsSubgamePerfect.isNashEquilibrium [Preorder U] {v : N → A → U}
    {t : SequentialRules.{u, v, w} N A} {p : t.Plan} (h : t.IsSubgamePerfect v p) :
    t.IsNashEquilibrium v p := by
  cases t with
  | result => exact fun _ _ _ => le_rfl
  | ask => exact h.1

/-- **Looking ahead gives the subgame-perfect equilibria.** An outcome is a result of looking ahead
if and only if it is the outcome of a subgame-perfect equilibrium.

Reference: Palfrey, *Implementation Theory*, in *Handbook of Game Theory* 3 (2002), §2.2.4. -/
theorem isResult_iff [Preorder U] {v : N → A → U} {t : SequentialRules.{u, v, w} N A} {a : A} :
    t.IsResult v a ↔ ∃ p, t.IsSubgamePerfect v p ∧ t.outcome p = a := by
  induction t generalizing a with
  | result b => exact ⟨fun h => ⟨⟨⟩, trivial, h.symm⟩, fun ⟨_, _, h⟩ => h.symm⟩
  | ask i M next ih =>
    constructor
    · rintro ⟨r, hr, m₀, hbest, rfl⟩
      choose p hp hout using fun m => (ih m).1 (hr m)
      refine ⟨(m₀, p), ⟨fun j q hq => ?_, hp⟩, hout m₀⟩
      change v j ((next q.1).outcome (q.2 q.1)) ≤ v j ((next m₀).outcome (p m₀))
      have h1 := (hp q.1).isNashEquilibrium j (q.2 q.1) (hq.2 q.1)
      rcases hq.1 with rfl | hq'
      · rw [hout] at h1 ⊢
        exact h1.trans (hbest q.1)
      · have hq' : q.1 = m₀ := hq'
        rw [hq'] at h1 ⊢
        exact h1
    · rintro ⟨p, ⟨hn, hp⟩, rfl⟩
      refine ⟨fun m => (next m).outcome (p.2 m), fun m => (ih m).2 ⟨_, hp m, rfl⟩, p.1,
        fun m => ?_, rfl⟩
      exact hn i (m, p.2) ⟨Or.inl rfl, fun m' => isDeviation_self i _ _⟩

/-- There is a chain of outcomes from `a` to a change of the preferences between the states `θ` and
`θ'`. In each step, some player likes the next outcome at most as much in the state `θ`. In the last
step, this player likes the next outcome better in the state `θ'`.

Reference: Palfrey, *Implementation Theory*, in *Handbook of Game Theory* 3 (2002), Definition 10,
conditions (i) and (ii) (Moore and Repullo). -/
inductive HasIndirectSwitch [LE U] [LT U] (v : Θ → N → A → U) (θ θ' : Θ) : A → Prop
  /-- Player `i` changes the order of `a` and `b`. -/
  | switch {a b : A} (i : N) (h : v θ i b ≤ v θ i a) (h' : v θ' i a < v θ' i b) :
      HasIndirectSwitch v θ θ' a
  /-- Player `i` likes `b` at most as much as `a`, and the chain continues from `b`. -/
  | step {a b : A} (i : N) (h : v θ i b ≤ v θ i a) (hb : HasIndirectSwitch v θ θ' b) :
      HasIndirectSwitch v θ θ' a

/-- A result in the state `θ` is also a result in the state `θ'`, if there is no such chain. -/
theorem IsResult.isResult_or_hasIndirectSwitch [LinearOrder U] {v : Θ → N → A → U} {θ θ' : Θ}
    {t : SequentialRules.{u, v, w} N A} {a : A} (h : t.IsResult (v θ) a) :
    t.IsResult (v θ') a ∨ HasIndirectSwitch v θ θ' a := by
  induction t generalizing a with
  | result b => exact Or.inl h
  | ask i M next ih =>
    obtain ⟨r, hr, m₀, hbest, rfl⟩ := h
    by_cases hall : ∀ m, (next m).IsResult (v θ') (r m)
    · by_cases hbest' : ∀ m, v θ' i (r m) ≤ v θ' i (r m₀)
      · exact Or.inl ⟨r, hall, m₀, hbest', rfl⟩
      · push Not at hbest'
        obtain ⟨m, hm⟩ := hbest'
        exact Or.inr (.switch i (hbest m) hm)
    · push Not at hall
      obtain ⟨m, hm⟩ := hall
      exact Or.inr (.step i (hbest m) ((ih m (hr m)).resolve_left hm))

/-- **A condition for goals that rules in several steps can reach.** If an outcome is good in one
state and not in another one, then a chain leads from it to a change of the preferences. Maskin's
condition asks for a chain with only one step.

Reference: Palfrey, *Implementation Theory*, in *Handbook of Game Theory* 3 (2002), Theorem 11, for
rules in which only one player moves at a time. -/
theorem Implements.hasIndirectSwitch [LinearOrder U] {t : SequentialRules.{u, v, w} N A}
    {v : Θ → N → A → U} {F : Θ → Set A} (h : t.Implements v F) {θ θ' : Θ} {a : A} (ha : a ∈ F θ)
    (ha' : a ∉ F θ') : HasIndirectSwitch v θ θ' a :=
  ((h θ a).1 ha).isResult_or_hasIndirectSwitch.resolve_left fun h' => ha' ((h θ' a).2 h')

/-- A goal is monotonic if and only if one step is always enough. -/
theorem isMaskinMonotonic_iff [LinearOrder U] {v : Θ → N → A → U} {F : Θ → Set A} :
    IsMaskinMonotonic v F ↔ ∀ θ θ' a, a ∈ F θ → a ∉ F θ' →
      ∃ i b, v θ i b ≤ v θ i a ∧ v θ' i a < v θ' i b := by
  refine forall₃_congr fun θ θ' a => forall_congr' fun _ => ?_
  rw [← not_imp_not]
  push Not
  rfl

end SequentialRules

end

end GameTheoryLib
