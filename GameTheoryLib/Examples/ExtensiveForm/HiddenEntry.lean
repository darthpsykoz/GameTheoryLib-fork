module

public import GameTheoryLib.ExtensiveForm.AgentForm
public import GameTheoryLib.NormalForm.TwoPlayer

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# An empty threat that subgames do not reveal

A firm can enter a market on a small or on a large scale, or stay out. The incumbent sees the entry,
but not its scale, and either accommodates or fights. Fighting is worse for the incumbent in both
cases. If the incumbent threatens to fight, then the other firm stays out.

The entry does not start a subgame, because the incumbent does not know the scale. So staying out
and the threat are a subgame-perfect equilibrium. But with any belief about the scale, the incumbent
prefers to accommodate. So the incumbent never fights in a sequential equilibrium.
-/

open Convexity

namespace GameTheoryLib.Examples.HiddenEntry

@[expose] public section

open ExtensiveGame MathlibExtras TwoPlayer

/-- The choices of the entrant. -/
inductive Entry where
  | out | small | large
  deriving DecidableEq, Inhabited

/-- The choices of the incumbent after an entry. -/
inductive Reply where
  | accommodate | fight
  deriving DecidableEq, Inhabited

instance : Fintype Entry where
  elems := {.out, .small, .large}
  complete e := by cases e <;> simp

instance : Fintype Reply where
  elems := {.accommodate, .fight}
  complete r := by cases r <;> simp

/-- Each player has one information set. -/
def info : InformationSets TwoPlayer where
  label _ := Unit
  action i _ := TwoPlayerGame.action Entry Reply i
  finiteAction := by
    intro i h
    cases i
    · exact inferInstanceAs (Finite Entry)
    · exact inferInstanceAs (Finite Reply)
  nonemptyAction := by
    intro i h
    cases i
    · exact inferInstanceAs (Nonempty Entry)
    · exact inferInstanceAs (Nonempty Reply)

/-- The payoffs of the entrant and the incumbent. -/
noncomputable def pay (u v : ℝ) : TwoPlayer → ℝ
  | .row => u
  | .col => v

/-- The incumbent moves after an entry. Here `u` and `v` are the payoffs without a fight. -/
noncomputable def afterEntry (u v : ℝ) : GameTree info :=
  .decision col () fun r =>
    match (r : Reply) with
    | .accommodate => .terminal (pay u v)
    | .fight => .terminal (pay (-1) (-1))

/-- Without an entry, the incumbent gets two units. -/
noncomputable def game : ExtensiveGame TwoPlayer where
  info := info
  tree := .decision row () fun e =>
    match (e : Entry) with
    | .out => .terminal (pay 0 2)
    | .small => afterEntry 1 1
    | .large => afterEntry 2 0
  occurs := by
    intro i h
    cases i
    · exact Or.inl rfl
    · exact Or.inr ⟨Entry.small, Or.inl rfl⟩

/-- The entrant stays out, and the incumbent would fight. -/
def deterrence : game.Profile
  | .row => fun _ => Entry.out
  | .col => fun _ => Reply.fight

private theorem isNashEquilibrium_terminal (u : TwoPlayer → ℝ) (s : info.Profile) :
    (GameTree.terminal u : GameTree info).IsNashEquilibrium s := fun _ _ => le_rfl

private theorem isNashEquilibrium_deterrence : game.tree.IsNashEquilibrium deterrence := by
  intro i d
  cases i with
  | row =>
    change (match (d () : Entry) with
      | .out => (GameTree.terminal (pay 0 2) : GameTree info)
      | .small => afterEntry 1 1
      | .large => afterEntry 2 0).expectedPayoff _ row ≤ (0 : ℝ)
    cases (d () : Entry)
    · exact le_rfl
    · change (-1 : ℝ) ≤ 0
      norm_num
    · change (-1 : ℝ) ≤ 0
      norm_num
  | col => exact le_rfl

/-- After an entry, no subgame contains the move of the incumbent. -/
private theorem eq_terminal_of_path {u v : ℝ} {r : GameTree info}
    (p : GameTree.Path (afterEntry u v) r) (h : ¬ r.Occurs ⟨col, ()⟩) :
    ∃ w, r = .terminal w := by
  cases p with
  | root => exact absurd (Or.inl rfl) h
  | decision a p =>
    cases (a : Reply)
    · cases p
      exact ⟨_, rfl⟩
    · cases p
      exact ⟨_, rfl⟩

/-- Staying out and the threat are a subgame-perfect equilibrium. -/
theorem isSubgamePerfect_deterrence : game.IsSubgamePerfect deterrence := by
  intro r p hp
  cases p with
  | root => exact isNashEquilibrium_deterrence
  | decision a p =>
    obtain ⟨-, -, hiso⟩ := hp
    have hsmall : (afterEntry 1 1).Occurs ⟨col, ()⟩ := Or.inl rfl
    have hlarge : (afterEntry 2 0).Occurs ⟨col, ()⟩ := Or.inl rfl
    have h : ¬ r.Occurs ⟨col, ()⟩ := fun h => by
      have h₁ : Entry.small = a := hiso h (b := Entry.small) hsmall
      have h₂ : Entry.large = a := hiso h (b := Entry.large) hlarge
      exact absurd (h₁.trans h₂.symm) (by decide)
    obtain ⟨w, rfl⟩ : ∃ w, r = .terminal w := by
      cases (a : Entry)
      · cases p
        exact ⟨_, rfl⟩
      · exact eq_terminal_of_path p h
      · exact eq_terminal_of_path p h
    exact isNashEquilibrium_terminal w _

theorem perfectRecall (i : TwoPlayer) : game.PerfectRecall i := by
  have h {k : game.info.label i} {e : List (info.Move i)}
      (he : game.tree.Experience i k [] e) : e = [] := by
    obtain ⟨-, rfl⟩ | ⟨a, ha⟩ := he
    · rfl
    · cases i with
      | row =>
        exfalso
        cases (a : Entry)
        · exact ha
        all_goals
          obtain ⟨h, -⟩ | ⟨r, hr⟩ := ha
          · cases h
          · cases (r : Reply) <;> exact hr
      | col =>
        cases (a : Entry)
        · exact ha.elim
        all_goals
          obtain ⟨-, rfl⟩ | ⟨r, hr⟩ := ha
          · rfl
          · cases (r : Reply) <;> exact hr.elim
  exact fun k e₁ e₂ h₁ h₂ => (h h₁).trans (h h₂).symm

theorem hasFullChance : game.tree.HasFullChance := by
  intro e
  cases (e : Entry)
  · trivial
  all_goals
    intro r
    cases (r : Reply) <;> trivial

private theorem iConvexComb_reply (q : StdSimplex ℝ Reply) (f : Reply → ℝ) :
    q.iConvexComb f = q.weights .accommodate * f .accommodate + q.weights .fight * f .fight := by
  rw [iConvexComb_eq_univ_sum]
  exact Finset.sum_pair (by decide)

/-- The mixed reply of the incumbent. -/
noncomputable def reply (b : game.BehavioralProfile) : StdSimplex ℝ Reply := b col ()

/-- The probability that the incumbent fights after an entry. -/
noncomputable def threat (b : game.BehavioralProfile) : ℝ := (reply b).weights .fight

private theorem afterEntry_payoff (u v : ℝ) (b : game.BehavioralProfile) :
    (afterEntry u v).behavioralPayoff b col = v - (v + 1) * threat b := by
  have hsum := iConvexComb_reply (reply b) fun _ => 1
  rw [iConvexComb_const] at hsum
  have hpay : (afterEntry u v).behavioralPayoff b col =
      (reply b).weights .accommodate * v +
        (reply b).weights .fight * (-1) :=
    iConvexComb_reply _ _
  rw [hpay, threat]
  linear_combination -v * hsum

/-- **The incumbent never fights in a sequential equilibrium.** -/
theorem threat_eq_zero {b : game.BehavioralProfile} {μ : game.BeliefSystem}
    (h : IsSequentialEquilibrium b μ) : threat b = 0 := by
  have hb : 0 ≤ threat b := (reply b).weights_nonneg _
  let β : game.BehavioralStrategy col := fun _ => StdSimplex.single (R := ℝ) Reply.accommodate
  have hβ : threat (Function.update b col β) = 0 := by
    rw [threat, reply, Function.update_self]
    exact Finsupp.single_eq_of_ne (by decide)
  -- At both nodes, fighting is worse by at least one unit.
  have hnode (x : game.tree.Node col ()) : (game.tree.subtree x).behavioralPayoff b col ≤
      (game.tree.subtree x).behavioralPayoff (Function.update b col β) col + -threat b := by
    obtain ⟨-, hx⟩ | ⟨a, x⟩ := x
    · cases hx
    · cases (a : Entry)
      · exact x.elim
      all_goals
        obtain _ | ⟨r, x⟩ := x
        · change (afterEntry _ _).behavioralPayoff b col ≤
            (afterEntry _ _).behavioralPayoff (Function.update b col β) col + _
          rw [afterEntry_payoff, afterEntry_payoff, hβ]
          linarith
        · cases (r : Reply) <;> exact x.elim
  have := (h.2 col () β).trans (iConvexComb_le_add (μ col ()) fun x _ => hnode x)
  exact le_antisymm (by simpa [BeliefSystem.average] using this) hb

/-- A sequential equilibrium exists, and the threat is not a part of it. -/
theorem exists_isSequentialEquilibrium :
    ∃ (b : game.BehavioralProfile) (μ : game.BeliefSystem), IsSequentialEquilibrium b μ ∧
      threat b = 0 :=
  let ⟨b, μ, h⟩ := ExtensiveGame.exists_isSequentialEquilibrium perfectRecall hasFullChance
  ⟨b, μ, h, threat_eq_zero h⟩

end

end GameTheoryLib.Examples.HiddenEntry
