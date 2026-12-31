module

public import GameTheoryLib.Coalitional.Agenda
public import GameTheoryLib.Coalitional.VotingGame
public import GameTheoryLib.NormalForm.Basic

/-!
# Voters who look ahead

The voters of a group decide between several options with an agenda. They go through the tree of
votes from the top. In each vote, they choose the left or the right part, and the other part is
gone. The right part is chosen if its voters are a winning coalition.

Voters who look ahead know who will win each part. In each vote, they choose the part with the
better winner. Then the result is the winner of the agenda in the sense of the file `Agenda`, where
the votes start at the bottom of the tree. No voter can get a better result with another plan. This
is also true for each part of the agenda, so also after a surprise.
-/

namespace GameTheoryLib

public section

variable {N A K U : Type*}

namespace Agenda

/-- A voter's plan for an agenda says for each vote if the voter chooses the right part. -/
@[expose]
def Plan : Agenda A → Type
  | leaf _ => Unit
  | node l r => Bool × l.Plan × r.Plan

variable [Zero K] [One K] [Fintype N]

open Classical in
/-- The result of the votes if voter `i` follows the plan `p i`. The right part is chosen if its
voters are a winning coalition.

Reference: Moulin, *Social Choice*, in *Handbook of Game Theory* 2 (1994), §3.2. -/
@[expose]
noncomputable def result (G : CoalitionalGame N K) : (T : Agenda A) → (N → T.Plan) → A
  | leaf a, _ => a
  | node l r, p => if G.worth {i | (p i).1} = 1 then r.result G fun i => (p i).2.2
      else l.result G fun i => (p i).2.1

open Classical in
/-- The plan of a voter who looks ahead. In each vote, choose the right part if its winner is better
than the winner of the left part.

Reference: Moulin, *Social Choice*, in *Handbook of Game Theory* 2 (1994), §3.2. -/
@[expose]
noncomputable def lookAhead [LT U] (G : CoalitionalGame N K) (u : N → A → U) (i : N) :
    (T : Agenda A) → T.Plan
  | leaf _ => ()
  | node l r => (decide (u i (l.winner (G.Defeats u)) < u i (r.winner (G.Defeats u))),
      l.lookAhead G u i, r.lookAhead G u i)

/-- The votes for an agenda as a game. The strategies are the plans, and voter `i` values the result
`a` at `u i a`. -/
@[expose]
noncomputable def game (G : CoalitionalGame N K) (u : N → A → U) (T : Agenda A) :
    StrategicGame N U where
  strategy _ := T.Plan
  payoff p i := u i (T.result G p)

variable {G : CoalitionalGame N K} {u : N → A → U}

/-- In a voting game, option `a` defeats option `b` if and only if all voters who like `a` better
are a winning coalition. -/
theorem _root_.GameTheoryLib.CoalitionalGame.IsVotingGame.defeats_iff [Preorder U]
    [DecidableLT U] (hG : G.IsVotingGame) {a b : A} :
    G.Defeats u a b ↔ G.worth {i | u i b < u i a} = 1 :=
  ⟨fun ⟨_, hS, h⟩ => hG.worth_eq_one_of_subset (fun i hi => by simpa using h i hi) hS,
    fun h => ⟨_, h, fun i hi => by simpa using hi⟩⟩

/-- **The result.** If all voters look ahead, then the result is the winner of the agenda.

Reference: Moulin, *Social Choice*, in *Handbook of Game Theory* 2 (1994), Theorem 5, for votes with
two sides. -/
theorem result_lookAhead [Preorder U] (hG : G.IsVotingGame) (T : Agenda A) :
    T.result G (fun i => T.lookAhead G u i) = T.winner (G.Defeats u) := by
  classical
  induction T with
  | leaf a => rfl
  | node l r hl hr =>
    simp only [result, lookAhead, hl, hr, winner, decide_eq_true_eq, hG.defeats_iff]

/-- If all other voters look ahead, then voter `i` cannot get a better result with another plan. -/
theorem le_result_lookAhead [LinearOrder U] [DecidableEq N] (hG : G.IsVotingGame)
    (T : Agenda A) (i : N) (q : T.Plan) :
    u i (T.result G (Function.update (fun j => T.lookAhead G u j) i q)) ≤
      u i (T.winner (G.Defeats u)) := by
  classical
  induction T with
  | leaf a => exact le_rfl
  | node l r hl hr =>
    obtain ⟨b, ql, qr⟩ := q
    have hl := hl ql
    have hr := hr qr
    set p := Function.update (fun j => (node l r).lookAhead G u j) i (b, ql, qr)
    have hself : p i = (b, ql, qr) := Function.update_self ..
    have hne (j : N) (hj : j ≠ i) : p j = (node l r).lookAhead G u j := Function.update_of_ne hj ..
    have h₁ : (fun j => (p j).2.1) = Function.update (fun j => l.lookAhead G u j) i ql := by
      funext j
      by_cases hj : j = i
      · subst hj
        rw [Function.update_self]
        exact congrArg (fun x : Bool × l.Plan × r.Plan => x.2.1) hself
      · rw [Function.update_of_ne hj]
        exact congrArg (fun x : Bool × l.Plan × r.Plan => x.2.1) (hne j hj)
    have h₂ : (fun j => (p j).2.2) = Function.update (fun j => r.lookAhead G u j) i qr := by
      funext j
      by_cases hj : j = i
      · subst hj
        rw [Function.update_self]
        exact congrArg (fun x : Bool × l.Plan × r.Plan => x.2.2) hself
      · rw [Function.update_of_ne hj]
        exact congrArg (fun x : Bool × l.Plan × r.Plan => x.2.2) (hne j hj)
    rw [result, winner, h₁, h₂]
    have hother (j : N) (hj : j ≠ i) : (p j).1 = true ↔
        u j (l.winner (G.Defeats u)) < u j (r.winner (G.Defeats u)) := by
      rw [hne j hj]
      exact @decide_eq_true_iff _ (Classical.propDecidable _)
    simp only [hG.defeats_iff]
    split_ifs with hS hW hW
    · exact hr
    · -- The voter helps the right part to win, so this part is not better for the voter.
      refine hr.trans (le_of_not_gt fun hlt => hW ?_)
      refine hG.worth_eq_one_of_subset (fun j hj => ?_) hS
      rw [Finset.mem_filter_univ] at hj ⊢
      by_cases hji : j = i
      · exact hji ▸ hlt
      · exact (hother j hji).1 hj
    · -- The voter is missing for the right part, so this part is not worse without the voter.
      refine hl.trans (le_of_not_gt fun hlt => hS ?_)
      refine hG.worth_eq_one_of_subset (fun j hj => ?_) hW
      rw [Finset.mem_filter_univ] at hj ⊢
      have hji : j ≠ i := fun h => lt_asymm hlt (h ▸ hj)
      exact (hother j hji).2 hj
    · exact hl

/-- **To look ahead is an equilibrium.** This is true for each agenda, so also for each part that
the voters can reach. A part of the plan `lookAhead` is again the plan `lookAhead` for this part.

Reference: Moulin, *Social Choice*, in *Handbook of Game Theory* 2 (1994), Theorem 5, for votes with
two sides. -/
theorem isNashEquilibrium_lookAhead [LinearOrder U] [DecidableEq N] (hG : G.IsVotingGame)
    (T : Agenda A) : (T.game G u).IsNashEquilibrium fun i => T.lookAhead G u i := fun i q =>
  (le_result_lookAhead hG T i q).trans_eq (congrArg (u i) (result_lookAhead hG T).symm)

end Agenda

end

end GameTheoryLib
