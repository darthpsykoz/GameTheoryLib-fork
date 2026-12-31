module

public import GameTheoryLib.ExtensiveForm.SequentialSubgame
public import GameTheoryLib.NormalForm.TwoPlayer

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# A sequential equilibrium that is not perfect

Two players can each press a button. They get one unit each if both buttons are pressed, and nothing
otherwise. The second player does not see what the first one did.

Not pressing is part of a sequential equilibrium: if the other player does not press the button,
then one's own choice does not matter. The definition only looks at the limit of the mistakes. But
for each small probability of a mistake by the other player, it is better to press. So not pressing
is not part of a perfect equilibrium.
-/

open Convexity

namespace GameTheoryLib.Examples.TwoButtons

@[expose] public section

open ExtensiveGame MathlibExtras TwoPlayer

/-- Each player has one information set and presses the button (`true`) or not (`false`). -/
def info : InformationSets TwoPlayer where
  label _ := Unit
  action _ _ := Bool

/-- What each player gets if the first player does `a` and the second one `c`. -/
def pay (a c : Bool) : ℝ := bif a && c then 1 else 0

/-- The game tree. The second player moves at one information set with two nodes.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed., 2020), Example 7.59. -/
noncomputable def game : ExtensiveGame TwoPlayer where
  info := info
  tree := .decision row () fun a => .decision col () fun c =>
    .terminal fun _ => pay a c
  occurs := by
    intro i h
    cases i
    · exact Or.inl rfl
    · exact Or.inr ⟨true, Or.inl rfl⟩

instance (i : TwoPlayer) : Fintype (game.info.label i) := inferInstanceAs (Fintype Unit)

instance (i : TwoPlayer) : DecidableEq (game.info.label i) := inferInstanceAs (DecidableEq Unit)

/-- Both players do the same. -/
def both (c : Bool) : game.Profile := fun _ _ => c

theorem perfectRecall (i : TwoPlayer) : game.PerfectRecall i := by
  have h {k : game.info.label i} {e : List (info.Move i)}
      (he : game.tree.Experience i k [] e) : e = [] := by
    obtain ⟨-, rfl⟩ | ⟨a, ⟨h, h'⟩ | ⟨c, hc⟩⟩ := he
    · rfl
    · cases i with
      | row => cases h
      | col => exact h'
    · exact hc.elim
  exact fun k e₁ e₂ h₁ h₂ => (h h₁).trans (h h₂).symm

theorem hasFullChance : game.tree.HasFullChance := fun _ _ => trivial

/-- Every information set is reached. -/
private theorem reach (b : game.BehavioralProfile) (i : TwoPlayer) (h : game.info.label i) :
    0 < game.tree.visitSum b i h fun _ => 1 := by
  have h₁ (t : GameTree info) : 0 ≤ t.visitSum b i h fun _ => 1 :=
    GameTree.visitSum_nonneg (fun _ => zero_le_one) t
  have h₂ {p : StdSimplex ℝ Bool} {f : Bool → ℝ} (hf : ∀ a, 0 ≤ f a) : 0 ≤ p.iConvexComb f :=
    (iConvexComb_const p 0).symm.trans_le (iConvexComb_mono fun a _ => hf a)
  cases i with
  | row =>
    refine add_pos_of_pos_of_nonneg ?_ (h₂ fun _ => h₁ _)
    split_ifs with h'
    exacts [one_pos, absurd rfl h']
  | col =>
    refine add_pos_of_nonneg_of_pos (by split_ifs; exacts [zero_le_one, le_rfl]) ?_
    refine one_pos.trans_le ((iConvexComb_const (b row ()) 1).symm.trans_le
      (iConvexComb_mono fun a _ => ?_))
    refine le_add_of_le_of_nonneg ?_ (h₂ fun _ => h₁ _)
    split_ifs with h'
    exacts [le_rfl, absurd rfl h']

private theorem behavioralPayoff_eq (b : game.BehavioralProfile) (i : TwoPlayer) :
    game.tree.behavioralPayoff b i = (b row () : StdSimplex ℝ Bool).weights true *
      (b col () : StdSimplex ℝ Bool).weights true := by
  have h (p : StdSimplex ℝ Bool) (f : Bool → ℝ) :
      p.iConvexComb f = p.weights true * f true + p.weights false * f false := by
    rw [iConvexComb_eq_univ_sum, Fintype.sum_bool]
  have h' (p q : StdSimplex ℝ Bool) : p.iConvexComb (fun a => q.iConvexComb fun c => pay a c) =
      p.weights true * q.weights true := by
    rw [h, h, h]
    simp [pay]
  exact h' _ _

/-- If both players do the same, then no player can gain. -/
theorem isBehavioralNashEquilibrium_both (c : Bool) :
    IsBehavioralNashEquilibrium (G := game) fun i => game.info.toBehavioral (both c i) := by
  intro i β
  have h₁ (p : StdSimplex ℝ Bool) : p.weights true ≤ 1 := by
    have := iConvexComb_const p (1 : ℝ)
    rw [iConvexComb_eq_univ_sum, Fintype.sum_bool, mul_one, mul_one] at this
    linarith [p.weights_nonneg false]
  have hs (i : TwoPlayer) :
      (game.info.toBehavioral (both c i) () : StdSimplex ℝ Bool).weights true =
        if c then 1 else 0 := by
    have h (c : Bool) : (StdSimplex.single (R := ℝ) c).weights true = if c then 1 else 0 := by
      simp [Finsupp.single_apply]
    exact h c
  have h₂ {r : ℝ} (hr : r ≤ 1) : r * (if c then 1 else 0) ≤
      (if c then 1 else 0) * (if c then 1 else 0) := by
    cases c <;> simp [hr]
  rw [behavioralPayoff_eq, behavioralPayoff_eq, hs, hs]
  cases i with
  | row =>
    rw [Function.update_self, Function.update_of_ne (by decide), hs]
    exact h₂ (h₁ _)
  | col =>
    rw [Function.update_self, Function.update_of_ne (by decide), hs, mul_comm]
    exact h₂ (h₁ _)

/-- **Two sequential equilibria.** Both players press the button, or no player does.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed., 2020), Example 7.59. -/
theorem exists_isSequentialEquilibrium_both (c : Bool) : ∃ μ : game.BeliefSystem,
    IsSequentialEquilibrium (fun i => game.info.toBehavioral (both c i)) μ := by
  obtain ⟨μ, hμ⟩ := exists_isBayesian_of_reach (reach fun i => game.info.toBehavioral (both c i))
  exact ⟨μ, (isBehavioralNashEquilibrium_both c).isSequentialEquilibrium hμ perfectRecall
    hasFullChance (reach _)⟩

/-- **Only one of them is perfect.** In a perfect equilibrium of the agent form, both players press
the button.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed., 2020), Example 7.59. -/
theorem weights_false_eq_zero {σ : game.agentForm.mixedExtension.Profile}
    (hσ : game.agentForm.IsPerfectEquilibrium σ) (k : Σ i, game.info.label i) :
    (σ k).weights false = 0 := by
  have hrow (s : game.agentForm.Profile) (a : Bool) : game.agentForm.payoff
      (StrategicGame.deviate s ⟨row, ()⟩ a) ⟨row, ()⟩ = pay a (s ⟨col, ()⟩) :=
    congrArg₂ pay (StrategicGame.deviate_self _ _ _)
      (StrategicGame.deviate_of_ne _ _ (fun h => by cases h))
  have hcol (s : game.agentForm.Profile) (c : Bool) : game.agentForm.payoff
      (StrategicGame.deviate s ⟨col, ()⟩ c) ⟨col, ()⟩ = pay (s ⟨row, ()⟩) c :=
    congrArg₂ pay (StrategicGame.deviate_of_ne _ _ (fun h => by cases h))
      (StrategicGame.deviate_self _ _ _)
  have h₁ (c : Bool) : pay false c ≤ pay true c ∧ pay c false ≤ pay c true := by
    cases c <;> simp [pay]
  have h₂ : pay false true < pay true true ∧ pay true false < pay true true := by simp [pay]
  obtain ⟨_ | _, ⟨⟩⟩ := k
  · refine hσ.weights_eq_zero (.single (true : Bool))
      (fun s => le_of_le_of_eq ?_ (iConvexComb_single (R := ℝ) (true : Bool) _).symm)
      ⟨fun _ => (true : Bool), lt_of_lt_of_eq ?_ (iConvexComb_single (R := ℝ) (true : Bool) _).symm⟩
    · exact (hrow _ _).trans_le ((h₁ _).1.trans_eq (hrow _ _).symm)
    · exact (hrow _ _).trans_lt (h₂.1.trans_eq (hrow (fun _ => (true : Bool)) true).symm)
  · refine hσ.weights_eq_zero (.single (true : Bool))
      (fun s => le_of_le_of_eq ?_ (iConvexComb_single (R := ℝ) (true : Bool) _).symm)
      ⟨fun _ => (true : Bool), lt_of_lt_of_eq ?_ (iConvexComb_single (R := ℝ) (true : Bool) _).symm⟩
    · exact (hcol _ _).trans_le ((h₁ _).2.trans_eq (hcol _ _).symm)
    · exact (hcol _ _).trans_lt (h₂.2.trans_eq (hcol (fun _ => (true : Bool)) true).symm)

/-- Not pressing is not a perfect equilibrium. -/
theorem not_isPerfectEquilibrium {σ : game.agentForm.mixedExtension.Profile}
    (hσ : game.ofAgentForm σ = fun i => game.info.toBehavioral (both false i)) :
    ¬game.agentForm.IsPerfectEquilibrium σ := by
  intro h
  have h₁ := weights_false_eq_zero h ⟨row, ()⟩
  have h₂ : σ ⟨row, ()⟩ = StdSimplex.single (false : Bool) := congrFun (congrFun hσ row) ()
  have h₃ : (StdSimplex.single (R := ℝ) false).weights false = 1 := by simp
  rw [h₂] at h₁
  exact one_ne_zero (h₃.symm.trans h₁)

end

end GameTheoryLib.Examples.TwoButtons
