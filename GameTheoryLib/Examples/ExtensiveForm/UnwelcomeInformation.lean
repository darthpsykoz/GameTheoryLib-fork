module

public import GameTheoryLib.ExtensiveForm.AddedInformation
public import GameTheoryLib.NormalForm.TwoPlayer

import GameTheoryLib.MathlibExtras.EmpiricalLaw
import GameTheoryLib.NormalForm.Existence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Information that hurts the player who gets it

A player can hide on the left or on the right, or stay out. If the player hides, then a seeker has
to choose one side. The seeker receives ten units if the choice is right. Otherwise the hider
receives them. If the hider stays out, then both receive one unit.

If the seeker does not know the side, then each player receives five units in every equilibrium. If
the seeker sees the side before the choice, then it is not worth hiding. The hider stays out, and
both players receive only one unit in every equilibrium. The seeker would prefer not to see the
side, but cannot promise to ignore it.
-/

namespace GameTheoryLib.Examples.UnwelcomeInformation

open Convexity ExtensiveGame Function MathlibExtras StrategicGame TwoPlayer

@[expose] public section

/-- The seeker is the row player, and has to choose a side. The hider is the column player, and
chooses a side or stays out. Each of them has one information set. -/
def info : InformationSets TwoPlayer where
  label _ := Unit
  action i _ := TwoPlayerGame.action Bool (Option Bool) i
  finiteAction i _ := by
    cases i
    · exact inferInstanceAs (Finite Bool)
    · exact inferInstanceAs (Finite (Option Bool))
  nonemptyAction i _ := by
    cases i
    · exact inferInstanceAs (Nonempty Bool)
    · exact inferInstanceAs (Nonempty (Option Bool))

/-- The seeker finds the hider if both choose the same side. -/
def hit (a side : Bool) : Bool := a == side

/-- The payoffs after the hider is found or not. -/
def pay (found : Bool) : TwoPlayer → ℝ
  | .row => if found then 10 else 0
  | .col => if found then 0 else 10

/-- The seeker does not see the choice `c` of the hider. -/
def next (c : Option Bool) : GameTree info :=
  match c with
  | none => .terminal fun _ => 1
  | some side => .decision row () fun a => .terminal (pay (hit a side))

/-- The game in which the seeker does not know the side.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed., 2020), Example 5.47, Game A. -/
def game : ExtensiveGame TwoPlayer where
  info := info
  tree := .decision col () next
  occurs i h := by
    cases i
    · exact Or.inr ⟨some true, Or.inl rfl⟩
    · exact Or.inl rfl

instance (i : TwoPlayer) : Finite (TwoPlayerGame.action Bool Unit i) := by
  cases i
  · exact inferInstanceAs (Finite Bool)
  · exact inferInstanceAs (Finite Unit)

/-- The seeker has one information set for each side. -/
def informedInfo : InformationSets TwoPlayer :=
  info.split (TwoPlayerGame.action Bool Unit) fun _ _ => ()

/-- The seeker sees the choice `c` of the hider. -/
def informedNext (c : Option Bool) : GameTree informedInfo :=
  match c with
  | none => .terminal fun _ => 1
  | some side => .decision row side fun a => .terminal (pay (hit a side))

/-- The seeker learns the side.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed., 2020), Example 5.47, Game B. -/
def informed : game.Splitting where
  label := TwoPlayerGame.action Bool Unit
  part _ _ := ()
  tree := GameTree.decision (I := informedInfo) col () informedNext
  merge_tree := by
    refine congrArg (GameTree.decision (I := info) col ()) (funext fun c => ?_)
    rcases (c : Option Bool) with _ | side <;> rfl
  occurs i h := by
    cases i
    · exact Or.inr ⟨some h, Or.inl rfl⟩
    · exact Or.inl rfl

/-- Only the seeker gets new information. -/
theorem onlyFor_informed : informed.OnlyFor row := fun j hj => by
  cases j
  · exact absurd rfl hj
  · exact fun _ _ _ => rfl

end

/-- The payoffs if the seeker finds the hider on the sides in `f`, and the hider chooses `c`. -/
private def total (f : Bool → Bool) (c : Option Bool) (k : TwoPlayer) : ℝ :=
  match c with
  | none => 1
  | some side => pay (f side) k

/-- The expected payoffs, if `P` is the law of the sides on which the seeker finds the hider, and
`q` is the law of the choice of the hider. -/
private noncomputable def value (P : StdSimplex ℝ (Bool → Bool)) (q : StdSimplex ℝ (Option Bool))
    (k : TwoPlayer) : ℝ :=
  P.iConvexComb fun f => q.iConvexComb fun c => total f c k

/-- The probability that the seeker finds a hider on this side. -/
private noncomputable def prob (P : StdSimplex ℝ (Bool → Bool)) (side : Bool) : ℝ :=
  P.iConvexComb fun f => if f side then 1 else 0

private theorem average (P : StdSimplex ℝ (Bool → Bool)) (q : StdSimplex ℝ (Option Bool)) :
    value P q row =
      q.weights none + 10 * (q.weights (some false) * prob P false +
        q.weights (some true) * prob P true) ∧
    value P q col =
      q.weights none + 10 * (q.weights (some false) * (1 - prob P false) +
        q.weights (some true) * (1 - prob P true)) := by
  have h (f : Bool → Bool) (k : TwoPlayer) : (q.iConvexComb fun c => total f c k) =
      q.weights none + q.weights (some false) * pay (f false) k +
        q.weights (some true) * pay (f true) k := by
    rw [iConvexComb_eq_univ_sum, Fintype.sum_option, Fintype.sum_bool]
    simp only [total]
    ring
  have hr (b : Bool) : pay b row = 10 * (if b then 1 else 0) := by cases b <;> simp [pay]
  have hc (b : Bool) : pay b col = 10 + -10 * (if b then 1 else 0) := by cases b <;> simp [pay]
  simp only [h, hr, hc, iConvexComb_add, iConvexComb_const, iConvexComb_const_mul, value, prob]
  constructor <;> ring

private theorem sum_weights (q : StdSimplex ℝ (Option Bool)) :
    q.weights none + (q.weights (some true) + q.weights (some false)) = 1 := by
  have := q.total_of_fintype
  rwa [Fintype.sum_option, Fintype.sum_bool] at this

/-- The sides on which a plan of the seeker in the first game finds the hider. -/
private def found (s : game.Strategy row) (side : Bool) : Bool := hit (s ()) side

/-- The sides on which a plan of the informed seeker finds the hider. -/
private def foundInformed (s : informed.game.Strategy row) (side : Bool) : Bool :=
  hit (s side) side

private theorem expectedPayoff_game (μ : game.MixedProfile) (k : TwoPlayer) :
    game.toNormalForm.expectedPayoff μ k =
      value ((μ row).map found) ((μ col).map fun c => (c () : Option Bool)) k := by
  have h₁ := iConvexComb_independentProduct μ fun s => game.toNormalForm.payoff s k
  have h₂ := iConvexComb_independentProduct_pair μ (i := row) (j := col) (by decide)
    fun s c => total (found s) (c () : Option Bool) k
  have h₃ : value ((μ row).map found) ((μ col).map fun c => (c () : Option Bool)) k =
      (μ row).iConvexComb fun s => (μ col).iConvexComb fun c =>
        total (found s) (c () : Option Bool) k :=
    (iConvexComb_map ..).trans (iConvexComb_congr fun s _ => iConvexComb_map ..)
  refine h₁.symm.trans ((iConvexComb_congr fun s _ => ?_).trans (h₂.trans h₃.symm))
  rw [toNormalForm_payoff]
  have h (c : Option Bool) : (next c).expectedPayoff s k = total (found (s row)) c k := by
    cases c <;> rfl
  exact h (s col ())

private theorem expectedPayoff_informed (μ : informed.game.MixedProfile) (k : TwoPlayer) :
    informed.game.toNormalForm.expectedPayoff μ k =
      value ((μ row).map foundInformed) ((μ col).map fun c => (c () : Option Bool)) k := by
  have h₁ := iConvexComb_independentProduct μ fun s => informed.game.toNormalForm.payoff s k
  have h₂ := iConvexComb_independentProduct_pair μ (i := row) (j := col) (by decide)
    fun s c => total (foundInformed s) (c () : Option Bool) k
  have h₃ : value ((μ row).map foundInformed) ((μ col).map fun c => (c () : Option Bool)) k =
      (μ row).iConvexComb fun s => (μ col).iConvexComb fun c =>
        total (foundInformed s) (c () : Option Bool) k :=
    (iConvexComb_map ..).trans (iConvexComb_congr fun s _ => iConvexComb_map ..)
  refine h₁.symm.trans ((iConvexComb_congr fun s _ => ?_).trans (h₂.trans h₃.symm))
  rw [toNormalForm_payoff]
  have h (c : Option Bool) :
      (informedNext c).expectedPayoff s k = total (foundInformed (s row)) c k := by
    cases c <;> rfl
  exact h (s col ())

/-- In an equilibrium, no player gains with another choice. -/
private theorem optimal_game {μ : game.MixedProfile} (h : game.IsMixedNashEquilibrium μ) :
    let P := (μ row).map found
    let q := (μ col).map fun c => (c () : Option Bool)
    (∀ c, value P (.single c) col ≤ value P q col) ∧
      ∀ s, value (.single (found s)) q row ≤ value P q row := by
  intro P q
  rw [isMixedNashEquilibrium_iff] at h
  constructor
  · intro c
    have h₁ := expectedPayoff_game (update μ col (.single fun _ => c)) col
    rw [update_self, update_of_ne (by decide)] at h₁
    have h₂ := h₁.trans (congrArg (value P · col) (StdSimplex.map_single ..))
    exact h₂.symm.trans_le ((h col _).trans_eq (expectedPayoff_game μ col))
  · intro s
    have h₁ := expectedPayoff_game (update μ row (.single s)) row
    rw [update_self, update_of_ne (by decide), StdSimplex.map_single] at h₁
    exact h₁.symm.trans_le ((h row _).trans_eq (expectedPayoff_game μ row))

/-- In an equilibrium, no player gains with another choice. -/
private theorem optimal_informed {μ : informed.game.MixedProfile}
    (h : informed.game.IsMixedNashEquilibrium μ) :
    let P := (μ row).map foundInformed
    let q := (μ col).map fun c => (c () : Option Bool)
    (∀ c, value P (.single c) col ≤ value P q col) ∧
      ∀ s, value (.single (foundInformed s)) q row ≤ value P q row := by
  intro P q
  rw [isMixedNashEquilibrium_iff] at h
  constructor
  · intro c
    have h₁ := expectedPayoff_informed (update μ col (.single fun _ => c)) col
    rw [update_self, update_of_ne (by decide)] at h₁
    have h₂ := h₁.trans (congrArg (value P · col) (StdSimplex.map_single ..))
    exact h₂.symm.trans_le ((h col _).trans_eq (expectedPayoff_informed μ col))
  · intro s
    have h₁ := expectedPayoff_informed (update μ row (.single s)) row
    rw [update_self, update_of_ne (by decide), StdSimplex.map_single] at h₁
    exact h₁.symm.trans_le ((h row _).trans_eq (expectedPayoff_informed μ row))

/-- What the hider gets with each choice. -/
private theorem value_single (P : StdSimplex ℝ (Bool → Bool)) :
    value P (.single none) col = 1 ∧
      ∀ side, value P (.single (some side)) col = 10 * (1 - prob P side) := by
  refine ⟨by simp [(average P _).2], fun side => ?_⟩
  cases side <;> simp [(average P _).2]

private theorem prob_single (f : Bool → Bool) (side : Bool) :
    prob (.single f) side = if f side then 1 else 0 :=
  iConvexComb_single (R := ℝ) f _

public section

/-- If the seeker does not know the side, then both players receive five units in every
equilibrium.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed., 2020), Example 5.47. -/
theorem expectedPayoff_eq_five {μ : game.MixedProfile} (h : game.IsMixedNashEquilibrium μ)
    (k : TwoPlayer) : game.toNormalForm.expectedPayoff μ k = 5 := by
  obtain ⟨hcol, hrow⟩ := optimal_game h
  rw [expectedPayoff_game]
  set P := (μ row).map found with hP
  set q := (μ col).map fun c => (c () : Option Bool)
  have hprob : prob P false = 1 - prob P true := by
    rw [eq_sub_iff_add_eq, prob, prob, ← iConvexComb_add, hP, iConvexComb_map]
    refine (iConvexComb_congr (g := fun _ => 1) fun s _ => ?_).trans (iConvexComb_const _ _)
    have (a : Bool) : (if hit a false then (1 : ℝ) else 0) + (if hit a true then 1 else 0) = 1 := by
      cases a <;> simp [hit]
    exact this (s ())
  have h₀ := hcol none
  have h₁ := hcol (some true)
  have h₂ := hcol (some false)
  have h₃ := hrow fun _ => true
  have h₄ := hrow fun _ => false
  rw [(value_single P).1] at h₀
  rw [(value_single P).2] at h₁ h₂
  have hsum := sum_weights q
  have hn := q.weights_nonneg none
  rw [(average _ q).1, prob_single, prob_single] at h₃ h₄
  have hr := (average P q).1
  have hc := (average P q).2
  simp only [found, hit] at h₃ h₄
  norm_num at h₃ h₄
  rw [hprob] at h₂ hr hc
  have hV : 5 ≤ value P q col := by linarith
  have hq : q.weights none = 0 := by
    have : value P q col ≤ (1 - q.weights none) * value P q col + q.weights none := by
      have h₅ := mul_le_mul_of_nonneg_left h₁ (q.weights_nonneg (some true))
      have h₆ := mul_le_mul_of_nonneg_left h₂ (q.weights_nonneg (some false))
      have : 1 - q.weights none = q.weights (some true) + q.weights (some false) := by linarith
      rw [this]
      linarith
    nlinarith
  rw [hq] at hsum h₃ h₄ hr hc
  have hadd : value P q row + value P q col = 10 := by
    rw [hr, hc]
    linear_combination 10 * hsum
  cases k <;> linarith

/-- If the seeker sees the side, then both players receive only one unit in every equilibrium.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed., 2020), Example 5.47. -/
theorem expectedPayoff_informed_eq_one {μ : informed.game.MixedProfile}
    (h : informed.game.IsMixedNashEquilibrium μ) (k : TwoPlayer) :
    informed.game.toNormalForm.expectedPayoff μ k = 1 := by
  obtain ⟨hcol, hrow⟩ := optimal_informed h
  rw [expectedPayoff_informed]
  set P := (μ row).map foundInformed
  set q := (μ col).map fun c => (c () : Option Bool)
  have h₀ := hcol none
  have h₁ := hrow fun side => side
  rw [(value_single P).1] at h₀
  rw [(average _ q).1, prob_single, prob_single] at h₁
  simp only [foundInformed, hit] at h₁
  norm_num at h₁
  have hsum := sum_weights q
  have ht := q.weights_nonneg (some true)
  have hf := q.weights_nonneg (some false)
  have hr := (average P q).1
  have hc := (average P q).2
  cases k <;> linarith

/-- Both games have equilibria. So the information hurts the seeker in every equilibrium.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed., 2020), Example 5.47. -/
theorem exists_isMixedNashEquilibrium :
    (∃ μ, game.IsMixedNashEquilibrium μ) ∧ ∃ μ, informed.game.IsMixedNashEquilibrium μ := by
  have key (G : ExtensiveGame TwoPlayer) : ∃ μ, G.IsMixedNashEquilibrium μ := by
    have (i : TwoPlayer) : Finite (G.toNormalForm.strategy i) :=
      inferInstanceAs (Finite (∀ h, G.info.action i h))
    have (i : TwoPlayer) : Nonempty (G.toNormalForm.strategy i) :=
      inferInstanceAs (Nonempty (∀ h, G.info.action i h))
    obtain ⟨μ, hμ⟩ := G.toNormalForm.exists_isNashEquilibrium_mixedExtension
    exact ⟨μ, (G.isMixedNashEquilibrium_iff μ).mpr hμ⟩
  exact ⟨key _, key _⟩

end

end GameTheoryLib.Examples.UnwelcomeInformation
