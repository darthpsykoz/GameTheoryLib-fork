module

public import GameTheoryLib.ExtensiveForm.NormalForm
public import GameTheoryLib.NormalForm.MoreStrategies

/-!
# The value of information

Some information sets of an extensive game are split into smaller ones. Then the players know more
when they move. Each old strategy is still possible: a player can ignore the new information.

If only one player gets new information, then their maxmin and their minmax in mixed strategies do
not fall. In a two-player zero-sum game, their equilibrium payoff does not fall either. In other
games it can fall, because the other players know about the new information.
-/

namespace GameTheoryLib

public section

open Convexity Function MathlibExtras StrategicGame

universe u v w

variable {N : Type u}

/-- Replace the labels of the information sets. The new information set `h` is a part of the old
information set `part i h`, and has the same actions. -/
@[expose]
def InformationSets.split (I : InformationSets.{u, v, w} N) (label : N → Type v)
    [∀ i, Finite (label i)] (part : ∀ i, label i → I.label i) : InformationSets.{u, v, w} N where
  label := label
  action i h := I.action i (part i h)

namespace GameTree

variable {I : InformationSets.{u, v, w} N} {label : N → Type v} [∀ i, Finite (label i)]
  {part : ∀ i, label i → I.label i}

/-- Merge the parts of each information set again. The moves and the payoffs do not change. -/
@[expose]
def merge : GameTree (I.split label part) → GameTree I
  | .terminal u => .terminal u
  | .chance (finite := _) p next => .chance p fun b => (next b).merge
  | .decision i h next => .decision i (part i h) fun a => (next a).merge

/-- A player who ignores the new information gets the same as before. -/
theorem expectedPayoff_merge (s : I.Profile) (t : GameTree (I.split label part)) (k : N) :
    t.expectedPayoff (I := I.split label part) (fun i h => s i (part i h)) k =
      t.merge.expectedPayoff s k := by
  induction t with
  | terminal u => rfl
  | chance p next ih => exact iConvexComb_congr fun b _ => ih b
  | decision i h next ih => exact ih _

/-- After merging, only parts of the information set `h` can give `h`. -/
theorem exists_part_of_occurs_merge {k : Σ i, I.label i} {t : GameTree (I.split label part)}
    (h : t.merge.Occurs k) : ∃ l : label k.1, part k.1 l = k.2 := by
  induction t with
  | terminal u => exact h.elim
  | chance p next ih =>
    obtain ⟨b, hb⟩ := h
    exact ih b hb
  | decision i l next ih =>
    rcases h with rfl | ⟨a, ha⟩
    · exact ⟨l, rfl⟩
    · exact ih a ha

end GameTree

namespace ExtensiveGame

variable (G : ExtensiveGame.{u, v, w} N)

/-- A way to split the information sets of `G`. If the parts are merged again, then the result is
the game `G`.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed., 2020), §5.7. -/
structure Splitting where
  /-- The new information sets. -/
  label : N → Type v
  [finite : ∀ i, Finite (label i)]
  /-- The old information set that contains a new one. -/
  part : ∀ i, label i → G.info.label i
  /-- The tree with the new information sets. -/
  tree : GameTree (G.info.split label part)
  /-- Nothing else changes. -/
  merge_tree : tree.merge = G.tree
  /-- Every new information set contains a decision node. -/
  occurs : ∀ i h, tree.Occurs ⟨i, h⟩

attribute [instance] Splitting.finite

namespace Splitting

variable {G} (D : G.Splitting)

/-- The game with the new information. -/
@[expose]
def game : ExtensiveGame.{u, v, w} N where
  info := G.info.split D.label D.part
  tree := D.tree
  occurs := D.occurs

/-- Only player `i` gets new information. -/
@[expose]
def OnlyFor (i : N) : Prop := ∀ j ≠ i, Injective (D.part j)

/-- The strategy in the new game that ignores the new information. -/
@[expose]
def ignore (i : N) (s : G.Strategy i) : D.game.Strategy i := fun h => s (D.part i h)

/-- Every old information set has at least one part. -/
theorem surjective_part (i : N) : Surjective (D.part i) := fun h =>
  GameTree.exists_part_of_occurs_merge (k := ⟨i, h⟩) (D.merge_tree ▸ G.occurs i h)

/-- Different old strategies stay different. So the new game has at least as many strategies. -/
theorem injective_ignore (i : N) : Injective (D.ignore i) := fun s s' h => by
  funext l
  obtain ⟨l, rfl⟩ := D.surjective_part i l
  exact congrFun h l

/-- If all players ignore the new information, then the payoffs do not change.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed., 2020), (5.126). -/
theorem payoff_ignore (s : G.Profile) :
    D.game.toNormalForm.payoff (fun i => D.ignore i (s i)) = G.toNormalForm.payoff s := by
  funext k
  rw [G.toNormalForm_payoff, D.game.toNormalForm_payoff]
  exact (GameTree.expectedPayoff_merge s D.tree k).trans
    (congrArg (GameTree.expectedPayoff s · k) D.merge_tree)

/-- A player without new information has no new strategies. -/
theorem surjective_ignore {i : N} (h : Injective (D.part i)) : Surjective (D.ignore i) := by
  intro s
  choose g hg using D.surjective_part i
  refine ⟨fun l => cast (congrArg (G.info.action i) (hg l)) (s (g l)), funext fun l => ?_⟩
  have hl : g (D.part i l) = l := h (hg _)
  exact eq_of_heq ((cast_heq _ _).trans (congr_arg_heq s hl))

variable {D} {i : N}

/-- New information for one player gives more strategies to this player. -/
theorem OnlyFor.givesMoreStrategies (h : D.OnlyFor i) :
    GivesMoreStrategies G.toNormalForm D.game.toNormalForm i D.ignore where
  payoff_eq := D.payoff_ignore
  surjective j hj := D.surjective_ignore (h j hj)

private theorem finite_strategy (G : ExtensiveGame.{u, v, w} N) (j : N) :
    Finite (G.toNormalForm.strategy j) :=
  inferInstanceAs (Finite (∀ h, G.info.action j h))

private theorem nonempty_strategy (G : ExtensiveGame.{u, v, w} N) (j : N) :
    Nonempty (G.toNormalForm.strategy j) :=
  inferInstanceAs (Nonempty (∀ h, G.info.action j h))

variable [Fintype N] [DecidableEq N]

/-- **More information does not lower the maxmin.**

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed., 2020), Theorem 5.44. -/
theorem OnlyFor.mixedMaxmin_le (h : D.OnlyFor i) :
    G.toNormalForm.mixedMaxmin i ≤ D.game.toNormalForm.mixedMaxmin i :=
  have := finite_strategy G
  have := finite_strategy D.game
  have := nonempty_strategy G
  h.givesMoreStrategies.mixedMaxmin_le

/-- **More information does not lower the minmax.**

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed., 2020), Theorem 5.44. -/
theorem OnlyFor.mixedMinmax_le (h : D.OnlyFor i) :
    ⨅ μ : G.MixedProfile, ⨆ p : MixedStrategy (G.Strategy i),
        G.toNormalForm.expectedPayoff (update μ i p) i ≤
      ⨅ μ : D.game.MixedProfile, ⨆ p : MixedStrategy (D.game.Strategy i),
        D.game.toNormalForm.expectedPayoff (update μ i p) i :=
  have := finite_strategy G
  have := finite_strategy D.game
  have := nonempty_strategy G
  h.givesMoreStrategies.mixedMinmax_le

/-- In a two-player zero-sum game, more information does not lower the equilibrium payoff.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed., 2020), Theorem 5.45, for the value of
the game. -/
theorem OnlyFor.payoff_le_of_zeroSum (h : D.OnlyFor i) {j : N} (hij : ∀ k, k = i ∨ k = j)
    (hz : ∀ z : G.Leaf, G.tree.payoff z i + G.tree.payoff z j = 0) {μ : G.MixedProfile}
    {μ' : D.game.MixedProfile} (hμ : G.IsMixedNashEquilibrium μ)
    (hμ' : D.game.IsMixedNashEquilibrium μ') :
    G.toNormalForm.expectedPayoff μ i ≤ D.game.toNormalForm.expectedPayoff μ' i := by
  refine h.givesMoreStrategies.expectedPayoff_le_of_zeroSum hij (fun s => ?_)
    ((G.isMixedNashEquilibrium_iff μ).mp hμ) ((D.game.isMixedNashEquilibrium_iff μ').mp hμ')
  change (G.outcome s).iConvexComb _ + (G.outcome s).iConvexComb _ = 0
  rw [← iConvexComb_add]
  exact (iConvexComb_congr fun z _ => hz z).trans (iConvexComb_const _ _)

end Splitting

end ExtensiveGame

end

end GameTheoryLib
