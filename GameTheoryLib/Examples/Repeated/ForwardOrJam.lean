module

public import GameTheoryLib.Repeated.Finite.FolkTheorem
public import GameTheoryLib.Repeated.Finite.SubgamePerfect
public import Mathlib.Data.Fintype.Defs

import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Forward, drop, or jam

Two stations need each other to forward packets. Each one can forward the packet of the other
station, drop it, or jam the channel of the other station. Forwarding costs one unit, and jamming
costs two units. The packet has the value three, and a jammed station loses three units.

To drop the packet is always the best action, so there is exactly one equilibrium of one round.
Let the game be repeated a known number of times.

* There are equilibria in which both stations forward almost all packets: they threaten to jam
  (`exists_forward`).
* But nobody wants to carry out this threat. In a subgame-perfect plan, both stations drop all
  packets, whatever happened before (`drops_after_each_history`).

Compare the forwarder's dilemma in Lasaulce & Tembine, *Game Theory and Learning for Wireless
Networks* (2011), §3.2.3, where the stations cannot jam. The third action is our own addition.
-/

namespace GameTheoryLib.Examples.ForwardOrJam

@[expose] public section

open StrategicGame

/-- What a station can do with the packet of the other station. -/
inductive Action
  | /-- Send the packet on. -/ forward
  | /-- Do nothing. -/ drop
  | /-- Disturb the other station. -/ jam
  deriving DecidableEq

instance : Fintype Action := ⟨{.forward, .drop, .jam}, fun a => by cases a <;> decide⟩

/-- What a station gets from its own action. -/
def own : Action → ℝ
  | .forward => 0
  | .drop => 1
  | .jam => -1

/-- What a station gets from the action of the other station. -/
def fromOther : Action → ℝ
  | .forward => 3
  | .drop => 0
  | .jam => -3

/-- The game of one round. -/
abbrev game : StrategicGame Bool ℝ where
  strategy _ := Action
  payoff a i := own (a i) + fromOther (a !i)

private theorem payoff_deviate (a : game.Profile) (i : Bool) (b : Action) :
    game.payoff (deviate a i b) i = own b + fromOther (a !i) := by
  change own (deviate a i b i) + fromOther (deviate a i b !i) = _
  exact congrArg₂ (own · + fromOther ·) (deviate_self (G := game) a i b)
    (deviate_of_ne (G := game) a b (by simp))

private theorem own_le (b : Action) : own b ≤ 1 := by
  cases b <;> norm_num [own]

/-- To drop all packets is the only equilibrium of one round. -/
theorem isNashEquilibrium_iff {a : game.Profile} :
    game.IsNashEquilibrium a ↔ a = fun _ => Action.drop := by
  constructor
  · intro h
    funext i
    have := (payoff_deviate a i .drop).symm.trans_le (h i Action.drop)
    change own .drop + _ ≤ own (a i) + _ at this
    rw [add_le_add_iff_right] at this
    cases hi : a i with
    | drop => rfl
    | forward | jam => norm_num [hi, own] at this
  · rintro rfl i b
    exact (payoff_deviate _ i b).trans_le (add_le_add_left (own_le b) _)

/-- **No credible threat.** In a subgame-perfect plan for a known number of rounds, both stations
drop the packets after each history. -/
theorem drops_after_each_history {T : ℕ} {σ : (game.finitelyRepeated T).Profile}
    (hσ : game.IsSubgamePerfectFor T σ) {t : ℕ} (ht : t < T) (h : Fin t → game.Profile)
    (i : Bool) : σ i t h = Action.drop := by
  refine congrFun (isNashEquilibrium_iff.1
    (FinitelyRepeated.IsSubgamePerfectFor.isNashEquilibrium_action (fun a b ha hb => ?_) hσ ht h)) i
  rw [isNashEquilibrium_iff.1 ha, isNashEquilibrium_iff.1 hb]

/-- **Empty threats.** For enough rounds, there is an equilibrium in which both stations get almost
the payoff `3` that they have if they always forward the packets. -/
theorem exists_forward {ε : ℝ} (hε : 0 < ε) : ∃ T₀ : ℕ, ∀ T ≥ T₀,
    ∃ σ, (game.finitelyRepeated T).IsNashEquilibrium σ ∧
      ∀ i, |(game.finitelyRepeated T).payoff σ i - 3| < ε := by
  have hb (i : Bool) : game.BoundedPayoff i := by
    let : Finite game.Profile := inferInstanceAs (Finite (Bool → Action))
    exact game.boundedPayoff_of_finite i
  have hm (i : Bool) : game.pureMinmax i ≤ -2 := by
    refine pureMinmax_le (hb i) (fun _ => Action.jam) fun b => ?_
    refine (payoff_deviate _ i b).trans_le ?_
    have := own_le b
    change own b + -3 ≤ -2
    linarith
  obtain ⟨T₀, hT₀⟩ := FinitelyRepeated.folk hb (fun i =>
    ⟨fun _ => Action.drop, isNashEquilibrium_iff.2 rfl, (hm i).trans_lt (by
      change -2 < own .drop + fromOther .drop
      norm_num [own, fromOther])⟩) hε
  refine ⟨T₀, fun T hT => hT₀ T hT (fun _ => 3) (subset_convexHull ℝ _
    ⟨fun _ => Action.forward, ?_⟩) fun i => (hm i).trans (by norm_num)⟩
  funext i
  change own .forward + fromOther .forward = 3
  norm_num [own, fromOther]

end

end GameTheoryLib.Examples.ForwardOrJam
