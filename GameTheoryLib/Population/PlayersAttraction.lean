module

public import GameTheoryLib.Population.ClassAttraction
public import GameTheoryLib.Population.PlayersPotential

/-!
# Which mixed profiles attract the paths of the replicator dynamics

The players of a finite game change their mixed strategies by the replicator dynamics. Exactly one
path starts at each mixed profile (`exists_isReplicatorPath_and_forall_eq`), and two paths never
meet (`IsReplicatorPath.eq_of_eq`).

A mixed profile is asymptotically stable if and only if it is a strict equilibrium in pure
actions (`isAsymptoticallyStable_iff`). So an equilibrium in which some player mixes never attracts
all paths that start close to it, for each number of players.

One implication is a part of the evolutionary folk theorem, see `GameTheoryLib.Population.Players`.
For the proof of the converse, see `GameTheoryLib.Population.ClassAttraction`. The proof needs that
the expected payoff of an action does not depend on the own mixed strategy.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), §3.5.4, for
the first implication. The book states it for two players and has no proof.
-/

namespace GameTheoryLib.StrategicGame

public section

open Convexity ClassGame Filter MathlibExtras Set
open scoped Topology

variable {N : Type*} [Fintype N] [DecidableEq N] {G : StrategicGame N ℝ}
  {p : G.mixedExtension.Profile} {y z : ℝ → G.mixedExtension.Profile}

section Paths

variable [∀ i, Finite (G.strategy i)]

/-- **Paths do not meet.** If two paths of the replicator dynamics are at the same mixed profile at
one time, then they are at the same profile at each time. -/
theorem IsReplicatorPath.eq_of_eq (hy : IsReplicatorPath G y) (hz : IsReplicatorPath G z)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (h : y s = z s) : y t = z t := by
  have := fun i => Fintype.ofFinite (G.strategy i)
  exact ClassGame.IsReplicatorPath.eq_of_eq isLipschitzOnStates_payoff_toClassGame
    (isReplicatorPath_toClassGame_iff.2 hy) (isReplicatorPath_toClassGame_iff.2 hz) hs ht h

/-- **The present profile depends continuously on the start.** A path that starts close to the start
of `y` is close to `y` at the time `t`. -/
theorem IsReplicatorPath.eventually_mem (hy : IsReplicatorPath G y) {t : ℝ} (ht : 0 ≤ t)
    {U : Set (∀ i, StdSimplex ℝ (G.strategy i))} (hU : U ∈ 𝓝 (y t)) :
    ∀ᶠ x in 𝓝 (y 0), ∀ z, IsReplicatorPath G z → z 0 = x → z t ∈ U := by
  have := fun i => Fintype.ofFinite (G.strategy i)
  exact (ClassGame.IsReplicatorPath.eventually_mem isLipschitzOnStates_payoff_toClassGame
    (isReplicatorPath_toClassGame_iff.2 hy) ht hU).mono fun x hx z hz =>
      hx z (isReplicatorPath_toClassGame_iff.2 hz)

/-- **Existence and uniqueness.** In each finite game, a path of the replicator dynamics starts at
each mixed profile, and two such paths are equal at all nonnegative times. -/
theorem exists_isReplicatorPath_and_forall_eq (x : G.mixedExtension.Profile) :
    ∃ y, IsReplicatorPath G y ∧ y 0 = x ∧
      ∀ z, IsReplicatorPath G z → z 0 = x → ∀ t, 0 ≤ t → z t = y t := by
  obtain ⟨y, hy, rfl⟩ := exists_isReplicatorPath (G := G) x
  exact ⟨y, hy, rfl, fun z hz h t ht => hz.eq_of_eq hy le_rfl ht h⟩

end Paths

/-- Paths of the replicator dynamics that start close to the mixed profile `p` stay close to `p`
and converge to `p`.

Reference: Hammerstein & Selten, *Game Theory and Evolutionary Biology* (1994), page 949, for one
population. -/
@[expose] def IsAsymptoticallyStable (G : StrategicGame N ℝ) (p : G.mixedExtension.Profile) :
    Prop :=
  (∀ U ∈ 𝓝 p, ∀ᶠ x in 𝓝 p, ∀ y, IsReplicatorPath G y → y 0 = x → ∀ t, 0 ≤ t → y t ∈ U) ∧
    ∀ᶠ x in 𝓝 p, ∀ y, IsReplicatorPath G y → y 0 = x → Tendsto y atTop (𝓝 p)

/-- The players and the classes have the same asymptotically stable profiles. -/
theorem isAsymptoticallyStable_toClassGame_iff :
    G.toClassGame.IsAsymptoticallyStable p ↔ G.IsAsymptoticallyStable p := by
  simp only [ClassGame.IsAsymptoticallyStable, IsAsymptoticallyStable,
    isReplicatorPath_toClassGame_iff]

/-- **Only strict equilibria attract all paths close to them.** A mixed profile of a finite game is
asymptotically stable for the replicator dynamics if and only if it is a strict equilibrium in pure
actions. -/
theorem isAsymptoticallyStable_iff [∀ i, Finite (G.strategy i)] :
    G.IsAsymptoticallyStable p ↔ ∃ a, G.IsStrictNashEquilibrium a ∧ p = fun i => .single (a i) := by
  have := fun i => Fintype.ofFinite (G.strategy i)
  rw [← isAsymptoticallyStable_toClassGame_iff, ClassGame.isAsymptoticallyStable_iff
    isLipschitzOnStates_payoff_toClassGame fun x y i h => funext fun c => ?_]
  · exact exists_congr fun a => and_congr_left' isStrictEquilibrium_toClassGame_iff
  · change G.expectedPayoff _ i = G.expectedPayoff _ i
    congr 1
    funext j
    by_cases hj : j = i
    · subst hj
      simp [deviate]
    · simp [deviate, hj, h j hj]

end

end GameTheoryLib.StrategicGame
