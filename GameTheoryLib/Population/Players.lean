module

public import GameTheoryLib.NormalForm.Replicator
public import GameTheoryLib.Population.ClassStability

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The players of a game as classes

Take a finite game in normal form. Replace each player by a large class of agents, and let the mixed
strategy of the player be the state of the class. The payoff of an action is its expected payoff
against the mixed strategies of the other players. Then both models have the same equilibria and the
same replicator dynamics.

* A mixed profile resists mutants if and only if it is a strict equilibrium in pure actions
  (`resistsMutants_toClassGame_iff`). So no stable profile mixes.
* A strict equilibrium is asymptotically stable: paths of the replicator dynamics that start nearby
  stay nearby and converge to it (`IsStrictNashEquilibrium.eventually_tendsto`).
* If paths that start close to a profile stay close to it, then the profile is an equilibrium
  (`isNashEquilibrium_of_forall_mem`).

Together with the facts on rest points and limits in `GameTheoryLib.NormalForm.ReplicatorPaths`,
these are the four statements of the evolutionary folk theorem.

Selten's theorem for conflicts with roles has the same reason, see `GameTheoryLib.Population.Roles`:
the payoff of an action does not depend on the own class.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), §3.5.4,
which states the folk theorem for two players without a proof.
-/

namespace GameTheoryLib.StrategicGame

public section

open Convexity ClassGame Filter MathlibExtras Set
open scoped Topology

variable {N : Type*} [Fintype N] [DecidableEq N] {G : StrategicGame N ℝ}

/-- Each player becomes a class of agents. The payoff of an action is its expected payoff against
the mixed strategies of the other players. -/
@[expose] noncomputable def toClassGame (G : StrategicGame N ℝ) : ClassGame N G.strategy where
  payoff x i c := G.expectedPayoff (deviate (G := G.mixedExtension) x i (.single c)) i

/-- The average payoff of the choices `q` is the payoff of the mixed strategy `q`. -/
theorem iConvexComb_payoff_toClassGame (x : G.mixedExtension.Profile) (i : N)
    (q : MixedStrategy (G.strategy i)) : q.iConvexComb (G.toClassGame.payoff x i) =
      G.expectedPayoff (deviate (G := G.mixedExtension) x i q) i :=
  (G.expectedPayoff_update x i q).symm

/-- The average payoff of a class is the payoff of the player. -/
theorem iConvexComb_payoff_toClassGame_self (x : G.mixedExtension.Profile) (i : N) :
    (x i).iConvexComb (G.toClassGame.payoff x i) = G.expectedPayoff x i := by
  rw [iConvexComb_payoff_toClassGame, deviate_eq_self]

/-- Both models have the same equilibria. -/
theorem isNashEquilibrium_toClassGame_iff {x : G.mixedExtension.Profile} :
    G.toClassGame.IsNashEquilibrium x ↔ G.mixedExtension.IsNashEquilibrium x := by
  refine forall₂_congr fun i q => ?_
  rw [iConvexComb_payoff_toClassGame, iConvexComb_payoff_toClassGame_self]

/-- Both models have the same replicator dynamics. -/
theorem isReplicatorPath_toClassGame_iff {y : ℝ → G.mixedExtension.Profile} :
    G.toClassGame.IsReplicatorPath y ↔ IsReplicatorPath G y := by
  refine forall₂_congr fun t _ => forall₂_congr fun i c => ?_
  rw [iConvexComb_payoff_toClassGame_self]
  rfl

/-- Both models have the same strict equilibria. -/
theorem isStrictEquilibrium_toClassGame_iff {a : G.Profile} :
    G.toClassGame.IsStrictEquilibrium a ↔ G.IsStrictNashEquilibrium a := by
  have h (i : N) (c : G.strategy i) :
      G.toClassGame.payoff (fun j => .single (a j)) i c = G.payoff (deviate a i c) i := by
    rw [← expectedPayoff_single]
    change G.expectedPayoff _ i = _
    congr 1
    funext j
    by_cases hj : j = i
    · subst hj
      simp [deviate]
    · simp [deviate, hj]
  refine forall_congr' fun i => forall₂_congr fun c _ => ?_
  rw [h, h, deviate_eq_self]

/-- The payoffs of the classes are continuous in the state. -/
theorem continuous_payoff_toClassGame [∀ i, Finite (G.strategy i)] (i : N) (c : G.strategy i) :
    Continuous fun x => G.toClassGame.payoff x i c := by
  have := fun i => Fintype.ofFinite (G.strategy i)
  have h : Continuous fun x : G.mixedExtension.Profile => G.expectedPayoff x i := by
    simp only [expectedPayoff_eq_sum]
    exact continuous_finsetSum _ fun a _ => (continuous_finsetProd _ fun j _ =>
      (StdSimplex.continuous_weights_apply ℝ (a j)).comp (continuous_apply j)).mul continuous_const
  exact h.comp (continuous_id.update i continuous_const)

private theorem mix_self {α : Type*} (q : StdSimplex ℝ α) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    mix q q s = q := by
  refine StdSimplex.weights_inj.1 (Finsupp.ext fun a => ?_)
  rw [weights_mix q q hs]
  ring

private theorem single_injective {α : Type*} {b c : α}
    (h : (StdSimplex.single b : StdSimplex ℝ α) = .single c) : b = c := by
  have h₁ := congrArg (fun q : StdSimplex ℝ α => q.weights) h
  simp only [StdSimplex.weights_single] at h₁
  exact (Finsupp.single_left_inj one_ne_zero).1 h₁

/-- **Only strict equilibria resist mutants.** If each player has a positive weight, then a mixed
profile resists mutants if and only if it is a strict equilibrium in pure actions. -/
theorem resistsMutants_toClassGame_iff [∀ i, Finite (G.strategy i)] {w : N → ℝ}
    (hw : ∀ i, 0 < w i) {x : G.mixedExtension.Profile} :
    G.toClassGame.ResistsMutants w x ↔
      ∃ a, G.IsStrictNashEquilibrium a ∧ x = fun i => .single (a i) := by
  constructor
  · intro h
    -- An action that is not the strategy of the player earns less than this strategy.
    have key (i : N) (c : G.strategy i) (hc : StdSimplex.single c ≠ x i) :
        G.toClassGame.payoff x i c < (x i).iConvexComb (G.toClassGame.payoff x i) := by
      obtain ⟨ε₀, hε₀, hlt⟩ := h (Function.update x i (.single c)) fun heq =>
        hc (by rw [← heq, Function.update_self])
      have h₁ := hlt (ε₀ / 2) ⟨half_pos hε₀.1, half_lt_self hε₀.1⟩
      have hpay : G.toClassGame.payoff
          (fun ψ => mix (x ψ) (Function.update x i (.single c) ψ) (ε₀ / 2)) i =
            G.toClassGame.payoff x i := by
        funext b
        change G.expectedPayoff _ i = G.expectedPayoff _ i
        congr 1
        funext j
        by_cases hj : j = i
        · subst hj
          simp [deviate]
        · simp only [deviate, Function.update_of_ne hj]
          exact mix_self _ ⟨(half_pos hε₀.1).le, by linarith [hε₀.2, hε₀.1]⟩
      rw [← sub_pos, ← Finset.sum_sub_distrib, Finset.sum_eq_single i (fun j _ hj => by
        rw [Function.update_of_ne hj, sub_self]) fun hi => absurd (Finset.mem_univ i) hi,
        Function.update_self, hpay, iConvexComb_single, ← mul_sub] at h₁
      exact sub_pos.1 ((mul_pos_iff_of_pos_left (hw i)).1 h₁)
    have hpure (i : N) : ∃ c, x i = .single c := by
      by_contra! hne
      obtain ⟨c, hc⟩ := (x i).support_weights_nonempty
      have h₁ : ∀ b, G.toClassGame.payoff x i b < (x i).iConvexComb (G.toClassGame.payoff x i) :=
        fun b => key i b (hne b).symm
      have := Fintype.ofFinite (G.strategy i)
      generalize hm : (x i).iConvexComb (G.toClassGame.payoff x i) = m at h₁
      have h₂ : (x i).iConvexComb (G.toClassGame.payoff x i) < (x i).iConvexComb fun _ => m := by
        rw [iConvexComb_eq_univ_sum, iConvexComb_eq_univ_sum]
        exact Finset.sum_lt_sum
          (fun b _ => mul_le_mul_of_nonneg_left (h₁ b).le ((x i).weights_nonneg b))
          ⟨c, Finset.mem_univ c, mul_lt_mul_of_pos_left (h₁ c)
            (((x i).weights_nonneg c).lt_of_ne (Finsupp.mem_support_iff.1 hc).symm)⟩
      rw [iConvexComb_const, hm] at h₂
      exact lt_irrefl _ h₂
    choose a ha using hpure
    have hx : x = fun i => .single (a i) := funext ha
    refine ⟨a, isStrictEquilibrium_toClassGame_iff.1 fun i b hb => ?_, hx⟩
    have h₁ := key i b fun heq => hb ?_
    · rwa [ha i, iConvexComb_single, hx] at h₁
    · exact single_injective (heq.trans (ha i))
  · rintro ⟨a, ha, rfl⟩
    exact ((isStrictEquilibrium_toClassGame_iff.2 ha).isEvolutionarilyStable
      continuous_payoff_toClassGame hw).resistsMutants

/-- **Stable profiles are equilibria.** If the paths of the replicator dynamics that start close to
the profile `p` stay close to `p`, then `p` is an equilibrium. -/
theorem isNashEquilibrium_of_forall_mem [∀ i, Finite (G.strategy i)] {p : G.mixedExtension.Profile}
    (h : ∀ U ∈ 𝓝 p, ∀ᶠ x in 𝓝 p, ∀ y, IsReplicatorPath G y → y 0 = x → ∀ t, 0 ≤ t → y t ∈ U) :
    G.mixedExtension.IsNashEquilibrium p := by
  refine isNashEquilibrium_toClassGame_iff.1 (ClassGame.isNashEquilibrium_of_forall_mem
    continuous_payoff_toClassGame (fun x => ?_) fun U hU => (h U hU).mono fun x hx y hy =>
      hx y (isReplicatorPath_toClassGame_iff.1 hy))
  obtain ⟨y, hy, hy₀⟩ := exists_isReplicatorPath (G := G) x
  exact ⟨y, isReplicatorPath_toClassGame_iff.2 hy, hy₀⟩

namespace IsStrictNashEquilibrium

variable [∀ i, Finite (G.strategy i)] {a : G.Profile}

private theorem stable (h : G.IsStrictNashEquilibrium a) :
    G.toClassGame.IsEvolutionarilyStable (fun _ => 1) fun i => .single (a i) :=
  (isStrictEquilibrium_toClassGame_iff.2 h).isEvolutionarilyStable
    continuous_payoff_toClassGame fun _ => one_pos

/-- **Paths stay close to a strict equilibrium**, if they start close to it. -/
theorem eventually_forall_mem (h : G.IsStrictNashEquilibrium a)
    {U : Set (∀ i, StdSimplex ℝ (G.strategy i))} (hU : U ∈ 𝓝 fun i => StdSimplex.single (a i)) :
    ∀ᶠ x in 𝓝 (fun i => StdSimplex.single (a i) : ∀ i, StdSimplex ℝ (G.strategy i)),
      ∀ y, IsReplicatorPath G y → y 0 = x → ∀ t, 0 ≤ t → y t ∈ U :=
  (h.stable.eventually_forall_mem continuous_payoff_toClassGame (fun _ => one_pos) hU).mono
    fun _ hx y hy => hx y (isReplicatorPath_toClassGame_iff.2 hy)

/-- **Strict equilibria attract all paths that start close to them.** Together with
`eventually_forall_mem`, this says that strict equilibria are asymptotically stable for the
replicator dynamics. -/
theorem eventually_tendsto (h : G.IsStrictNashEquilibrium a) :
    ∀ᶠ x in 𝓝 (fun i => StdSimplex.single (a i) : ∀ i, StdSimplex ℝ (G.strategy i)),
      ∀ y, IsReplicatorPath G y → y 0 = x → Tendsto y atTop (𝓝 fun i => .single (a i)) :=
  (h.stable.eventually_tendsto continuous_payoff_toClassGame fun _ => one_pos).mono
    fun _ hx y hy => hx y (isReplicatorPath_toClassGame_iff.2 hy)

end IsStrictNashEquilibrium

end

end GameTheoryLib.StrategicGame
