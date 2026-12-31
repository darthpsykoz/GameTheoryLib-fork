module

public import GameTheoryLib.NormalForm.Constrained
public import GameTheoryLib.NormalForm.Potential.Approximate
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Costs of changing the action

One player after the other chooses an action. A player who changes from the action `a` to the action
`b` pays the cost `c i a b`. The player in turn maximizes the payoff minus this cost.

In a game with an exact potential, the sum of all costs is at most the increase of the potential. So
the sum is finite if the potential is bounded above. This gives two results on the play.

* If each change costs at least `ε > 0`, then only finitely many changes occur.
* If only small changes are cheap, then the steps go to zero. All limits of the play are profiles
  where nobody gains more than the cost of the change. Best responses can have ties here.

Such a profile need not be a Nash equilibrium. But it is one if the payoffs are concave in the own
action and the costs are at most quadratic in the distance.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), §5.5.
-/

namespace GameTheoryLib.StrategicGame

public section

open Filter Function Topology

variable {N : Type*} [DecidableEq N]

section Defs

/-- Nobody gains more than the cost of the change `c i (σ i) a`. -/
@[expose] def IsEquilibriumWithCosts (G : StrategicGame N ℝ)
    (c : ∀ i, G.strategy i → G.strategy i → ℝ) (σ : G.Profile) : Prop :=
  ∀ i (a : G.strategy i), G.payoff (deviate σ i a) i ≤ G.payoff σ i + c i (σ i) a

variable {S : N → Type*}

/-- In step `t`, the player `m t` maximizes the payoff minus the cost of the change. The other
players do not change. The payoffs `u t` and the costs `c t` can depend on the step. -/
structure IsCostlyPlay (u : ℕ → (∀ i, S i) → N → ℝ) (c : ℕ → ∀ i, S i → S i → ℝ)
    (p : ℕ → ∀ i, S i) (m : ℕ → N) : Prop where
  /-- The player in turn makes the best choice. -/
  isBest : ∀ t (a : S (m t)), u t (update (p t) (m t) a) (m t) - c t (m t) (p t (m t)) a ≤
    u t (p (t + 1)) (m t) - c t (m t) (p t (m t)) (p (t + 1) (m t))
  /-- The other players do not change. -/
  stay : ∀ t, ∀ j ≠ m t, p (t + 1) j = p t j

end Defs

section Equilibrium

variable {G : StrategicGame N ℝ} {c : ∀ i, G.strategy i → G.strategy i → ℝ} {σ : G.Profile}

/-- A Nash equilibrium is also an equilibrium with costs. -/
theorem IsNashEquilibrium.isEquilibriumWithCosts (h : G.IsNashEquilibrium σ)
    (hc : ∀ i a b, 0 ≤ c i a b) : G.IsEquilibriumWithCosts c σ := fun i a =>
  (h i a).trans (le_add_of_nonneg_right (hc _ _ _))

/-- If no change costs more than `ε`, then an equilibrium with costs is an `ε`-equilibrium. -/
theorem IsEquilibriumWithCosts.isApproxNashEquilibrium (h : G.IsEquilibriumWithCosts c σ) {ε : ℝ}
    (hc : ∀ i a b, c i a b ≤ ε) : G.IsApproxNashEquilibrium ε σ := fun i a =>
  (h i a).trans (add_le_add_right (hc _ _ _) _)

end Equilibrium

section Sum

variable {S : N → Type*} {u : ℕ → (∀ i, S i) → N → ℝ} {c : ℕ → ∀ i, S i → S i → ℝ}
  {p : ℕ → ∀ i, S i} {m : ℕ → N} {Φ : ℕ → (∀ i, S i) → ℝ} {M : ℝ}

private theorem IsCostlyPlay.eq_update (hp : IsCostlyPlay u c p m) (t : ℕ) :
    p (t + 1) = update (p t) (m t) (p (t + 1) (m t)) := by
  funext j
  rcases eq_or_ne j (m t) with rfl | hj
  · simp
  · rw [update_of_ne hj, hp.stay t j hj]

/-- The cost of a step is at most the increase of the potential. -/
theorem IsCostlyPlay.cost_le (hp : IsCostlyPlay u c p m)
    (hΦ : ∀ t, (StrategicGame.mk S (u t)).IsExactPotential (Φ t)) (h₀ : ∀ t i a, c t i a a = 0)
    (t : ℕ) : c t (m t) (p t (m t)) (p (t + 1) (m t)) ≤ Φ t (p (t + 1)) - Φ t (p t) := by
  have h := hp.isBest t (p t (m t))
  rw [update_eq_self, h₀, sub_zero] at h
  have h' : Φ t (p (t + 1)) - Φ t (p t) = u t (p (t + 1)) (m t) - u t (p t) (m t) := by
    rw [hp.eq_update t]
    exact hΦ t (p t) (m t) (p (t + 1) (m t))
  linarith

/-- **The sum of all costs is at most the increase of the potential.** The potential can change with
the time, but it must not decrease along the play. -/
theorem IsCostlyPlay.add_sum_cost_le (hp : IsCostlyPlay u c p m)
    (hΦ : ∀ t, (StrategicGame.mk S (u t)).IsExactPotential (Φ t)) (h₀ : ∀ t i a, c t i a a = 0)
    (hmono : ∀ t, Φ t (p (t + 1)) ≤ Φ (t + 1) (p (t + 1))) (n : ℕ) :
    Φ 0 (p 0) + ∑ t ∈ Finset.range n, c t (m t) (p t (m t)) (p (t + 1) (m t)) ≤ Φ n (p n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    linarith [hp.cost_le hΦ h₀ n, hmono n]

/-- The potential does not decrease along the play. -/
theorem IsCostlyPlay.monotone_potential (hp : IsCostlyPlay u c p m)
    (hΦ : ∀ t, (StrategicGame.mk S (u t)).IsExactPotential (Φ t)) (h₀ : ∀ t i a, c t i a a = 0)
    (hc : ∀ t i a b, 0 ≤ c t i a b) (hmono : ∀ t, Φ t (p (t + 1)) ≤ Φ (t + 1) (p (t + 1))) :
    Monotone fun t => Φ t (p t) :=
  monotone_nat_of_le_succ fun t => by
    linarith [hp.cost_le hΦ h₀ t, hmono t, hc t (m t) (p t (m t)) (p (t + 1) (m t))]

/-- **Finite costs.** If the potential is bounded above, then the costs have a finite sum.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011),
Theorem 155, for two players. -/
theorem IsCostlyPlay.summable_cost (hp : IsCostlyPlay u c p m)
    (hΦ : ∀ t, (StrategicGame.mk S (u t)).IsExactPotential (Φ t)) (h₀ : ∀ t i a, c t i a a = 0)
    (hc : ∀ t i a b, 0 ≤ c t i a b) (hmono : ∀ t, Φ t (p (t + 1)) ≤ Φ (t + 1) (p (t + 1)))
    (hM : ∀ t, Φ t (p t) ≤ M) : Summable fun t => c t (m t) (p t (m t)) (p (t + 1) (m t)) :=
  summable_of_sum_range_le (c := M - Φ 0 (p 0)) (fun _ => hc _ _ _ _) fun n => by
    linarith [hp.add_sum_cost_le hΦ h₀ hmono n, hM n]

/-- The potential converges along the play.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011),
Theorem 155, for two players. -/
theorem IsCostlyPlay.exists_tendsto_potential (hp : IsCostlyPlay u c p m)
    (hΦ : ∀ t, (StrategicGame.mk S (u t)).IsExactPotential (Φ t)) (h₀ : ∀ t i a, c t i a a = 0)
    (hc : ∀ t i a b, 0 ≤ c t i a b) (hmono : ∀ t, Φ t (p (t + 1)) ≤ Φ (t + 1) (p (t + 1)))
    (hM : ∀ t, Φ t (p t) ≤ M) : ∃ ℓ, Tendsto (fun t => Φ t (p t)) atTop (𝓝 ℓ) :=
  ⟨_, tendsto_atTop_ciSup (hp.monotone_potential hΦ h₀ hc hmono)
    ⟨M, Set.forall_mem_range.2 hM⟩⟩

/-- **Few changes.** If each change costs at least `ε`, then the number of changes times `ε` is at
most the possible increase of the potential. -/
theorem IsCostlyPlay.card_mul_le (hp : IsCostlyPlay u c p m)
    (hΦ : ∀ t, (StrategicGame.mk S (u t)).IsExactPotential (Φ t)) (h₀ : ∀ t i a, c t i a a = 0)
    (hc : ∀ t i a b, 0 ≤ c t i a b) (hmono : ∀ t, Φ t (p (t + 1)) ≤ Φ (t + 1) (p (t + 1)))
    (hM : ∀ t, Φ t (p t) ≤ M) {ε : ℝ} (hε : ∀ t i a b, a ≠ b → ε ≤ c t i a b) {T : Finset ℕ}
    (hT : ∀ t ∈ T, p (t + 1) ≠ p t) : T.card * ε ≤ M - Φ 0 (p 0) := by
  obtain ⟨n, hn⟩ := T.exists_nat_subset_range
  have h₁ : ∑ _t ∈ T, ε ≤ ∑ t ∈ T, c t (m t) (p t (m t)) (p (t + 1) (m t)) :=
    Finset.sum_le_sum fun t ht => hε t _ _ _ fun h => hT t ht <| by
      rw [hp.eq_update t, ← h, update_eq_self]
  have h₂ := Finset.sum_le_sum_of_subset_of_nonneg hn fun t _ _ =>
    hc t (m t) (p t (m t)) (p (t + 1) (m t))
  rw [Finset.sum_const, nsmul_eq_mul] at h₁
  linarith [hp.add_sum_cost_le hΦ h₀ hmono n, hM n]

/-- **The play stops** if each change costs at least `ε > 0`. -/
theorem IsCostlyPlay.exists_forall_eq (hp : IsCostlyPlay u c p m)
    (hΦ : ∀ t, (StrategicGame.mk S (u t)).IsExactPotential (Φ t)) (h₀ : ∀ t i a, c t i a a = 0)
    (hc : ∀ t i a b, 0 ≤ c t i a b) (hmono : ∀ t, Φ t (p (t + 1)) ≤ Φ (t + 1) (p (t + 1)))
    (hM : ∀ t, Φ t (p t) ≤ M) {ε : ℝ} (hε₀ : 0 < ε) (hε : ∀ t i a b, a ≠ b → ε ≤ c t i a b) :
    ∃ n, ∀ t ≥ n, p t = p n := by
  have hlim := (hp.summable_cost hΦ h₀ hc hmono hM).tendsto_atTop_zero
  obtain ⟨n, hn⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds hε₀))
  refine ⟨n, fun t ht => ?_⟩
  induction t, ht using Nat.le_induction with
  | base => rfl
  | succ t ht ih =>
    rw [← ih]
    by_contra hne
    refine (hn t ht).not_ge (hε t _ _ _ fun h => hne ?_)
    rw [hp.eq_update t, ← h, update_eq_self]

end Sum

section Limits

variable {G : StrategicGame N ℝ} {c : ∀ i, G.strategy i → G.strategy i → ℝ} {p : ℕ → G.Profile}
  {m : ℕ → N} {Φ : G.Profile → ℝ} {M : ℝ} {σ : G.Profile}

/-- **The play stops at an equilibrium with costs** if each change costs at least `ε > 0` and all
players have infinitely many turns. -/
theorem IsCostlyPlay.exists_isEquilibriumWithCosts
    (hp : IsCostlyPlay (fun _ => G.payoff) (fun _ => c) p m) (hΦ : G.IsExactPotential Φ)
    (h₀ : ∀ i a, c i a a = 0) (hc : ∀ i a b, 0 ≤ c i a b) (hM : ∀ σ, Φ σ ≤ M) {ε : ℝ} (hε₀ : 0 < ε)
    (hε : ∀ i a b, a ≠ b → ε ≤ c i a b) (hm : ∀ j, ∃ᶠ t in atTop, m t = j) :
    ∃ n, (∀ t ≥ n, p t = p n) ∧ G.IsEquilibriumWithCosts c (p n) := by
  obtain ⟨n, hn⟩ := hp.exists_forall_eq (Φ := fun _ => Φ) (fun _ => hΦ) (fun _ => h₀) (fun _ => hc)
    (fun _ => le_rfl) (fun _ => hM _) hε₀ fun _ => hε
  refine ⟨n, hn, fun i a => ?_⟩
  obtain ⟨t, ht, rfl⟩ := (frequently_atTop.1 (hm i)) n
  have h := hp.isBest t a
  rw [hn t ht, hn (t + 1) (ht.trans t.le_succ), h₀, sub_zero] at h
  exact sub_le_iff_le_add.1 h

variable [∀ i, PseudoMetricSpace (G.strategy i)]

/-- **The steps go to zero** if only small changes are cheap. -/
theorem IsCostlyPlay.tendsto_dist (hp : IsCostlyPlay (fun _ => G.payoff) (fun _ => c) p m)
    (hΦ : G.IsExactPotential Φ) (h₀ : ∀ i a, c i a a = 0) (hc : ∀ i a b, 0 ≤ c i a b)
    (hM : ∀ σ, Φ σ ≤ M) (hκ : ∀ ε > 0, ∃ δ > 0, ∀ i a b, ε ≤ dist a b → δ ≤ c i a b) (j : N) :
    Tendsto (fun t => dist (p (t + 1) j) (p t j)) atTop (𝓝 0) := by
  have hlim := (hp.summable_cost (Φ := fun _ => Φ) (fun _ => hΦ) (fun _ => h₀) (fun _ => hc)
    (fun _ => le_rfl) fun _ => hM _).tendsto_atTop_zero
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := hκ ε hε
  obtain ⟨n, hn⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds hδ))
  refine ⟨n, fun t ht => ?_⟩
  rw [Real.dist_0_eq_abs, abs_of_nonneg dist_nonneg]
  rcases eq_or_ne j (m t) with rfl | hj
  · rw [dist_comm]
    exact lt_of_not_ge fun hle => (hn t ht).not_ge (h _ _ _ hle)
  · rwa [hp.stay t j hj, dist_self]

/-- **All limits of the play are equilibria with costs**, if only small changes are cheap and nobody
waits longer than `B` steps. The action sets need not be compact, and best choices can have ties. -/
theorem IsCostlyPlay.isEquilibriumWithCosts_of_mapClusterPt
    (hp : IsCostlyPlay (fun _ => G.payoff) (fun _ => c) p m) (hΦ : G.IsExactPotential Φ)
    (h₀ : ∀ i a, c i a a = 0) (hc : ∀ i a b, 0 ≤ c i a b) (hM : ∀ σ, Φ σ ≤ M)
    (hκ : ∀ ε > 0, ∃ δ > 0, ∀ i a b, ε ≤ dist a b → δ ≤ c i a b)
    (hu : ∀ i, Continuous fun σ => G.payoff σ i) (hcc : ∀ i, Continuous (uncurry (c i))) {B : ℕ}
    (hB : ∀ t j, ∃ k < B, m (t + k) = j) (hσ : MapClusterPt σ atTop p) :
    G.IsEquilibriumWithCosts c σ := by
  obtain ⟨F, hF, hlim⟩ := mapClusterPt_iff_ultrafilter.1 hσ
  have hall (k : ℕ) : Tendsto (fun t => p (t + k)) F (𝓝 σ) := by
    induction k with
    | zero => exact hlim
    | succ k ih =>
      refine tendsto_pi_nhds.2 fun j => ?_
      have h := ((hp.tendsto_dist hΦ h₀ hc hM hκ j).comp (tendsto_add_atTop_nat k)).mono_left hF
      exact (tendsto_iff_of_dist (by simpa only [dist_comm, comp_def, add_assoc] using h)).1
        (tendsto_pi_nhds.1 ih j)
  intro i a
  obtain ⟨k, hk⟩ : ∃ k, ∀ᶠ t in F, m (t + k) = i := by
    have h : ∀ᶠ t in F, ∃ k ∈ Set.Iio B, m (t + k) = i := .of_forall fun t => hB t i
    obtain ⟨k, -, hk⟩ := (Ultrafilter.eventually_exists_mem_iff (Set.finite_Iio B)).1 h
    exact ⟨k, hk⟩
  have h₁ : Tendsto (fun t => G.payoff (update (p (t + k)) i a) i - c i (p (t + k) i) a) F
      (𝓝 (G.payoff (deviate σ i a) i - c i (σ i) a)) :=
    (((hu i).comp (continuous_id.update i continuous_const)).sub ((hcc i).comp
      ((continuous_apply i).prodMk continuous_const))).tendsto σ |>.comp (hall k)
  have h₂ : Tendsto (fun t => G.payoff (p (t + (k + 1))) i -
      c i (p (t + k) i) (p (t + (k + 1)) i)) F (𝓝 (G.payoff σ i - c i (σ i) (σ i))) :=
    (((hu i).tendsto σ).comp (hall (k + 1))).sub (((hcc i).tendsto (σ i, σ i)).comp
      ((tendsto_pi_nhds.1 (hall k) i).prodMk_nhds (tendsto_pi_nhds.1 (hall (k + 1)) i)))
  rw [h₀, sub_zero] at h₂
  refine sub_le_iff_le_add.1 (le_of_tendsto_of_tendsto h₁ h₂ (hk.mono fun t ht => ?_))
  subst ht
  exact hp.isBest (t + k) a

end Limits

section Changing

variable {G : StrategicGame N ℝ} [∀ i, TopologicalSpace (G.strategy i)]
  {u : ℕ → G.Profile → N → ℝ} {c : ℕ → ∀ i, G.strategy i → G.strategy i → ℝ}
  {d : ∀ i, G.strategy i → G.strategy i → ℝ} {p : ℕ → G.Profile} {m : ℕ → N} {σ : G.Profile}

/-- **Changing payoffs and costs.** If the play converges, and the payoffs and the costs converge
too, then the limit is an equilibrium with costs. No potential is necessary.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), Lemma 7, for
two players with special payoffs. -/
theorem IsCostlyPlay.isEquilibriumWithCosts_of_tendsto (hp : IsCostlyPlay u c p m)
    (hu : ∀ i τ, Tendsto (fun q : ℕ × G.Profile => u q.1 q.2 i) (atTop ×ˢ 𝓝 τ) (𝓝 (G.payoff τ i)))
    (hc : ∀ i a b, Tendsto (fun q : ℕ × G.strategy i × G.strategy i => c q.1 i q.2.1 q.2.2)
      (atTop ×ˢ 𝓝 (a, b)) (𝓝 (d i a b)))
    (h₀ : ∀ i a, d i a a = 0) (hm : ∀ j, ∃ᶠ t in atTop, m t = j)
    (hσ : Tendsto p atTop (𝓝 σ)) : G.IsEquilibriumWithCosts d σ := by
  intro i a
  have hσ' : Tendsto (fun t => p (t + 1)) atTop (𝓝 σ) := hσ.comp (tendsto_add_atTop_nat 1)
  have hi := tendsto_pi_nhds.1 hσ i
  have h₁ : Tendsto (fun t => u t (update (p t) i a) i - c t i (p t i) a) atTop
      (𝓝 (G.payoff (deviate σ i a) i - d i (σ i) a)) :=
    ((hu i _).comp (tendsto_id.prodMk (hσ.update i tendsto_const_nhds))).sub
      ((hc i _ _).comp (tendsto_id.prodMk (hi.prodMk_nhds tendsto_const_nhds)))
  have h₂ : Tendsto (fun t => u t (p (t + 1)) i - c t i (p t i) (p (t + 1) i)) atTop
      (𝓝 (G.payoff σ i - d i (σ i) (σ i))) :=
    ((hu i _).comp (tendsto_id.prodMk hσ')).sub
      ((hc i _ _).comp (tendsto_id.prodMk (hi.prodMk_nhds (tendsto_pi_nhds.1 hσ' i))))
  rw [h₀, sub_zero] at h₂
  refine sub_le_iff_le_add.1 (le_of_tendsto_of_tendsto_of_frequently h₁ h₂ ((hm i).mono ?_))
  rintro t rfl
  exact hp.isBest t a

end Changing

end

end GameTheoryLib.StrategicGame

namespace GameTheoryLib.ConstrainedGame

public section

open Filter Topology

variable {N : Type*} {E : N → Type*} [DecidableEq N] [∀ i, NormedAddCommGroup (E i)]
  [∀ i, NormedSpace ℝ (E i)] {G : ConstrainedGame N E ℝ}

/-- **Quadratic costs do not matter in the end.** Suppose that the payoffs are concave in the own
action and that the costs are at most `K` times the squared distance. Then the equilibria with costs
are the Nash equilibria. -/
theorem isEquilibriumWithCosts_iff {c : ∀ i, G.actions i → G.actions i → ℝ}
    {σ : ∀ i, G.actions i} {K : ℝ} (hc : ∀ i a b, 0 ≤ c i a b)
    (hK : ∀ i a b, c i a b ≤ K * dist a b ^ 2)
    (hconc : ∀ i, ConcaveOn ℝ (G.actions i) (G.ownPayoff (fun j => (σ j).val) i)) :
    G.toStrategicGame.IsEquilibriumWithCosts c σ ↔ G.toStrategicGame.IsNashEquilibrium σ := by
  refine ⟨fun h i (a : G.actions i) => ?_, fun h => h.isEquilibriumWithCosts hc⟩
  have hdev (b : G.actions i) : G.toStrategicGame.payoff (StrategicGame.deviate σ i b) i =
      G.ownPayoff (fun j => (σ j).val) i b := by
    change G.payoff _ i = G.payoff _ i
    congr 1
    exact funext (Function.apply_update (fun j (b : G.actions j) => b.val) σ i b)
  have hself : G.toStrategicGame.payoff σ i = G.ownPayoff (fun j => (σ j).val) i (σ i).val := by
    refine Eq.trans ?_ (hdev (σ i))
    rw [StrategicGame.deviate_eq_self (G := G.toStrategicGame) (σ := σ)]
  -- Move only the fraction `s` of the way.
  have hs (s : ℝ) (hs₀ : 0 < s) (hs₁ : s ≤ 1) :
      G.toStrategicGame.payoff (StrategicGame.deviate σ i a) i - G.toStrategicGame.payoff σ i ≤
        s * (K * dist (σ i) a ^ 2) := by
    have hmem := (hconc i).1 (σ i).2 a.2 (sub_nonneg.2 hs₁) hs₀.le (sub_add_cancel 1 s)
    have h₁ := h i ⟨_, hmem⟩
    have h₂ := hK i (σ i) ⟨_, hmem⟩
    have h₃ := (hconc i).2 (σ i).2 a.2 (sub_nonneg.2 hs₁) hs₀.le (sub_add_cancel 1 s)
    have hd : dist (σ i) (⟨_, hmem⟩ : G.actions i) = s * dist (σ i) a := by
      have hv : (σ i).val - ((1 - s) • (σ i).val + s • a.val) = s • ((σ i).val - a.val) := by module
      rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm, hv, norm_smul,
        Real.norm_of_nonneg hs₀.le]
    rw [hdev, hself] at h₁ ⊢
    rw [hd] at h₂
    simp only [smul_eq_mul] at h₃
    refine le_of_mul_le_mul_left ?_ hs₀
    linarith
  have hlim : Tendsto (fun s : ℝ => s * (K * dist (σ i) a ^ 2)) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((continuous_mul_const (K * dist (σ i) a ^ 2)).tendsto 0).mono_left
      nhdsWithin_le_nhds
  refine sub_nonpos.1 (ge_of_tendsto hlim ?_)
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with s hs' using hs s hs'.1 hs'.2

/-- **All limits of the play are Nash equilibria** if the payoffs are concave in the own action and
a change costs `κ` times the squared distance with `κ > 0`. -/
theorem isNashEquilibrium_of_mapClusterPt {κ : ℝ} (hκ : 0 < κ) {p : ℕ → G.toStrategicGame.Profile}
    {m : ℕ → N} (hp : StrategicGame.IsCostlyPlay (fun _ => G.toStrategicGame.payoff)
      (fun _ i (a b : G.actions i) => κ * dist a b ^ 2) p m)
    {Φ : G.toStrategicGame.Profile → ℝ} (hΦ : G.toStrategicGame.IsExactPotential Φ) {M : ℝ}
    (hM : ∀ σ, Φ σ ≤ M) (hu : ∀ i, Continuous fun x => G.payoff x i) {B : ℕ}
    (hB : ∀ t j, ∃ k < B, m (t + k) = j)
    (hconc : ∀ (σ : G.toStrategicGame.Profile) i,
      ConcaveOn ℝ (G.actions i) (G.ownPayoff (fun j => (σ j).val) i))
    {σ : ∀ i, G.actions i} (hσ : MapClusterPt σ atTop (fun t i => (p t i : G.actions i))) :
    G.toStrategicGame.IsNashEquilibrium σ := by
  let _ (i : N) : PseudoMetricSpace (G.toStrategicGame.strategy i) :=
    inferInstanceAs (PseudoMetricSpace (G.actions i))
  have hz (i : N) (a : G.actions i) : κ * dist a a ^ 2 = 0 := by simp
  refine (isEquilibriumWithCosts_iff (fun i a b => by positivity) (fun i a b => le_rfl)
    (hconc σ)).1 (hp.isEquilibriumWithCosts_of_mapClusterPt hΦ (fun i a => ?_)
      (fun i a b => by positivity) hM (fun ε hε => ⟨κ * ε ^ 2, by positivity, fun i a b h => ?_⟩)
      (fun i => (hu i).comp (continuous_pi fun j => continuous_subtype_val.comp
        (continuous_apply j))) (fun i => ?_) hB hσ)
  · exact hz i a
  · gcongr
    exact h
  · exact continuous_const.mul ((continuous_fst.dist continuous_snd).pow 2)

end

end GameTheoryLib.ConstrainedGame
