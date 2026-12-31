module

public import GameTheoryLib.NormalForm.Correlated
public import GameTheoryLib.NormalForm.SupermodularRationalizable

import GameTheoryLib.NormalForm.Existence
import Mathlib.Algebra.Order.Group.Indicator
import Mathlib.Tactic.Linarith

/-!
# Correlated equilibria only use rationalizable actions

In a correlated equilibrium, each action is a best reply to the belief that the player has after the
recommendation of this action. So only actions that are rationalizable by correlated beliefs come up
(`IsCorrelatedEquilibrium.mem_correlatedRationalizable`).

If each player has only one such action, then there is only one correlated equilibrium
(`isCorrelatedEquilibrium_iff_eq_single`). This holds for finite games that can be solved by strict
dominance, and for supermodular games with only one pure equilibrium.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), Section
1.4.4.2, for the prisoner's dilemma.
-/

namespace GameTheoryLib.StrategicGame

public section

open Convexity MathlibExtras

variable {N : Type*} [DecidableEq N] {G : StrategicGame N ℝ} {μ : StdSimplex ℝ G.Profile}

/-- **Only rationalizable actions are recommended.** If a profile has a positive probability in a
correlated equilibrium, then all its actions are rationalizable by correlated beliefs. -/
theorem IsCorrelatedEquilibrium.mem_correlatedRationalizable (h : G.IsCorrelatedEquilibrium μ)
    {s : G.Profile} (hs : 0 < μ.weights s) (i : N) : s i ∈ G.correlatedRationalizable i := by
  classical
  refine ⟨fun j => {a | ∃ s : G.Profile, 0 < μ.weights s ∧ s j = a}, ?_, s, hs, rfl⟩
  rintro j _ ⟨r, hr, rfl⟩
  -- The belief of the player after the recommendation of `r j`.
  let E : Set G.Profile := {s | s j = r j}
  have hmul := eventWeight_mul_iConvexComb_condOn μ E
  have hE : 0 < eventWeight μ E := by
    refine hr.trans_le ?_
    rw [← iConvexComb_weights_single, eventWeight]
    refine iConvexComb_mono fun s _ => ?_
    rw [StdSimplex.weights_single, Finsupp.single_apply]
    split_ifs with hs
    · rw [Set.indicator_of_mem (show s ∈ E from congrFun hs j)]
    · exact Set.indicator_nonneg (fun _ _ => zero_le_one) s
  have hsupp (s : G.Profile) (hs : 0 < (condOn μ E).weights s) : 0 < μ.weights s ∧ s ∈ E := by
    have h₁ := hmul fun s' => (StdSimplex.single (R := ℝ) s').weights s
    rw [iConvexComb_weights_single] at h₁
    have h₂ := h₁ ▸ mul_pos hE hs
    by_cases hsE : s ∈ E
    · refine ⟨h₂.trans_le ?_, hsE⟩
      rw [← iConvexComb_weights_single μ s]
      exact iConvexComb_mono fun s' _ =>
        Set.indicator_le_self' (fun _ _ => StdSimplex.weights_nonneg _) s'
    · refine absurd h₂ (not_lt.2 (le_of_eq ((iConvexComb_congr fun s' _ => ?_).trans
        (iConvexComb_const μ 0))))
      by_cases hs' : s' ∈ E
      · rw [Set.indicator_of_mem hs', StdSimplex.weights_single,
          Finsupp.single_eq_of_ne fun h : s = s' => hsE (h ▸ hs')]
      · exact Set.indicator_of_notMem hs' _
  refine ⟨condOn μ E, fun s hs k => ⟨s, (hsupp s hs).1, rfl⟩, fun b => ?_⟩
  have h₁ := (G.isCorrelatedEquilibrium_iff μ).1 h j (r j) b
  rw [← hmul, mul_nonneg_iff_of_pos_left hE, iConvexComb_sub, sub_nonneg] at h₁
  refine h₁.trans_eq (iConvexComb_congr fun s hs => ?_)
  have h₂ : s j = r j := (hsupp s (lt_of_le_of_ne ((condOn μ E).weights_nonneg s)
    (Ne.symm hs))).2
  rw [← h₂, deviate_eq_self]

variable {z : G.Profile}

/-- If each player has at most one action that is rationalizable by correlated beliefs, then each
correlated equilibrium always recommends these actions. -/
theorem IsCorrelatedEquilibrium.eq_single (h : G.IsCorrelatedEquilibrium μ)
    (hz : ∀ i, G.correlatedRationalizable i ⊆ {z i}) : μ = .single z := by
  classical
  have h₀ (s : G.Profile) (hs : s ≠ z) : μ.weights s = 0 := by
    by_contra hne
    exact hs (funext fun i => hz i (h.mem_correlatedRationalizable
      (lt_of_le_of_ne (μ.weights_nonneg s) (Ne.symm hne)) i))
  have h₁ : μ.weights = Finsupp.single z (μ.weights z) := by
    ext s
    rcases eq_or_ne s z with rfl | hs
    · rw [Finsupp.single_eq_same]
    · rw [h₀ s hs, Finsupp.single_eq_of_ne hs]
  have h₂ := μ.total
  rw [h₁, Finsupp.sum_single_index rfl] at h₂
  refine StdSimplex.weights_inj.1 ?_
  rw [h₁, h₂, StdSimplex.weights_single]

/-- **Only one correlated equilibrium.** Take a finite game in which each player has at most one
action that is rationalizable by correlated beliefs. Then the profile of these actions is the only
correlated equilibrium. -/
theorem isCorrelatedEquilibrium_iff_eq_single [Finite N] [∀ i, Finite (G.strategy i)]
    (hz : ∀ i, G.correlatedRationalizable i ⊆ {z i}) :
    G.IsCorrelatedEquilibrium μ ↔ μ = .single z := by
  let := Fintype.ofFinite N
  refine ⟨fun h => h.eq_single hz, ?_⟩
  rintro rfl
  have (i : N) : Nonempty (G.strategy i) := ⟨z i⟩
  obtain ⟨p, hp⟩ := G.exists_isNashEquilibrium_mixedExtension
  have h := (G.isCorrelatedEquilibrium_independentProduct_iff p).2 hp
  exact h.eq_single hz ▸ h

/-- If strict dominance leaves only one profile, then no other action is rationalizable. -/
theorem correlatedRationalizable_subset_of_survives
    (hz : ∀ σ : G.Profile, (∀ i n, G.Survives n i (σ i)) → σ = z)
    (hz₀ : ∀ i n, G.Survives n i (z i)) (i : N) : G.correlatedRationalizable i ⊆ {z i} := by
  intro a ha
  have h := congrFun (hz (Function.update z i a) fun j n => ?_) i
  · rwa [Function.update_self] at h
  · rcases eq_or_ne j i with rfl | hj
    · rw [Function.update_self]
      exact survives_of_mem_correlatedRationalizable n ha
    · rw [Function.update_of_ne hj]
      exact hz₀ j n

/-- **Dominance solvable games.** If only one profile survives the iterated elimination of strictly
dominated actions, then it is the only correlated equilibrium.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), Section
1.4.4.2, for the prisoner's dilemma. -/
theorem IsDominanceSolvable.exists_forall_isCorrelatedEquilibrium_iff [Finite N]
    [∀ i, Finite (G.strategy i)] (hG : G.IsDominanceSolvable) :
    ∃ z, G.IsNashEquilibrium z ∧
      ∀ μ : StdSimplex ℝ G.Profile, G.IsCorrelatedEquilibrium μ ↔ μ = .single z := by
  obtain ⟨z, hz, -⟩ := existsUnique_isNashEquilibrium_of_dominanceSolvable hG
  obtain ⟨w, hw₀, hw⟩ := hG
  obtain rfl := hw z fun i n => hz.survives n i
  exact ⟨z, hz, fun μ =>
    isCorrelatedEquilibrium_iff_eq_single (correlatedRationalizable_subset_of_survives hw hw₀)⟩

variable [∀ i, CompleteLattice (G.strategy i)] [∀ i, TopologicalSpace (G.strategy i)]
  [∀ i, CompactSpace (G.strategy i)] [∀ i, ClosedIciTopology (G.strategy i)]
  [∀ i, ClosedIicTopology (G.strategy i)]

/-- **Supermodular games.** All profiles that come up in correlated equilibria lie between two pure
Nash equilibria. -/
theorem IsSupermodular.exists_isNashEquilibrium_bounds_correlated (hG : G.IsSupermodular)
    (hc : ∀ (σ : G.Profile) (i : N),
      UpperSemicontinuous fun a : G.strategy i => G.payoff (deviate σ i a) i) :
    ∃ σ τ, G.IsNashEquilibrium σ ∧ G.IsNashEquilibrium τ ∧ ∀ μ : StdSimplex ℝ G.Profile,
      G.IsCorrelatedEquilibrium μ → ∀ s, 0 < μ.weights s → σ ≤ s ∧ s ≤ τ := by
  obtain ⟨σ, τ, hσ, hτ, h⟩ := hG.exists_isNashEquilibrium_bounds_rationalizable hc
  exact ⟨σ, τ, hσ, hτ, fun μ hμ s hs =>
    ⟨fun i => (h i _ (hμ.mem_correlatedRationalizable hs i)).1,
      fun i => (h i _ (hμ.mem_correlatedRationalizable hs i)).2⟩⟩

/-- If a supermodular game has only one pure equilibrium, then it is also the only correlated
equilibrium. The sets of actions can be infinite. -/
theorem IsSupermodular.isCorrelatedEquilibrium_iff_eq_single (hG : G.IsSupermodular)
    (hc : ∀ (σ : G.Profile) (i : N),
      UpperSemicontinuous fun a : G.strategy i => G.payoff (deviate σ i a) i)
    (hz₀ : G.IsNashEquilibrium z) (hz : ∀ σ, G.IsNashEquilibrium σ → σ = z) :
    G.IsCorrelatedEquilibrium μ ↔ μ = .single z := by
  refine ⟨fun h => h.eq_single (hG.correlatedRationalizable_subset hc hz), ?_⟩
  rintro rfl i f
  simpa only [iConvexComb_single, add_zero] using hz₀ i (f (z i))

end

end GameTheoryLib.StrategicGame
