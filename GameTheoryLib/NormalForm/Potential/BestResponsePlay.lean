module

public import GameTheoryLib.NormalForm.Potential.BestResponse
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.Separation.Hausdorff

import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.UniformSpace.Real

/-!
# Best replies in turns with a continuous potential

One player after the other changes to the best response. No player waits longer than a fixed number
of steps. Suppose that the action sets are compact, there is a continuous best-response potential,
and best responses are unique. Then all limits of the play are pure Nash equilibria. In particular,
the potential converges to its value at an equilibrium, and the play converges if there is only one
equilibrium.

For finite games, `BestResponse.lean` shows that best-response play stops.
-/

namespace GameTheoryLib.StrategicGame

public section

open Filter Function Topology

variable {N U : Type*} [DecidableEq N]

section Defs

variable [LE U] (G : StrategicGame N U)

/-- In step `t`, the player `m t` changes to a best response, and the other players do not change.
In every `B` steps, each player has a turn. -/
structure IsTurnPlay (p : ℕ → G.Profile) (m : ℕ → N) (B : ℕ) : Prop where
  /-- The player in turn chooses a best response. -/
  isBestResponse : ∀ t, G.IsBestResponse (p t) (m t) (p (t + 1) (m t))
  /-- The other players do not change. -/
  stay : ∀ t, ∀ j ≠ m t, p (t + 1) j = p t j
  /-- Nobody waits too long. -/
  exists_turn : ∀ t j, ∃ k < B, m (t + k) = j

end Defs

/-- With an ultrafilter, one of finitely many cases always holds. -/
private theorem exists_eventually {ι K : Type*} [Finite K] (F : Ultrafilter ι) {q : K → ι → Prop}
    (h : ∀ᶠ t in F, ∃ k, q k t) : ∃ k, ∀ᶠ t in F, q k t := by
  by_contra! hn
  have h' : ∀ᶠ t in F, ∀ k, ¬ q k t :=
    eventually_all.2 hn
  obtain ⟨t, ⟨k, hk⟩, ht⟩ := (h.and h').exists
  exact ht k hk

variable [LE U] {G : StrategicGame N U} {Φ : G.Profile → ℝ} {p : ℕ → G.Profile} {m : ℕ → N}
  {B : ℕ}

private theorem IsTurnPlay.eq_deviate (hp : G.IsTurnPlay p m B) (t : ℕ) :
    p (t + 1) = deviate (p t) (m t) (p (t + 1) (m t)) := by
  funext j
  rcases eq_or_ne j (m t) with rfl | hj
  · simp
  · rw [deviate, update_of_ne hj, hp.stay t j hj]

/-- The potential does not decrease. -/
theorem IsTurnPlay.monotone_potential (hp : G.IsTurnPlay p m B)
    (hΦ : G.IsBestResponsePotential Φ) : Monotone fun t => Φ (p t) :=
  monotone_nat_of_le_succ fun t => by
    have h := (hΦ _ _ _).1 (hp.isBestResponse t) (p t (m t))
    rwa [deviate_eq_self, ← hp.eq_deviate] at h

variable [Finite N] [∀ i, TopologicalSpace (G.strategy i)] [∀ i, CompactSpace (G.strategy i)]
  [∀ i, T2Space (G.strategy i)]

/-- **All limits of the play are pure Nash equilibria.** -/
theorem IsTurnPlay.isNashEquilibrium_of_mapClusterPt (hp : G.IsTurnPlay p m B)
    (hΦ : G.IsBestResponsePotential Φ) (hc : Continuous Φ)
    (huniq : ∀ σ i (a b : G.strategy i), G.IsBestResponse σ i a → G.IsBestResponse σ i b → a = b)
    {σ : G.Profile} (hσ : MapClusterPt σ atTop p) : G.IsNashEquilibrium σ := by
  obtain ⟨F, hF, hlim⟩ := mapClusterPt_iff_ultrafilter.1 hσ
  -- The potential converges.
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, Tendsto (fun t => Φ (p t)) atTop (𝓝 ℓ) := by
    refine ⟨_, tendsto_atTop_ciSup (hp.monotone_potential hΦ) ?_⟩
    exact (isCompact_range hc).bddAbove.mono (Set.range_comp_subset_range p Φ)
  have hshift (k : ℕ) : Tendsto (fun t => t + k) F atTop :=
    (tendsto_add_atTop_nat k).mono_left hF
  have hval {k : ℕ} {τ : G.Profile} (hτ : Tendsto (fun t => p (t + k)) F (𝓝 τ)) : Φ τ = ℓ :=
    tendsto_nhds_unique ((hc.tendsto τ).comp hτ) (hℓ.comp (hshift k))
  -- One step from the limit does not change the limit.
  have hstep {k : ℕ} (hk : Tendsto (fun t => p (t + k)) F (𝓝 σ)) {j : N}
      (hj : ∀ᶠ t in F, m (t + k) = j) :
      G.IsBestResponse σ j (σ j) ∧ Tendsto (fun t => p (t + (k + 1))) F (𝓝 σ) := by
    obtain ⟨τ, -, hτ⟩ := isCompact_univ.ultrafilter_le_nhds (F.map fun t => p (t + (k + 1)))
      (by simp)
    have hτ : Tendsto (fun t => p (t + (k + 1))) F (𝓝 τ) := hτ
    have hle (b : G.strategy j) : Φ (deviate σ j b) ≤ ℓ := by
      rw [← hval hτ]
      refine le_of_tendsto_of_tendsto
        (((hc.comp (continuous_id.update j continuous_const)).tendsto σ).comp hk)
        ((hc.tendsto τ).comp hτ) (hj.mono fun t ht => ?_)
      subst ht
      have h := (hΦ _ _ _).1 (hp.isBestResponse (t + k)) b
      rwa [← hp.eq_deviate] at h
    have hτ' : τ = deviate σ j (τ j) := by
      funext l
      rcases eq_or_ne l j with rfl | hl
      · simp
      · rw [deviate, update_of_ne hl]
        refine tendsto_nhds_unique ((continuous_apply l).tendsto τ |>.comp hτ)
          (((continuous_apply l).tendsto σ |>.comp hk).congr' (hj.mono fun t ht => ?_))
        exact (hp.stay (t + k) l (ht ▸ hl)).symm
    have h₁ : G.IsBestResponse σ j (σ j) :=
      (hΦ _ _ _).2 fun b => (hle b).trans_eq (by rw [deviate_eq_self, hval hk])
    have h₂ : G.IsBestResponse σ j (τ j) :=
      (hΦ _ _ _).2 fun b => (hle b).trans_eq (by rw [← hτ', hval hτ])
    refine ⟨h₁, ?_⟩
    rwa [hτ', huniq σ j _ _ h₂ h₁, deviate_eq_self] at hτ
  have hall (k : ℕ) : Tendsto (fun t => p (t + k)) F (𝓝 σ) := by
    induction k with
    | zero => exact hlim
    | succ k ih =>
      obtain ⟨j, hj⟩ := exists_eventually F (q := fun j t => m (t + k) = j)
        (Eventually.of_forall fun t => ⟨_, rfl⟩)
      exact (hstep ih hj).2
  -- Each player has a turn close to the limit.
  rw [isNashEquilibrium_iff_isBestResponse]
  intro j
  obtain ⟨k, hk⟩ := exists_eventually F (q := fun (k : Fin B) t => m (t + k) = j)
    (Eventually.of_forall fun t => by
      obtain ⟨k, hk, h⟩ := hp.exists_turn t j
      exact ⟨⟨k, hk⟩, h⟩)
  exact (hstep (hall k) hk).1

/-- **A continuous function that has the same value at all equilibria converges to this value.** -/
theorem IsTurnPlay.tendsto_of_forall_eq (hp : G.IsTurnPlay p m B)
    (hΦ : G.IsBestResponsePotential Φ) (hc : Continuous Φ)
    (huniq : ∀ σ i (a b : G.strategy i), G.IsBestResponse σ i a → G.IsBestResponse σ i b → a = b)
    {X : Type*} [TopologicalSpace X] {g : G.Profile → X} (hg : Continuous g) {c : X}
    (hc' : ∀ σ, G.IsNashEquilibrium σ → g σ = c) :
    Tendsto (fun t => g (p t)) atTop (𝓝 c) := by
  rw [tendsto_iff_ultrafilter]
  intro F hF
  obtain ⟨σ, -, hσ⟩ := isCompact_univ.ultrafilter_le_nhds (F.map p) (by simp)
  have hσ : Tendsto p F (𝓝 σ) := hσ
  rw [← hc' σ (hp.isNashEquilibrium_of_mapClusterPt hΦ hc huniq
    (mapClusterPt_iff_ultrafilter.2 ⟨F, hF, hσ⟩))]
  exact (hg.tendsto σ).comp hσ

/-- **If there is only one equilibrium, then the play converges to it.** -/
theorem IsTurnPlay.tendsto_of_unique (hp : G.IsTurnPlay p m B)
    (hΦ : G.IsBestResponsePotential Φ) (hc : Continuous Φ)
    (huniq : ∀ σ i (a b : G.strategy i), G.IsBestResponse σ i a → G.IsBestResponse σ i b → a = b)
    {σ : G.Profile} (hσ : ∀ τ, G.IsNashEquilibrium τ → τ = σ) : Tendsto p atTop (𝓝 σ) :=
  hp.tendsto_of_forall_eq hΦ hc huniq continuous_id hσ

end

end GameTheoryLib.StrategicGame
