module

public import GameTheoryLib.Coalitional.RandomProposer
public import GameTheoryLib.Coalitional.VotingGame

import GameTheoryLib.MathlibExtras.FiniteMixture
import Mathlib.Analysis.Convex.Integral
import Mathlib.Tactic.Linarith

/-!
# Random proposers who are patient

This file continues `RandomProposer`. All members are completely patient, so all discount factors
are one. We compare the equilibria with the core. An outcome is in the core if no winning coalition
strictly prefers another outcome (`IsCoreOutcome`).

If all members always propose the same outcome of the core, then this is an equilibrium
(`isNoDelayEquilibrium_dirac`). There are no other equilibria in two cases:

* some member with a positive chance to propose has a veto (`isNoDelayEquilibrium_iff_of_hasVeto`);
* the outcomes are an interval, any two winning coalitions have a common member, and each member has
  a positive chance to propose (`isNoDelayEquilibrium_iff_of_interval`).

The source allows that some members never propose, and it does not ask for a positive chance. Then
the result is false. See `Examples.Coalitional.SilentMember`.

**Proof.** Suppose that the result is not certain. The mean of the result is strictly better than a
new period for each member, and it is accepted. So each member who can propose expects strictly
more from the own proposals than from a new period. But some member with a positive chance
never gets less than the value of a new period. This is a contradiction.

Reference: Banks, *Strategic Aspects of Political Systems*, in *Handbook of Game Theory* 3 (2002),
ch. 59, §4, Proposition 10 (b) (Banks and Duggan 2000).
-/

namespace GameTheoryLib.RandomProposer

public section

open MeasureTheory Set

variable {N E : Type*}

/-- Outcome `x` is in the core: no winning coalition prefers another outcome in `X`.

Reference: Banks, *Strategic Aspects of Political Systems* (2002), §2. -/
@[expose]
def IsCoreOutcome (G : CoalitionalGame N ℝ) (X : Set E) (u : N → E → ℝ) (x : E) : Prop :=
  x ∈ X ∧ ∀ y ∈ X, ¬ G.Defeats u y x

variable [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Set E} {u : N → E → ℝ}
  {G : CoalitionalGame N ℝ}

/-- No other outcome is as good as an outcome of the core for a winning coalition. -/
private theorem IsCoreOutcome.eq_of_mem (hX : Convex ℝ X) (hu : ∀ i, StrictConcaveOn ℝ X (u i))
    {x : E} (hx : IsCoreOutcome G X u x) {y : E} (hy : y ∈ acceptable G X u fun i => u i x) :
    y = x := by
  by_contra hne
  obtain ⟨hyX, S, hS, h⟩ := hy
  refine hx.2 ((2⁻¹ : ℝ) • y + (2⁻¹ : ℝ) • x) (hX hyX hx.1 (by norm_num) (by norm_num)
    (by norm_num)) ⟨S, hS, fun i hi => ?_⟩
  have h₁ := (hu i).2 hyX hx.1 hne (show (0 : ℝ) < 2⁻¹ by norm_num)
    (show (0 : ℝ) < 2⁻¹ by norm_num) (by norm_num)
  have h₂ : u i x ≤ u i y := h i hi
  simp only [smul_eq_mul] at h₁
  linarith

variable [Fintype N] [MeasurableSpace E] {μ : N → ℝ} {π : N → Measure E}

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
private theorem expectedUtility_dirac [MeasurableSingletonClass E] (hμ₁ : ∑ i, μ i = 1) (x : E) :
    expectedUtility u μ (fun _ => Measure.dirac x) = fun i => u i x := by
  ext i
  simp only [expectedUtility, integral_dirac, ← Finset.sum_mul, hμ₁, one_mul]

/-- **The core gives equilibria.** All members are patient. If all of them always propose the same
outcome of the core, then this is an equilibrium.

Reference: Banks, *Strategic Aspects of Political Systems* (2002), Proposition 10 (b). -/
theorem isNoDelayEquilibrium_dirac [MeasurableSingletonClass E] (hX : Convex ℝ X)
    (hu : ∀ i, StrictConcaveOn ℝ X (u i)) (hG : ∃ S, G.worth S = 1) (hμ₁ : ∑ i, μ i = 1) {x : E}
    (hx : IsCoreOutcome G X u x) :
    IsNoDelayEquilibrium G X u (fun _ => 1) μ fun _ => Measure.dirac x := by
  obtain ⟨S, hS⟩ := hG
  have h := expectedUtility_dirac (u := u) hμ₁ x
  refine ⟨fun i => inferInstance, fun i => ?_, fun i => ?_, fun i => ?_⟩ <;>
    simp only [h, one_mul, ae_dirac_eq, Filter.eventually_pure]
  · exact ⟨hx.1, S, hS, fun i _ => le_rfl⟩
  · exact fun y hy => (congrArg (u i) (hx.eq_of_mem hX hu hy)).le
  · exact le_refl (u i x)

variable [FiniteDimensional ℝ E] [BorelSpace E]

private theorem integrable_of_ae_mem {F : Type*} [NormedAddCommGroup F] (hXc : IsCompact X)
    {ν : Measure E} [IsFiniteMeasure ν] (hν : ∀ᵐ x ∂ν, x ∈ X) {f : E → F}
    (hf : ContinuousOn f X) : Integrable f ν := by
  have h := hf.integrableOn_compact (μ := ν) hXc
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hν] at h

/-- If a member with a positive chance to propose never gets less than the value of a new period,
then the result is certain. -/
private theorem exists_eq_dirac (hXc : IsCompact X) (hX : Convex ℝ X)
    (hc : ∀ i, ContinuousOn (u i) X) (hu : ∀ i, StrictConcaveOn ℝ X (u i)) (hμ : ∀ i, 0 ≤ μ i)
    (hμ₁ : ∑ i, μ i = 1) (h : IsNoDelayEquilibrium G X u (fun _ => 1) μ π) {k : N} (hk : 0 < μ k)
    (hkA : ∀ y ∈ acceptable G X u (expectedUtility u μ π), expectedUtility u μ π k ≤ u k y) :
    ∃ x ∈ X, (expectedUtility u μ π = fun i => u i x) ∧ ∀ j, 0 < μ j → π j = Measure.dirac x := by
  have hprob := h.isProbabilityMeasure
  have hmem := h.ae_mem
  have hle := h.ae_le
  simp only [one_mul] at hmem hle
  have hmemX (j : N) : ∀ᵐ x ∂π j, x ∈ X := (hmem j).mono fun x hx => hx.1
  have hint (i j : N) : Integrable (u i) (π j) := integrable_of_ae_mem hXc (hmemX j) (hc i)
  let ρ : Measure E := ∑ j, ENNReal.ofReal (μ j) • π j
  have hρ : IsProbabilityMeasure ρ := MathlibExtras.isProbabilityMeasure_sum_smul hμ hμ₁
  have hρX : ∀ᵐ x ∂ρ, x ∈ X := MathlibExtras.ae_sum_smul_iff.2 fun j _ => hmemX j
  have hval (i : N) : ∫ x, u i x ∂ρ = expectedUtility u μ π i :=
    MathlibExtras.integral_sum_smul hμ (hint i)
  have hid : Integrable (fun x => x) ρ := integrable_of_ae_mem hXc hρX continuousOn_id
  have hmean : ∫ x, x ∂ρ ∈ X := hX.integral_mem hXc.isClosed hρX hid
  have hjensen (i : N) : expectedUtility u μ π i ≤ u i (∫ x, x ∂ρ) := by
    rw [← hval]
    exact (hu i).concaveOn.le_map_integral (hc i) hXc.isClosed hρX hid
      (integrable_of_ae_mem hXc hρX (hc i))
  have hdich := (hu k).ae_eq_const_or_lt_map_average (hc k) hXc.isClosed hρX hid
    (integrable_of_ae_mem hXc hρX (hc k))
  simp only [average_eq_integral] at hdich
  rcases hdich with hconst | hlt
  · have hj (j : N) (hj : 0 < μ j) : π j = Measure.dirac (∫ x, x ∂ρ) :=
      MathlibExtras.eq_dirac_of_ae_eq (MathlibExtras.ae_sum_smul_iff.1 hconst j hj)
    refine ⟨_, hmean, funext fun i => ?_, hj⟩
    rw [← hval, MathlibExtras.eq_dirac_of_ae_eq hconst, integral_dirac]
    simp
  · rw [hval] at hlt
    exfalso
    have hmeanA : ∫ x, x ∂ρ ∈ acceptable G X u (expectedUtility u μ π) := by
      obtain ⟨x, -, S, hS, -⟩ := (hmem k).exists
      exact ⟨hmean, S, hS, fun i _ => hjensen i⟩
    have h₁ (j : N) : expectedUtility u μ π k ≤ ∫ x, u k x ∂π j := by
      have := integral_mono_ae (integrable_const _) (hint k j) ((hmem j).mono fun x hx => hkA x hx)
      simpa using this
    have h₂ : expectedUtility u μ π k < ∫ x, u k x ∂π k := by
      refine hlt.trans_le ?_
      have := integral_mono_ae (integrable_const _) (hint k k)
        ((hle k).mono fun x hx => hx _ hmeanA)
      simpa using this
    have h₃ : ∑ j, μ j * expectedUtility u μ π k < ∑ j, μ j * ∫ x, u k x ∂π j :=
      Finset.sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left (h₁ j) (hμ j))
        ⟨k, Finset.mem_univ k, mul_lt_mul_of_pos_left h₂ hk⟩
    rw [← Finset.sum_mul, hμ₁, one_mul] at h₃
    exact lt_irrefl _ h₃

/-- The last step of both theorems. Each winning coalition has a member with a positive chance to
propose. -/
private theorem exists_isCoreOutcome (hXc : IsCompact X) (hX : Convex ℝ X)
    (hc : ∀ i, ContinuousOn (u i) X) (hu : ∀ i, StrictConcaveOn ℝ X (u i)) (hμ : ∀ i, 0 ≤ μ i)
    (hμ₁ : ∑ i, μ i = 1) (h : IsNoDelayEquilibrium G X u (fun _ => 1) μ π)
    (hS : ∀ S, G.worth S = 1 → ∃ i ∈ S, 0 < μ i) {k : N} (hk : 0 < μ k)
    (hkA : ∀ y ∈ acceptable G X u (expectedUtility u μ π), expectedUtility u μ π k ≤ u k y) :
    ∃ x, IsCoreOutcome G X u x ∧ ∀ i, π i = Measure.dirac x := by
  obtain ⟨x, hx, hval, hj⟩ := exists_eq_dirac hXc hX hc hu hμ hμ₁ h hk hkA
  have hcore : IsCoreOutcome G X u x := by
    refine ⟨hx, fun y hy => ?_⟩
    rintro ⟨S, hSw, hlt⟩
    obtain ⟨i, hi, hμi⟩ := hS S hSw
    have h₁ := h.ae_le i
    simp only [one_mul, hval, hj i hμi, ae_dirac_eq, Filter.eventually_pure] at h₁
    exact (h₁ y ⟨hy, S, hSw, fun j hj => (hlt j hj).le⟩).not_gt (hlt i hi)
  refine ⟨x, hcore, fun i => ?_⟩
  have := h.isProbabilityMeasure i
  have h₁ := h.ae_mem i
  simp only [one_mul, hval] at h₁
  exact MathlibExtras.eq_dirac_of_ae_eq (h₁.mono fun y hy => hcore.eq_of_mem hX hu hy)

/-- **Patient members and a veto.** All members are patient, and a member with a positive chance to
propose has a veto. Then in each equilibrium, all members always propose the same outcome, and it is
in the core.

Reference: Banks, *Strategic Aspects of Political Systems* (2002), Proposition 10 (b), for
collegial rules. The source does not ask that the member can propose. -/
theorem isNoDelayEquilibrium_iff_of_hasVeto (hXc : IsCompact X) (hX : Convex ℝ X)
    (hc : ∀ i, ContinuousOn (u i) X) (hu : ∀ i, StrictConcaveOn ℝ X (u i))
    (hG : ∃ S, G.worth S = 1) (hμ : ∀ i, 0 ≤ μ i) (hμ₁ : ∑ i, μ i = 1) {k : N}
    (hveto : G.HasVeto k) (hk : 0 < μ k) :
    IsNoDelayEquilibrium G X u (fun _ => 1) μ π ↔
      ∃ x, IsCoreOutcome G X u x ∧ ∀ i, π i = Measure.dirac x := by
  have hmem (S : Finset N) (hS : G.worth S = 1) : k ∈ S := by
    by_contra h
    exact zero_ne_one ((hveto S h).symm.trans hS)
  constructor
  · intro h
    refine exists_isCoreOutcome hXc hX hc hu hμ hμ₁ h (fun S hS => ⟨k, hmem S hS, hk⟩) hk ?_
    rintro y ⟨-, S, hS, hy⟩
    exact hy k (hmem S hS)
  · rintro ⟨x, hx, hπ⟩
    rw [show π = fun _ => Measure.dirac x from funext hπ]
    exact isNoDelayEquilibrium_dirac hX hu hG hμ₁ hx

/-- **Patient members on an interval.** All members are patient, each of them has a positive chance
to propose, and any two winning coalitions have a common member. The outcomes are an interval. Then
in each equilibrium, all members always propose the same outcome, and it is in the core.

Reference: Banks, *Strategic Aspects of Political Systems* (2002), Proposition 10 (b), for one
dimension. The source does not ask that all members can propose. -/
theorem isNoDelayEquilibrium_iff_of_interval {X : Set ℝ} {u : N → ℝ → ℝ} {π : N → Measure ℝ}
    (hXc : IsCompact X) (hX : Convex ℝ X) (hc : ∀ i, ContinuousOn (u i) X)
    (hu : ∀ i, StrictConcaveOn ℝ X (u i)) (hG : ∃ S, G.worth S = 1)
    (hmeet : ∀ S T, G.worth S = 1 → G.worth T = 1 → ∃ i ∈ S, i ∈ T) (hμ : ∀ i, 0 < μ i)
    (hμ₁ : ∑ i, μ i = 1) :
    IsNoDelayEquilibrium G X u (fun _ => 1) μ π ↔
      ∃ x, IsCoreOutcome G X u x ∧ ∀ i, π i = Measure.dirac x := by
  constructor
  · intro h
    let A := acceptable G X u (expectedUtility u μ π)
    -- The set of accepted proposals has a smallest and a largest element.
    have hA : IsCompact A := by
      have : A = ⋃ S : {S // G.worth S = 1},
          {x ∈ X | ∀ i ∈ S.1, expectedUtility u μ π i ≤ u i x} := by
        ext x
        simp [A, acceptable]
      rw [this]
      refine isCompact_iUnion fun S => hXc.of_isClosed_subset ?_ fun x hx => hx.1
      have : {x ∈ X | ∀ i ∈ S.1, expectedUtility u μ π i ≤ u i x} =
          X ∩ ⋂ i ∈ S.1, X ∩ u i ⁻¹' Ici (expectedUtility u μ π i) := by
        ext x
        simp +contextual
      rw [this]
      exact hXc.isClosed.inter (isClosed_biInter fun i _ =>
        (hc i).preimage_isClosed_of_isClosed hXc.isClosed isClosed_Ici)
    have hAne : A.Nonempty := by
      obtain ⟨S, hS⟩ := hG
      obtain ⟨k, -, -⟩ := hmeet S S hS hS
      have := h.isProbabilityMeasure k
      obtain ⟨x, hx⟩ := (h.ae_mem k).exists
      simp only [one_mul] at hx
      exact ⟨x, hx⟩
    obtain ⟨a, ha, hmin⟩ := hA.exists_isLeast hAne
    obtain ⟨b, hb, hmax⟩ := hA.exists_isGreatest hAne
    obtain ⟨S, hS, haS⟩ := ha.2
    obtain ⟨T, hT, hbT⟩ := hb.2
    obtain ⟨k, hkS, hkT⟩ := hmeet S T hS hT
    refine exists_isCoreOutcome hXc hX hc hu (fun i => (hμ i).le) hμ₁ h (fun S hS => ?_) (hμ k) ?_
    · obtain ⟨i, hi, -⟩ := hmeet S S hS hS
      exact ⟨i, hi, hμ i⟩
    · intro y hy
      exact (le_min (haS k hkS) (hbT k hkT)).trans
        ((hu k).concaveOn.min_le_of_mem_Icc ha.1 hb.1 ⟨hmin hy, hmax hy⟩)
  · rintro ⟨x, hx, hπ⟩
    rw [show π = fun _ => Measure.dirac x from funext hπ]
    exact isNoDelayEquilibrium_dirac hX hu hG hμ₁ hx

end

end GameTheoryLib.RandomProposer
