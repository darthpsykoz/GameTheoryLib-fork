module

public import GameTheoryLib.Information.Knowledge.Consistency

import GameTheoryLib.MathlibExtras.LinearProgramming
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic.Linarith

/-!
# Bets and common priors

In a bet, the players pay each other amounts that depend on the state. If the beliefs of the players
come from a common prior, then it is not possible that every player always expects to gain. This is
the only obstacle: if there is no common prior, then the players can find such a bet.

The proof of the second part applies Farkas' lemma. The multipliers are the common prior.
-/

namespace GameTheoryLib.BeliefSpace

public section

open Convexity MathlibExtras Relation

variable {N Y : Type*} (M : BeliefSpace N Y) {i : N} {p q : StdSimplex ℝ Y} {Z : Set Y} {ω : Y}

/-- Players do not expect to change their beliefs on average. -/
theorem iConvexComb_belief_belief (i : N) (q : StdSimplex ℝ Y) :
    (q.iConvexComb (M.belief i)).iConvexComb (M.belief i) = q.iConvexComb (M.belief i) := by
  rw [← iConvexComb_assoc]
  refine iConvexComb_congr fun ω _ => ?_
  exact (iConvexComb_congr fun ω' h => M.coherent i ω ω' h).trans (iConvexComb_const _ _)

/-- A distribution is consistent if and only if it is some average of the beliefs of every player.
The weights can differ between the players.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed., 2020), Exercise 10.28. -/
theorem isConsistent_iff_exists :
    M.IsConsistent p ↔ ∀ i, ∃ q : StdSimplex ℝ Y, q.iConvexComb (M.belief i) = p := by
  refine ⟨fun h i => ⟨p, h i⟩, fun h i => ?_⟩
  obtain ⟨q, rfl⟩ := h i
  exact M.iConvexComb_belief_belief i q

/-- The expected gain of player `i` from the payments `x` in the state `ω`. -/
@[expose]
noncomputable def expectedGain (x : N → Y → ℝ) (i : N) (ω : Y) : ℝ :=
  (M.belief i ω).iConvexComb (x i)

variable {M} in
/-- With a common prior, a player gains on average what they expect to gain. -/
theorem IsConsistent.iConvexComb_expectedGain (h : M.IsConsistent p) (x : N → Y → ℝ) (i : N) :
    p.iConvexComb (M.expectedGain x i) = p.iConvexComb (x i) := by
  conv_rhs => rw [← h i]
  exact iConvexComb_assoc p (M.belief i) (x i)

variable [Fintype N]

variable {M} in
/-- With a common prior, the players do not all expect to gain from a bet in all states of the
prior. The set of states can be infinite.

Reference: Aumann & Heifetz, *Incomplete information*, in: Handbook of Game Theory 3 (2002),
Proposition 9.2, for finitely many states. -/
theorem IsConsistent.exists_expectedGain_nonpos [Nonempty N] (h : M.IsConsistent p) {x : N → Y → ℝ}
    (hx : ∀ ω, ∑ i, x i ω = 0) : ∃ i ω, p.weights ω ≠ 0 ∧ M.expectedGain x i ω ≤ 0 := by
  by_contra! hc
  have hpos (i : N) : 0 < p.iConvexComb (x i) := by
    rw [← h.iConvexComb_expectedGain, iConvexComb_eq_sum]
    refine Finset.sum_pos (fun ω hω => ?_) p.support_weights_nonempty
    have hω := Finsupp.mem_support_iff.mp hω
    exact smul_pos ((p.weights_nonneg ω).lt_of_ne' hω) (hc i ω hω)
  have h₀ : ∑ i, p.iConvexComb (x i) = 0 := by
    rw [← iConvexComb_finsetSum]
    exact (iConvexComb_congr fun ω _ => hx ω).trans (iConvexComb_const _ _)
  exact (Finset.sum_pos (fun i _ => hpos i) Finset.univ_nonempty).ne' h₀

/-- Nonnegative numbers with a positive sum, as a distribution. -/
private theorem exists_weights_eq [Fintype Y] {f : Y → ℝ} (hf : ∀ ω, 0 ≤ f ω) (h : 0 < ∑ ω, f ω) :
    ∃ q : StdSimplex ℝ Y, ∀ ω, q.weights ω = f ω / ∑ ω, f ω := by
  refine ⟨⟨Finsupp.equivFunOnFinite.symm fun ω => f ω / ∑ ω, f ω,
    fun ω => div_nonneg (hf ω) h.le, ?_⟩, fun ω => rfl⟩
  rw [Finsupp.sum_fintype _ _ fun _ => rfl]
  simp only [Finsupp.equivFunOnFinite_symm_apply_apply]
  rw [← Finset.sum_div, div_self h.ne']

/-- **There is a common prior on a belief subspace if and only if no bet looks good to all players
in all states of the subspace.**

Reference: Aumann & Heifetz, *Incomplete information*, in: Handbook of Game Theory 3 (2002),
Proposition 9.2, after Morris (1994), Samet (1998) and Feinberg (2000). -/
theorem IsSubspace.exists_isConsistent_iff [Nonempty N] [Finite Y] (hZ : M.IsSubspace Z) :
    (∃ p, M.IsConsistent p ∧ ∀ ω, p.weights ω ≠ 0 → ω ∈ Z) ↔
      ¬ ∃ x : N → Y → ℝ, (∀ ω, ∑ i, x i ω = 0) ∧ ∀ i, ∀ ω ∈ Z, 0 < M.expectedGain x i ω := by
  classical
  let := Fintype.ofFinite Y
  constructor
  · rintro ⟨p, hp, hpZ⟩ ⟨x, hx, hgain⟩
    obtain ⟨i, ω, hω, h⟩ := hp.exists_expectedGain_nonpos hx
    exact h.not_gt (hgain i ω (hpZ ω hω))
  intro hno
  -- Write the conditions on a bet as linear inequalities.
  let coord (i : N) (ω : Y) : (N → Y → ℝ) →ₗ[ℝ] ℝ :=
    LinearMap.proj (R := ℝ) (φ := fun _ : Y => ℝ) ω ∘ₗ LinearMap.proj i
  let gain (k : N × Z) : (N → Y → ℝ) →ₗ[ℝ] ℝ :=
    ∑ ω', (M.belief k.1 k.2).weights ω' • coord k.1 ω'
  let cost (ω : Y) : (N → Y → ℝ) →ₗ[ℝ] ℝ := -∑ i, coord i ω
  have hgain (k : N × Z) (x : N → Y → ℝ) : gain k x = M.expectedGain x k.1 k.2 := by
    rw [expectedGain, iConvexComb_eq_univ_sum]
    simp [gain, coord]
  have hcost (ω : Y) (x : N → Y → ℝ) : cost ω x = -∑ i, x i ω := by simp [cost, coord]
  have hno' : ¬ ∃ x, ∀ k, (Sum.elim (fun _ => 1) fun _ => 0 : (N × Z) ⊕ Y → ℝ) k ≤
      (Sum.elim gain cost : (N × Z) ⊕ Y → (N → Y → ℝ) →ₗ[ℝ] ℝ) k x := by
    rintro ⟨x, hx⟩
    -- The first player takes what the others leave.
    let i₀ := Classical.arbitrary N
    refine hno ⟨fun i ω => x i ω - if i = i₀ then ∑ j, x j ω else 0, fun ω => ?_, fun i ω hω => ?_⟩
    · simp [Finset.sum_sub_distrib]
    · have h₁ : 1 ≤ M.expectedGain x i ω := by simpa [hgain] using hx (.inl (i, ⟨ω, hω⟩))
      refine one_pos.trans_le (h₁.trans (iConvexComb_mono fun ω' _ => ?_))
      have h₂ : ∑ j, x j ω' ≤ 0 := by simpa [hcost] using hx (.inr ω')
      dsimp only
      split_ifs <;> linarith
  obtain ⟨l, hl, h₀, h₁⟩ := not_exists_forall_le_iff.mp hno'
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, mul_one, mul_zero,
    Finset.sum_const_zero, add_zero, Fintype.sum_prod_type] at h₀ h₁
  -- For every player, the multipliers average the beliefs to the same distribution.
  let w (i : N) (ω : Y) : ℝ := if h : ω ∈ Z then l (.inl (i, ⟨ω, h⟩)) else 0
  have hw (i : N) (ω : Y) : 0 ≤ w i ω := by
    simp only [w]
    split_ifs
    exacts [hl _, le_rfl]
  have hsum (i : N) (f : Y → ℝ) : ∑ ω : Z, l (.inl (i, ω)) * f ω = ∑ ω, w i ω * f ω := by
    refine Fintype.sum_of_injective _ Subtype.val_injective _ _ (fun ω hω => ?_) fun ω => ?_
    · have : ω ∉ Z := fun h => hω ⟨⟨ω, h⟩, rfl⟩
      simp [w, this]
    · simp [w]
  have hμ (i : N) (ω' : Y) : ∑ ω, w i ω * (M.belief i ω).weights ω' = l (.inr ω') := by
    have h := LinearMap.congr_fun h₀ (Pi.single i (Pi.single ω' 1))
    simp only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, hgain,
      hcost, LinearMap.zero_apply] at h
    have h₂ (j : N) (ω : Y) : M.expectedGain (Pi.single i (Pi.single ω' 1)) j ω =
        if j = i then (M.belief i ω).weights ω' else 0 := by
      rw [expectedGain, iConvexComb_eq_univ_sum]
      split_ifs with hj
      · subst hj
        simp [Pi.single_apply]
      · simp [hj]
    have h₃ (ω : Y) : ∑ j, (Pi.single i (Pi.single ω' 1) : N → Y → ℝ) j ω =
        if ω = ω' then 1 else 0 := by
      rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
      simp [Pi.single_apply]
    simp only [h₂, h₃, mul_ite, mul_zero, mul_neg, mul_one, Finset.sum_neg_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
    rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)] at h
    simp only [ite_true, hsum i fun ω => (M.belief i ω).weights ω'] at h
    linarith
  have hmass (i : N) : ∑ ω, w i ω = ∑ ω, l (.inr ω) := by
    simp only [← hμ i]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [← Finset.mul_sum, StdSimplex.total_of_fintype, mul_one]
  have hw₁ : ∑ i, ∑ ω, w i ω = 1 := by
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h₁
    simpa using (hsum i 1).symm
  have hm : 0 < ∑ ω, l (.inr ω) := by
    refine (Finset.sum_nonneg fun ω _ => hl _).lt_of_ne' fun h => ?_
    simp [hmass, h] at hw₁
  obtain ⟨p, hp⟩ := exists_weights_eq (fun ω => hl (.inr ω)) hm
  refine ⟨p, M.isConsistent_iff_exists.mpr fun i => ?_, fun ω' hω' => by_contra fun hZ' => hω' ?_⟩
  · obtain ⟨q, hq⟩ := exists_weights_eq (hw i) (hm.trans_eq (hmass i).symm)
    refine ⟨q, StdSimplex.weights_inj.mp (Finsupp.ext fun ω' => ?_)⟩
    rw [weights_iConvexComb_apply, iConvexComb_eq_univ_sum, hp, ← hμ i, Finset.sum_div]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [hq, hmass, div_mul_eq_mul_div]
  · -- No player considers a state outside the subspace possible.
    rw [hp, ← hμ (Classical.arbitrary N), Finset.sum_eq_zero, zero_div]
    intro ω _
    by_cases hω : ω ∈ Z
    · rw [not_not.mp fun h => hZ' (hZ ω hω _ h), mul_zero]
    · simp [w, hω]

/-- **There is a common prior if and only if no bet always looks good to all players.**

Reference: Aumann & Heifetz, *Incomplete information*, in: Handbook of Game Theory 3 (2002),
Proposition 9.2, after Morris (1994), Samet (1998) and Feinberg (2000). -/
theorem exists_isConsistent_iff [Nonempty N] [Finite Y] :
    (∃ p, M.IsConsistent p) ↔
      ¬ ∃ x : N → Y → ℝ, (∀ ω, ∑ i, x i ω = 0) ∧ ∀ i ω, 0 < M.expectedGain x i ω := by
  simpa using IsSubspace.exists_isConsistent_iff M (Z := Set.univ) fun _ _ _ => Set.subset_univ _

/-- The version for one state `ω`. There is a common prior on the states that can be reached from
`ω` if and only if, for every bet, it is not common belief at `ω` that all players expect to gain.

Reference: Aumann & Heifetz, *Incomplete information*, in: Handbook of Game Theory 3 (2002),
Proposition 9.2, after Morris (1994), Samet (1998) and Feinberg (2000). -/
theorem exists_isConsistent_iff_isCommonBelief [Nonempty N] [Finite Y] (ω : Y) :
    (∃ p, M.IsConsistent p ∧ ∀ ω', p.weights ω' ≠ 0 → TransGen M.Links ω ω') ↔
      ¬ ∃ x : N → Y → ℝ, (∀ ω', ∑ i, x i ω' = 0) ∧
        M.IsCommonBelief {ω' | ∀ i, 0 < M.expectedGain x i ω'} ω := by
  have hZ : M.IsSubspace {ω' | TransGen M.Links ω ω'} := fun ω₁ h i ω₂ h' => h.tail ⟨i, h'⟩
  refine (hZ.exists_isConsistent_iff M).trans (not_congr (exists_congr fun x => ?_))
  rw [isCommonBelief_iff]
  exact and_congr_right fun _ => forall_comm.trans (forall_congr' fun _ => forall_comm)

/-- For two players, a bet is a random variable. There is a common prior if and only if no random
variable always has a positive expectation for one player and a negative one for the other player.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed., 2020), Exercise 10.28. -/
theorem exists_isConsistent_iff_fin_two [Finite Y] (M : BeliefSpace (Fin 2) Y) :
    (∃ p, M.IsConsistent p) ↔ ¬ ∃ x : Y → ℝ, ∀ ω,
      0 < (M.belief 0 ω).iConvexComb x ∧ (M.belief 1 ω).iConvexComb x < 0 := by
  have hneg (p : StdSimplex ℝ Y) (x : Y → ℝ) :
      p.iConvexComb (fun ω => -x ω) = -p.iConvexComb x := by
    simpa only [neg_one_mul] using iConvexComb_const_mul p (-1) x
  refine M.exists_isConsistent_iff.trans (not_congr ⟨fun ⟨x, hx, h⟩ => ⟨x 0, fun ω => ?_⟩,
    fun ⟨x, h⟩ => ⟨![x, fun ω => -x ω], fun ω => by simp, fun i ω => ?_⟩⟩)
  · have h₁ : x 1 = fun ω => -x 0 ω := funext fun ω => by
      have := hx ω
      rw [Fin.sum_univ_two] at this
      linarith
    have := h 1 ω
    rw [expectedGain, h₁, hneg] at this
    exact ⟨h 0 ω, by linarith⟩
  · fin_cases i
    · exact (h ω).1
    · exact (neg_pos.mpr (h ω).2).trans_eq (hneg _ _).symm

end

end GameTheoryLib.BeliefSpace
