module

public import GameTheoryLib.NormalForm.ConcaveVI
public import GameTheoryLib.NormalForm.Correlated
public import GameTheoryLib.NormalForm.Potential.Concave
public import Mathlib.Analysis.Calculus.Deriv.Basic

import GameTheoryLib.MathlibExtras.FirstOrder
import GameTheoryLib.MathlibExtras.MonotoneVI
import GameTheoryLib.MathlibExtras.PiL2
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Correlated equilibria of concave games

A mediator can only help the players of a concave game if there are several equilibria. Take a
correlated equilibrium, and let one player move a small step from each recommended action towards
another feasible action. The average gain is not positive. So the average slope of the payoff in
this direction is also not positive.

If the players move towards an equilibrium, then the condition of Rosen makes the sum of the slopes
positive at all other profiles. So the correlated equilibrium only recommends the equilibrium. If
Rosen's condition only holds without strictness, then the mean of a correlated equilibrium is an
equilibrium. With a concave potential, a correlated equilibrium only recommends maximizers of the
potential.
-/

namespace GameTheoryLib

public section

open Convexity Function MathlibExtras Set WithLp
open scoped RealInnerProductSpace

/-- A law that only gives weight to one point is the point mass. -/
private theorem eq_single_of_support {A : Type*} {μ : StdSimplex ℝ A} {a : A}
    (h : ∀ b ∈ μ.weights.support, b = a) : μ = .single a := by
  have h₂ : μ.weights = Finsupp.single a (μ.weights a) :=
    Finsupp.eq_single_iff.2 ⟨fun b hb => Finset.mem_singleton.2 (h b hb), rfl⟩
  have h₃ := μ.total
  rw [h₂, Finsupp.sum_single_index rfl] at h₃
  refine StdSimplex.ext (h₂.trans ?_)
  rw [StdSimplex.weights_single, h₃]

namespace StrategicGame

variable {N : Type*} [DecidableEq N] {G : StrategicGame N ℝ}

/-- A law on one profile is a correlated equilibrium if and only if the profile is a pure
equilibrium. -/
theorem isCorrelatedEquilibrium_single_iff {σ : G.Profile} :
    G.IsCorrelatedEquilibrium (.single σ) ↔ G.IsNashEquilibrium σ :=
  ⟨fun h i a => by simpa using h i fun _ => a, fun h i f => by simpa using h i (f (σ i))⟩

/-- If correlated equilibria only recommend one pure equilibrium, then this is the only correlated
equilibrium and the only pure equilibrium. -/
theorem IsNashEquilibrium.isCorrelatedEquilibrium_iff_of_forall_mem_support {τ : G.Profile}
    (hτ : G.IsNashEquilibrium τ)
    (h : ∀ μ, G.IsCorrelatedEquilibrium μ → ∀ σ ∈ μ.weights.support, σ = τ) :
    (∀ μ, G.IsCorrelatedEquilibrium μ ↔ μ = .single τ) ∧ ∀ σ, G.IsNashEquilibrium σ → σ = τ := by
  refine ⟨fun μ => ⟨fun hμ => eq_single_of_support (h μ hμ), ?_⟩, fun σ hσ => ?_⟩
  · rintro rfl
    exact isCorrelatedEquilibrium_single_iff.2 hτ
  · exact h _ (isCorrelatedEquilibrium_single_iff.2 hσ) σ (by simp)

end StrategicGame

namespace ConstrainedGame

section Slope

variable {N : Type*} {E : N → Type*} [DecidableEq N] [∀ i, AddCommGroup (E i)]
  [∀ i, Module ℝ (E i)] {G : ConstrainedGame N E ℝ} {d : (∀ i, E i) → ∀ i, E i → ℝ}

/-- `d x i y` is the slope of the payoff of player `i` at the profile `x` if the own action moves
from `x i` towards `y`. The profile and the action are feasible. -/
@[expose] def IsOwnSlope (G : ConstrainedGame N E ℝ) (d : (∀ i, E i) → ∀ i, E i → ℝ) : Prop :=
  ∀ x, (∀ i, x i ∈ G.actions i) → ∀ i, ∀ y ∈ G.actions i,
    HasDerivWithinAt (fun t : ℝ => G.ownPayoff x i (x i + t • (y - x i))) (d x i y) (Ici 0) 0

/-- **At a correlated equilibrium, the average slope towards any other action is not positive.** The
other action can depend on the recommendation. The payoffs need not be concave. -/
theorem IsOwnSlope.iConvexComb_nonpos (hd : G.IsOwnSlope d) (hv : ∀ i, Convex ℝ (G.actions i))
    {μ : StdSimplex ℝ G.toStrategicGame.Profile}
    (hμ : G.toStrategicGame.IsCorrelatedEquilibrium μ) (i : N)
    (f : G.actions i → G.actions i) :
    (μ.iConvexComb fun σ => d (fun j => (σ j).val) i (f (σ i))) ≤ 0 := by
  let g (t : ℝ) : ℝ := μ.iConvexComb fun σ =>
    G.ownPayoff (fun j => (σ j).val) i ((σ i).val + t • ((f (σ i)).val - (σ i).val))
  have hg : HasDerivWithinAt g (μ.iConvexComb fun σ => d (fun j => (σ j).val) i (f (σ i)))
      (Ici 0) 0 := by
    simp only [g, iConvexComb_eq_sum, Finsupp.sum, smul_eq_mul]
    exact HasDerivWithinAt.fun_sum fun σ _ =>
      (hd _ (fun j => (σ j).property) i _ (f (σ i)).property).const_mul _
  have hle (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : g t ≤ g 0 := by
    have h := hμ i fun a => ⟨a.val + t • ((f a).val - a.val),
      (hv i).add_smul_sub_mem a.property (f a).property ht⟩
    rw [add_zero] at h
    have hpay (σ : G.toStrategicGame.Profile) (b : G.actions i) :
        G.toStrategicGame.payoff (StrategicGame.deviate σ i b) i =
          G.ownPayoff (fun j => (σ j).val) i b.val :=
      congrArg (fun x => G.payoff x i)
        (funext (apply_update (fun j (b : G.actions j) => b.val) σ i b))
    simp only [hpay] at h
    refine h.trans_eq (iConvexComb_congr fun σ _ => ?_)
    rw [zero_smul, add_zero, ownPayoff]
    exact congrArg (fun x => G.payoff x i) (update_eq_self i fun j => (σ j).val).symm
  have ht := (hasDerivWithinAt_iff_tendsto_slope' (s := Ioi (0 : ℝ)) (x := 0) (by simp)).1
    (hg.mono Ioi_subset_Ici_self)
  refine le_of_tendsto ht ?_
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one (α := ℝ))] with t h
  rw [slope_def_field, sub_zero]
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (hle t ⟨h.1.le, h.2⟩)) h.1.le

/-- At a pure equilibrium, no slope is positive. -/
theorem IsOwnSlope.nonpos (hd : G.IsOwnSlope d) (hv : ∀ i, Convex ℝ (G.actions i))
    {σ : G.toStrategicGame.Profile} (hσ : G.toStrategicGame.IsNashEquilibrium σ) (i : N)
    {y : E i} (hy : y ∈ G.actions i) : d (fun j => (σ j).val) i y ≤ 0 := by
  have h := hd.iConvexComb_nonpos hv (μ := .single σ)
    (fun j f => by simpa using hσ j (f (σ j))) i fun _ => ⟨y, hy⟩
  simpa using h

/-- **Rosen's condition and correlated equilibria.** Compare an equilibrium with other profiles, and
let each player move from each of the two profiles towards the other one. The weighted sum of the
slopes is at least `gap`, which is not negative. Then a correlated equilibrium only recommends
profiles where `gap` is zero.

Reference: Rosen, *Existence and Uniqueness of Equilibrium Points for Concave N-Person Games*
(1965), §3, for the condition and for pure equilibria. -/
theorem IsOwnSlope.gap_eq_zero [Fintype N] (hd : G.IsOwnSlope d)
    (hv : ∀ i, Convex ℝ (G.actions i)) {r : N → ℝ} (hr : ∀ i, 0 ≤ r i)
    {μ : StdSimplex ℝ G.toStrategicGame.Profile}
    (hμ : G.toStrategicGame.IsCorrelatedEquilibrium μ) {τ : G.toStrategicGame.Profile}
    (hτ : G.toStrategicGame.IsNashEquilibrium τ) {gap : G.toStrategicGame.Profile → ℝ}
    (h₀ : ∀ σ, 0 ≤ gap σ)
    (hgap : ∀ σ : G.toStrategicGame.Profile, gap σ ≤ ∑ i, r i *
      (d (fun j => (σ j).val) i (τ i).val + d (fun j => (τ j).val) i (σ i).val))
    {σ : G.toStrategicGame.Profile} (hσ : σ ∈ μ.weights.support) : gap σ = 0 := by
  have h₁ : μ.iConvexComb gap ≤ 0 := by
    have h₂ : μ.iConvexComb gap ≤
        μ.iConvexComb fun σ => ∑ i, r i * d (fun j => (σ j).val) i (τ i).val :=
      iConvexComb_mono fun σ _ => (hgap σ).trans (Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left
          (add_le_of_nonpos_right (hd.nonpos hv hτ i (σ i).property)) (hr i))
    refine h₂.trans ?_
    simp only [iConvexComb_eq_sum, Finsupp.sum, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_nonpos fun i _ => ?_
    have h₃ := hd.iConvexComb_nonpos hv hμ i fun _ => τ i
    simp only [iConvexComb_eq_sum, Finsupp.sum, smul_eq_mul] at h₃
    simp only [mul_left_comm _ (r i), ← Finset.mul_sum]
    exact mul_nonpos_of_nonneg_of_nonpos (hr i) h₃
  rw [iConvexComb_eq_sum, Finsupp.sum] at h₁
  have hpos (σ : G.toStrategicGame.Profile) : 0 ≤ μ.weights σ • gap σ :=
    mul_nonneg (μ.weights_nonneg σ) (h₀ σ)
  have h₂ := (Finset.sum_eq_zero_iff_of_nonneg fun σ _ => hpos σ).1
    (h₁.antisymm (Finset.sum_nonneg fun σ _ => hpos σ)) σ hσ
  exact (mul_eq_zero.1 h₂).resolve_left (Finsupp.mem_support_iff.1 hσ)

end Slope

section Rosen

variable {N : Type*} {E : N → Type*} [DecidableEq N] [∀ i, NormedAddCommGroup (E i)]
  [∀ i, InnerProductSpace ℝ (E i)] [∀ i, CompleteSpace (E i)] {G : ConstrainedGame N E ℝ}
  {r : N → ℝ}

/-- The gradient of the own payoff gives the slopes. -/
theorem isOwnSlope_gradient
    (hdiff : ∀ x ∈ G.feasible, ∀ i, DifferentiableAt ℝ (G.ownPayoff x i) (x i)) :
    G.IsOwnSlope fun x i y => ⟪gradient (G.ownPayoff x i) (x i), y - x i⟫ := by
  intro x hx i y _
  have h₁ : HasDerivAt (fun t : ℝ => x i + t • (y - x i)) (y - x i) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (y - x i)).const_add (x i)
  have h₂ : HasFDerivAt (G.ownPayoff x i) (fderiv ℝ (G.ownPayoff x i) (x i))
      (x i + (0 : ℝ) • (y - x i)) := by
    rw [zero_smul, add_zero]
    exact (hdiff (toLp 2 x) hx i).hasFDerivAt
  beta_reduce
  rw [inner_gradient_left]
  exact (h₂.comp_hasDerivAt (0 : ℝ) h₁).hasDerivWithinAt

variable [Fintype N]

/-- **With Rosen's condition, there is only one correlated equilibrium.** It recommends the pure
equilibrium with probability one.

Reference: Neyman, *Correlated Equilibrium and Potential Games* (1997), for games with a strictly
concave potential, as reported in Lasaulce & Tembine, *Game Theory and Learning for Wireless
Networks* (2011), §8.2.2.1, page 220. We have not compared the paper. Rosen (1965), Theorem 2, has
the condition for pure equilibria. -/
theorem isCorrelatedEquilibrium_iff_of_strictlyMonotone (hv : ∀ i, Convex ℝ (G.actions i))
    (hdiff : ∀ x ∈ G.feasible, ∀ i, DifferentiableAt ℝ (G.ownPayoff x i) (x i))
    (hr : ∀ i, 0 ≤ r i) (hmono : StrictlyMonotoneOn G.feasible (G.weightedGradient r))
    {τ : G.toStrategicGame.Profile} (hτ : G.toStrategicGame.IsNashEquilibrium τ)
    (μ : StdSimplex ℝ G.toStrategicGame.Profile) :
    G.toStrategicGame.IsCorrelatedEquilibrium μ ↔ μ = .single τ := by
  classical
  refine ⟨fun hμ => ?_, ?_⟩
  · have hinner (σ : G.toStrategicGame.Profile) :
        ⟪G.weightedGradient r (G.profileEquiv σ) - G.weightedGradient r (G.profileEquiv τ),
          (G.profileEquiv σ).val - G.profileEquiv τ⟫ = ∑ i, r i *
          (⟪gradient (G.ownPayoff (fun j => (σ j).val) i) (σ i).val, (τ i).val - (σ i).val⟫ +
            ⟪gradient (G.ownPayoff (fun j => (τ j).val) i) (τ i).val,
              (σ i).val - (τ i).val⟫) := by
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      change ⟪(-r i) • gradient (G.ownPayoff (fun j => (σ j).val) i) (σ i).val -
        (-r i) • gradient (G.ownPayoff (fun j => (τ j).val) i) (τ i).val,
          (σ i).val - (τ i).val⟫ = _
      rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left,
        ← neg_sub (σ i).val (τ i).val, inner_neg_right]
      ring
    have h₁ (σ : G.toStrategicGame.Profile) (hσ : σ ∈ μ.weights.support) : σ = τ := by
      have h := (isOwnSlope_gradient hdiff).gap_eq_zero hv hr hμ hτ
        (gap := fun σ => ⟪G.weightedGradient r (G.profileEquiv σ) -
          G.weightedGradient r (G.profileEquiv τ), (G.profileEquiv σ).val - G.profileEquiv τ⟫)
        (fun σ => by
          by_cases h : (G.profileEquiv σ).val = G.profileEquiv τ
          · rw [h, sub_self, sub_self, inner_zero_right]
          · exact (hmono _ (G.profileEquiv σ).property _ (G.profileEquiv τ).property h).le)
        (fun σ => (hinner σ).le) hσ
      by_contra hne
      exact (hmono _ (G.profileEquiv σ).property _ (G.profileEquiv τ).property
        fun h => hne (G.profileEquiv.injective (Subtype.ext h))).ne' h
    exact eq_single_of_support h₁
  · rintro rfl i f
    simpa using hτ i (f (τ i))

/-- **Without strictness, the mean of a correlated equilibrium is a pure equilibrium.** The payoffs
are concave in the own action, and the weighted gradient is continuous and monotone. -/
theorem isNashEquilibrium_mean_of_monotone
    (hconc : ∀ x ∈ G.feasible, ∀ i, ConcaveOn ℝ (G.actions i) (G.ownPayoff x i))
    (hdiff : ∀ x ∈ G.feasible, ∀ i, DifferentiableAt ℝ (G.ownPayoff x i) (x i))
    (hr : ∀ i, 0 < r i) (hcont : ContinuousOn (G.weightedGradient r) G.feasible)
    (hmono : StronglyMonotoneOn G.feasible (G.weightedGradient r) 0)
    {μ : StdSimplex ℝ G.toStrategicGame.Profile}
    (hμ : G.toStrategicGame.IsCorrelatedEquilibrium μ) :
    ∃ σ, G.toStrategicGame.IsNashEquilibrium σ ∧
      ∀ i, (σ i).val = ∑ τ ∈ μ.weights.support, μ.weights τ • (τ i).val := by
  have hne : μ.weights.support.Nonempty := by
    by_contra h
    have := μ.total
    rw [Finsupp.sum, Finset.not_nonempty_iff_eq_empty.1 h, Finset.sum_empty] at this
    exact zero_ne_one this
  obtain ⟨σ₀, -⟩ := hne
  have hv (i : N) : Convex ℝ (G.actions i) := (hconc _ (G.profileEquiv σ₀).property i).1
  have hmem (i : N) : (∑ σ ∈ μ.weights.support, μ.weights σ • (σ i).val) ∈ G.actions i :=
    (hv i).sum_mem (fun σ _ => μ.weights_nonneg σ) μ.total fun σ _ => (σ i).property
  refine ⟨fun i => ⟨_, hmem i⟩, ?_, fun _ => rfl⟩
  have hvf : Convex ℝ G.feasible := fun x hx y hy a b ha hb hab i =>
    hv i (hx i) (hy i) ha hb hab
  refine (isNashEquilibrium_iff_solvesVI hr _ (hconc _ (G.profileEquiv _).property)
    (hdiff _ (G.profileEquiv _).property)).2 ((solvesVI_iff_forall_inner hvf hcont hmono _).2 ?_)
  intro y hy
  -- For a fixed test point, the inequality is linear in the profile.
  have h₁ : ⟪G.weightedGradient r y,
      y - (toLp 2 fun i => ∑ σ ∈ μ.weights.support, μ.weights σ • (σ i).val : PiLp 2 E)⟫ =
      μ.iConvexComb fun σ => ⟪G.weightedGradient r y, y - G.profileEquiv σ⟫ := by
    have h₂ : (toLp 2 fun i => ∑ σ ∈ μ.weights.support, μ.weights σ • (σ i).val : PiLp 2 E) =
        ∑ σ ∈ μ.weights.support, μ.weights σ • (G.profileEquiv σ).val := by
      ext i
      rw [WithLp.ofLp_sum, Finset.sum_apply]
      rfl
    have h₃ : ∑ σ ∈ μ.weights.support, μ.weights σ = 1 := μ.total
    simp only [iConvexComb_eq_sum, Finsupp.sum, smul_eq_mul, inner_sub_right, mul_sub,
      Finset.sum_sub_distrib, ← Finset.sum_mul, h₃, one_mul, h₂, inner_sum, real_inner_smul_right]
  change 0 ≤ ⟪G.weightedGradient r y,
    y - (toLp 2 fun i => ∑ σ ∈ μ.weights.support, μ.weights σ • (σ i).val : PiLp 2 E)⟫
  rw [h₁]
  have h₄ : (μ.iConvexComb fun σ => ⟪G.weightedGradient r (G.profileEquiv σ),
      y - G.profileEquiv σ⟫) ≤ μ.iConvexComb fun σ => ⟪G.weightedGradient r y,
        y - G.profileEquiv σ⟫ := by
    refine iConvexComb_mono fun σ _ => ?_
    have := stronglyMonotoneOn_zero_iff.1 hmono y hy _ (G.profileEquiv σ).property
    rw [inner_sub_left] at this
    linarith
  refine le_trans ?_ h₄
  have h₅ (σ : G.toStrategicGame.Profile) :
      ⟪G.weightedGradient r (G.profileEquiv σ), y - G.profileEquiv σ⟫ = -∑ i, r i *
        ⟪gradient (G.ownPayoff (fun j => (σ j).val) i) (σ i).val, y i - (σ i).val⟫ := by
    rw [PiLp.inner_apply, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    change ⟪(-r i) • gradient (G.ownPayoff (fun j => (σ j).val) i) (σ i).val,
      y i - (σ i).val⟫ = _
    rw [real_inner_smul_left, neg_mul]
  simp only [h₅, iConvexComb_eq_sum, Finsupp.sum, smul_eq_mul, mul_neg, Finset.sum_neg_distrib,
    Finset.mul_sum, neg_nonneg]
  rw [Finset.sum_comm]
  refine Finset.sum_nonpos fun i _ => ?_
  have h₆ := (isOwnSlope_gradient hdiff).iConvexComb_nonpos hv hμ i fun _ => ⟨y i, hy i⟩
  simp only [iConvexComb_eq_sum, Finsupp.sum, smul_eq_mul] at h₆
  simp only [mul_left_comm _ (r i), ← Finset.mul_sum]
  exact mul_nonpos_of_nonneg_of_nonpos (hr i).le h₆

end Rosen

section Potential

variable {N : Type*} {E : N → Type*} [DecidableEq N] [Finite N] [∀ i, NormedAddCommGroup (E i)]
  [∀ i, NormedSpace ℝ (E i)] {G : ConstrainedGame N E ℝ} {P : PiLp 2 E → ℝ}

/-- The derivative of an exact potential along one coordinate gives the slopes. -/
theorem isOwnSlope_potential
    (hP : G.toStrategicGame.IsExactPotential fun σ => P (G.profileEquiv σ))
    (hv : ∀ i, Convex ℝ (G.actions i)) (hdiff : DifferentiableOn ℝ P G.feasible) :
    G.IsOwnSlope fun x i y =>
      fderivWithin ℝ P G.feasible (toLp 2 x) (PiLp.single 2 i (y - x i)) := by
  cases nonempty_fintype N
  intro x hx i y hy
  let σ : G.toStrategicGame.Profile := fun j => ⟨x j, hx j⟩
  let c (t : ℝ) : PiLp 2 E := toLp 2 x + t • PiLp.single 2 i (y - x i)
  have hc (t : ℝ) : c t = toLp 2 (update x i (x i + t • (y - x i))) := by
    ext j
    rcases eq_or_ne j i with rfl | hj
    · simp [c]
    · simp [c, hj]
  have hmaps : MapsTo c (Icc 0 1) G.feasible := by
    intro t ht j
    rw [hc]
    rcases eq_or_ne j i with rfl | hj
    · simpa using (hv j).add_smul_sub_mem (hx j) hy ht
    · simpa [hj] using hx j
  have h₁ : HasDerivWithinAt c (PiLp.single 2 i (y - x i)) (Icc 0 1) 0 := by
    have h := (((hasDerivAt_id (0 : ℝ)).smul_const
      (PiLp.single 2 i (y - x i) : PiLp 2 E)).const_add (toLp 2 x)).hasDerivWithinAt
        (s := Icc 0 1)
    rwa [one_smul] at h
  have h₀ : c 0 = toLp 2 x := by simp [c]
  have h₂ : HasFDerivWithinAt P (fderivWithin ℝ P G.feasible (toLp 2 x)) G.feasible (c 0) := by
    rw [h₀]
    exact (hdiff _ hx).hasFDerivWithinAt
  have h₃ := (h₂.comp_hasDerivWithinAt (0 : ℝ) h₁ hmaps).add_const (G.payoff x i - P (toLp 2 x))
  have h₄ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : G.ownPayoff x i (x i + t • (y - x i)) =
      P (c t) + (G.payoff x i - P (toLp 2 x)) := by
    let a : G.actions i := ⟨x i + t • (y - x i), (hv i).add_smul_sub_mem (hx i) hy ht⟩
    have h₅ : (fun j => (StrategicGame.deviate (G := G.toStrategicGame) σ i a j).val) =
        update x i (x i + t • (y - x i)) :=
      funext (apply_update (fun j (b : G.actions j) => b.val) σ i a)
    have h₆ := hP σ i a
    change P (toLp 2 fun j => (StrategicGame.deviate (G := G.toStrategicGame) σ i a j).val) -
      P (toLp 2 x) = G.payoff (fun j =>
        (StrategicGame.deviate (G := G.toStrategicGame) σ i a j).val) i - G.payoff x i at h₆
    rw [h₅, ← hc] at h₆
    rw [ownPayoff]
    linarith
  exact (h₃.congr h₄ (h₄ 0 (by simp))).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE zero_lt_one)

/-- **With a concave potential, the correlated equilibria are the laws on the maximizers of the
potential.** So they are the mixtures of pure equilibria.

Reference: Neyman, *Correlated Equilibrium and Potential Games* (1997), as reported in Lasaulce &
Tembine, *Game Theory and Learning for Wireless Networks* (2011), §8.2.2.1, page 220. We have not
compared the paper. -/
theorem isCorrelatedEquilibrium_iff_isMaxOn_potential
    (hP : G.toStrategicGame.IsExactPotential fun σ => P (G.profileEquiv σ))
    (hconc : ConcaveOn ℝ G.feasible P) (hdiff : DifferentiableOn ℝ P G.feasible)
    (μ : StdSimplex ℝ G.toStrategicGame.Profile) :
    G.toStrategicGame.IsCorrelatedEquilibrium μ ↔
      ∀ σ ∈ μ.weights.support, IsMaxOn P G.feasible (G.profileEquiv σ) := by
  refine ⟨fun hμ => ?_, fun h i f => ?_⟩
  swap
  · rw [add_zero]
    exact iConvexComb_mono fun σ hσ => (isNashEquilibrium_iff_isMaxOn_potential
      hP.isOrdinalPotential hconc σ (hdiff _ (G.profileEquiv σ).property)).2 (h σ hσ) i _
  cases nonempty_fintype N
  have hv (i : N) : Convex ℝ (G.actions i) := by
    classical
    intro a ha b hb s t hs ht hst
    by_cases hne : Nonempty G.toStrategicGame.Profile
    · obtain ⟨σ⟩ := hne
      have hmem (c : E i) (hc : c ∈ G.actions i) :
          toLp 2 (update (fun j => (σ j).val) i c) ∈ G.feasible := by
        intro j
        rcases eq_or_ne j i with rfl | hj
        · simpa using hc
        · simpa [hj] using (σ j).property
      simpa using hconc.1 (hmem a ha) (hmem b hb) hs ht hst i
    · exact absurd (by
        by_contra h
        have := μ.total
        have h₀ : μ.weights = 0 := Finsupp.ext fun σ => absurd ⟨σ⟩ hne
        rw [h₀, Finsupp.sum_zero_index] at this
        exact zero_ne_one this) not_false
  have hd := isOwnSlope_potential hP hv hdiff
  -- The potential of any other point is at most the average potential.
  have h₁ (y : PiLp 2 E) (hy : y ∈ G.feasible) :
      P y ≤ μ.iConvexComb fun σ => P (G.profileEquiv σ) := by
    have h₂ (i : N) := hd.iConvexComb_nonpos hv hμ i fun _ => ⟨y i, hy i⟩
    have h₃ : (μ.iConvexComb fun _ => P y) ≤ μ.iConvexComb fun σ =>
        P (G.profileEquiv σ) + ∑ i, fderivWithin ℝ P G.feasible (G.profileEquiv σ)
          (PiLp.single 2 i (y i - (σ i).val)) := by
      refine iConvexComb_mono fun σ _ => ?_
      have h₄ := sub_le_fderiv_of_concaveOn hconc (G.profileEquiv σ).property
        (hdiff _ (G.profileEquiv σ).property).hasFDerivWithinAt hy
      have h₅ : y - (G.profileEquiv σ).val = ∑ i, PiLp.single 2 i (y i - (σ i).val) := by
        ext j
        rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single_of_mem j (Finset.mem_univ j)
          fun k _ hk => by simp [hk.symm]]
        simp
        rfl
      rw [h₅, map_sum] at h₄
      linarith
    rw [iConvexComb_const, iConvexComb_add] at h₃
    refine h₃.trans (add_le_of_nonpos_right ?_)
    simp only [iConvexComb_eq_sum, Finsupp.sum, smul_eq_mul, Finset.mul_sum] at h₂ ⊢
    rw [Finset.sum_comm]
    exact Finset.sum_nonpos fun i _ => h₂ i
  intro σ hσ
  refine isMaxOn_iff.2 fun y hy => ?_
  refine (iConvexComb_max_iff μ fun σ => P (G.profileEquiv σ)).1 (fun ν => ?_) σ hσ
    (G.profileEquiv.symm ⟨y, hy⟩)
  exact (iConvexComb_mono fun σ _ => h₁ _ (G.profileEquiv σ).property).trans_eq
    (iConvexComb_const ν _)

/-- **With a strictly concave potential, there is only one correlated equilibrium.** It recommends
the pure equilibrium with probability one.

Reference: Neyman, *Correlated Equilibrium and Potential Games* (1997), as reported in Lasaulce &
Tembine, *Game Theory and Learning for Wireless Networks* (2011), §8.2.2.1, page 220. We have not
compared the paper. -/
theorem isCorrelatedEquilibrium_iff_of_strictConcaveOn_potential
    (hP : G.toStrategicGame.IsExactPotential fun σ => P (G.profileEquiv σ))
    (hconc : StrictConcaveOn ℝ G.feasible P) (hdiff : DifferentiableOn ℝ P G.feasible)
    {τ : G.toStrategicGame.Profile} (hτ : G.toStrategicGame.IsNashEquilibrium τ)
    (μ : StdSimplex ℝ G.toStrategicGame.Profile) :
    G.toStrategicGame.IsCorrelatedEquilibrium μ ↔ μ = .single τ := by
  have hmax (σ : G.toStrategicGame.Profile) := isNashEquilibrium_iff_isMaxOn_potential
    hP.isOrdinalPotential hconc.concaveOn σ (hdiff _ (G.profileEquiv σ).property)
  rw [isCorrelatedEquilibrium_iff_isMaxOn_potential hP hconc.concaveOn hdiff]
  refine ⟨fun h => eq_single_of_support fun σ hσ => ?_, ?_⟩
  · exact isNashEquilibrium_eq_of_strictConcaveOn_potential hP.isOrdinalPotential hconc hdiff
      ((hmax σ).2 (h σ hσ)) hτ
  · rintro rfl σ hσ
    obtain rfl : σ = τ := by
      by_contra hne
      exact Finsupp.mem_support_iff.1 hσ (by simp [Ne.symm hne])
    exact (hmax σ).1 hτ

end Potential

end ConstrainedGame

end

end GameTheoryLib
