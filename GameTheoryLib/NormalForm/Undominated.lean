module

public import GameTheoryLib.NormalForm.EliminationOrder
public import GameTheoryLib.NormalForm.Perfect

import GameTheoryLib.MathlibExtras.LinearProgramming
import GameTheoryLib.MathlibExtras.StdSimplex
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Equilibria without weakly dominated strategies

In a finite game, a mixed strategy that no mixed strategy weakly dominates is a best reply to some
belief in which every profile is possible. The belief can be correlated. This is a consequence of
linear programming duality.

No strategy in a perfect equilibrium is weakly dominated. With two players, a belief about the
opponent is a mixed strategy, so the converse holds for equilibria: the perfect equilibria are the
Nash equilibria in which no strategy is weakly dominated. With three players the converse fails.
-/

universe u

namespace GameTheoryLib

open Convexity Filter MathlibExtras
open scoped Topology

namespace StrategicGame

variable {N : Type*} [Fintype N] [DecidableEq N] {G : StrategicGame N ℝ} {i : N}

/-- The expected payoff of a mixed strategy `p` is the average over the pure profiles. -/
private theorem expectedPayoff_deviate_eq (μ : G.mixedExtension.Profile)
    (p : MixedStrategy (G.strategy i)) : G.expectedPayoff (deviate μ i p) i =
      (independentProduct μ).iConvexComb fun σ =>
        p.iConvexComb fun a => G.payoff (deviate σ i a) i := by
  rw [G.expectedPayoff_update, iConvexComb_comm]
  exact iConvexComb_congr fun a _ => (G.iConvexComb_independentProduct_deviate μ i a).symm

private theorem expectedPayoff_deviate_single (σ : G.Profile) (p : MixedStrategy (G.strategy i)) :
    G.expectedPayoff (deviate (G := G.mixedExtension) (fun j => .single (σ j)) i p) i =
      p.iConvexComb fun a => G.payoff (deviate σ i a) i := by
  rw [expectedPayoff_deviate_eq, independentProduct_single, iConvexComb_single]

public section

/-- To compare two mixed strategies, it is enough to look at the pure profiles of the others. -/
theorem weaklyDominates_mixedExtension_iff {p q : MixedStrategy (G.strategy i)} :
    G.mixedExtension.WeaklyDominates (fun _ => Set.univ) i p q ↔
      (∀ σ : G.Profile, (q.iConvexComb fun a => G.payoff (deviate σ i a) i) ≤
        p.iConvexComb fun a => G.payoff (deviate σ i a) i) ∧
      ∃ σ : G.Profile, (q.iConvexComb fun a => G.payoff (deviate σ i a) i) <
        p.iConvexComb fun a => G.payoff (deviate σ i a) i := by
  constructor
  · rintro ⟨hle, μ, -, hlt⟩
    refine ⟨fun σ => ?_, ?_⟩
    · have := hle (fun j => .single (σ j)) fun _ => Set.mem_univ _
      simpa only [mixedExtension_payoff, expectedPayoff_deviate_single] using this
    · by_contra! h
      refine hlt.not_ge ?_
      rw [mixedExtension_payoff, mixedExtension_payoff, expectedPayoff_deviate_eq,
        expectedPayoff_deviate_eq]
      exact iConvexComb_mono fun σ _ => h σ
  · rintro ⟨hle, σ, hlt⟩
    refine ⟨fun μ _ => ?_, fun j => .single (σ j), fun _ => Set.mem_univ _, ?_⟩
    · rw [mixedExtension_payoff, mixedExtension_payoff, expectedPayoff_deviate_eq,
        expectedPayoff_deviate_eq]
      exact iConvexComb_mono fun σ _ => hle σ
    · simpa only [mixedExtension_payoff, expectedPayoff_deviate_single] using hlt

/-- **An undominated strategy is a best reply to a belief in which everything is possible.** Let all
players have finitely many actions. If no mixed strategy weakly dominates `p`, then for some belief
that gives every profile a positive probability, no action is better than `p`. -/
theorem exists_pos_belief_of_not_weaklyDominates [∀ i, Finite (G.strategy i)]
    [Nonempty G.Profile] {p : MixedStrategy (G.strategy i)}
    (hp : ∀ q, ¬ G.mixedExtension.WeaklyDominates (fun _ => Set.univ) i q p) :
    ∃ q : StdSimplex ℝ G.Profile, (∀ σ, 0 < q.weights σ) ∧
      ∀ b, (q.iConvexComb fun σ => G.payoff (deviate σ i b) i) ≤
        q.iConvexComb fun σ => p.iConvexComb fun a => G.payoff (deviate σ i a) i := by
  classical
  let (i : N) := Fintype.ofFinite (G.strategy i)
  let f (σ : G.Profile) : ℝ := p.iConvexComb fun a => G.payoff (deviate σ i a) i
  -- The advantage of an action over `p` against each profile.
  let A : Matrix G.Profile (G.strategy i) ℝ := fun σ a => G.payoff (deviate σ i a) i - f σ
  obtain ⟨y, hy, hyA⟩ := (forall_mulVec_eq_zero_iff_exists_pos (A := A)).1 fun x hx hAx => by
    have hA (σ : G.Profile) : (A.mulVec x) σ =
        ∑ a, x a * G.payoff (deviate σ i a) i - (∑ a, x a) * f σ := by
      simp only [Matrix.mulVec, dotProduct, A, sub_mul, Finset.sum_sub_distrib, Finset.sum_mul]
      simp only [mul_comm]
    by_contra hne
    obtain ⟨τ, hτ⟩ := Function.ne_iff.1 hne
    have hs : 0 < ∑ a, x a := by
      refine lt_of_le_of_ne (Finset.sum_nonneg fun a _ => hx a) fun h0 => hτ ?_
      have hx0 := (Finset.sum_eq_zero_iff_of_nonneg fun a _ => hx a).1 h0.symm
      rw [hA, ← h0, zero_mul, sub_zero]
      exact Finset.sum_eq_zero fun a ha => by rw [hx0 a ha, zero_mul]
    let q : MixedStrategy (G.strategy i) :=
      { weights := Finsupp.equivFunOnFinite.symm fun a => x a / ∑ a, x a
        nonneg := fun a => div_nonneg (hx a) hs.le
        total := by
          rw [Finsupp.sum_fintype _ _ fun _ => rfl]
          simp only [Finsupp.equivFunOnFinite_symm_apply_apply, ← Finset.sum_div]
          exact div_self hs.ne' }
    have hq (σ : G.Profile) : (q.iConvexComb fun a => G.payoff (deviate σ i a) i) =
        f σ + (A.mulVec x) σ / ∑ a, x a := by
      rw [iConvexComb_eq_univ_sum, hA, sub_div, mul_div_cancel_left₀ _ hs.ne', add_sub_cancel,
        Finset.sum_div]
      exact Finset.sum_congr rfl fun a _ => div_mul_eq_mul_div _ _ _
    refine hp q (weaklyDominates_mixedExtension_iff.2 ⟨fun σ => ?_, τ, ?_⟩)
    · rw [hq]
      exact le_add_of_nonneg_right (div_nonneg (hAx σ) hs.le)
    · rw [hq]
      exact lt_add_of_pos_right _ (div_pos (lt_of_le_of_ne (hAx τ) (Ne.symm hτ)) hs)
  have hs : 0 < ∑ σ, y σ := Finset.sum_pos (fun σ _ => hy σ) Finset.univ_nonempty
  let q : StdSimplex ℝ G.Profile :=
    { weights := Finsupp.equivFunOnFinite.symm fun σ => y σ / ∑ σ, y σ
      nonneg := fun σ => div_nonneg (hy σ).le hs.le
      total := by
        rw [Finsupp.sum_fintype _ _ fun _ => rfl]
        simp only [Finsupp.equivFunOnFinite_symm_apply_apply, ← Finset.sum_div]
        exact div_self hs.ne' }
  refine ⟨q, fun σ => div_pos (hy σ) hs, fun b => ?_⟩
  rw [← sub_nonpos, ← iConvexComb_sub, iConvexComb_eq_univ_sum]
  have : ∑ σ, y σ * A σ b ≤ 0 := hyA b
  calc ∑ σ, y σ / (∑ σ, y σ) * A σ b = (∑ σ, y σ * A σ b) / ∑ σ, y σ := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun σ _ => div_mul_eq_mul_div _ _ _
    _ ≤ 0 := div_nonpos_of_nonpos_of_nonneg this hs.le

/-- No strategy in a perfect equilibrium is weakly dominated, not even by a mixed strategy.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed., 2020), Theorem 7.28, for actions. -/
theorem IsPerfectEquilibrium.not_weaklyDominates [∀ i, Finite (G.strategy i)]
    {μ : G.mixedExtension.Profile} (h : G.IsPerfectEquilibrium μ) (i : N)
    (p : MixedStrategy (G.strategy i)) :
    ¬ G.mixedExtension.WeaklyDominates (fun _ => Set.univ) i p (μ i) := by
  classical
  let (i : N) := Fintype.ofFinite (G.strategy i)
  rw [weaklyDominates_mixedExtension_iff]
  rintro ⟨hle, σ, hlt⟩
  obtain ⟨ν, hpos, -, hbest⟩ := isPerfectEquilibrium_iff.1 h
  have h₁ : G.expectedPayoff (deviate (ν 0) i p) i ≤ G.expectedPayoff (deviate (ν 0) i (μ i)) i :=
    hbest 0 i p
  rw [expectedPayoff_deviate_eq, expectedPayoff_deviate_eq] at h₁
  refine h₁.not_gt ?_
  simp only [iConvexComb_eq_univ_sum (independentProduct _), independentProduct_weights]
  have hw (σ : G.Profile) : 0 < ∏ j, (ν 0 j).weights (σ j) := Finset.prod_pos fun j _ => hpos 0 j _
  exact Finset.sum_lt_sum (fun τ _ => mul_le_mul_of_nonneg_left (hle τ) (hw τ).le)
    ⟨σ, Finset.mem_univ σ, mul_lt_mul_of_pos_left hlt (hw σ)⟩

end

end StrategicGame

namespace TwoPlayerGame

open StrategicGame

variable {A B : Type u} {G : TwoPlayerGame A B ℝ}

/-- The marginals of a belief about both players. -/
private theorem expectedPayoff_marginals (q : StdSimplex ℝ G.toStrategicGame.Profile)
    (μ : G.toStrategicGame.mixedExtension.Profile) {i : TwoPlayer}
    (hμ : ∀ j ≠ i, μ j = q.map fun σ => σ j) (b : G.toStrategicGame.strategy i) :
    G.toStrategicGame.expectedPayoff (deviate μ i (.single b)) i =
      q.iConvexComb fun σ => G.toStrategicGame.payoff (deviate σ i b) i := by
  rw [G.expectedPayoff_eq_iConvexComb]
  cases i with
  | row =>
    refine (iConvexComb_single (R := ℝ) b _).trans ?_
    rw [deviate_of_ne _ _ (by decide), hμ .col (by decide)]
    exact iConvexComb_map q (fun σ => σ .col) _
  | col =>
    rw [deviate_of_ne _ _ (by decide), hμ .row (by decide)]
    refine (iConvexComb_map q (fun σ => σ .row) _).trans (congrArg _ (funext fun σ => ?_))
    exact iConvexComb_single (R := ℝ) b _

/-- The expected payoff is linear in the strategy of the opponent. -/
private theorem expectedPayoff_mix [Finite A] [Finite B]
    {μ τ ν : G.toStrategicGame.mixedExtension.Profile} {s t : ℝ}
    (hν : ∀ j a, (ν j).weights a = s * (μ j).weights a + t * (τ j).weights a) (i : TwoPlayer)
    (b : G.toStrategicGame.strategy i) :
    G.toStrategicGame.expectedPayoff (deviate ν i (.single b)) i =
      s * G.toStrategicGame.expectedPayoff (deviate μ i (.single b)) i +
        t * G.toStrategicGame.expectedPayoff (deviate τ i (.single b)) i := by
  let := Fintype.ofFinite A
  let := Fintype.ofFinite B
  have hlin {X : Type u} [Fintype X] {p q r : StdSimplex ℝ X} (f : X → ℝ)
      (h : ∀ a, r.weights a = s * p.weights a + t * q.weights a) :
      r.iConvexComb f = s * p.iConvexComb f + t * q.iConvexComb f := by
    simp only [iConvexComb_eq_univ_sum, h, add_mul, Finset.sum_add_distrib, Finset.mul_sum,
      mul_assoc]
  have hrow (μ : G.toStrategicGame.mixedExtension.Profile) (b : A) :
      G.toStrategicGame.expectedPayoff (deviate μ .row (.single b)) .row =
        (μ .col : MixedStrategy B).iConvexComb fun a => G.payoff₁ b a := by
    rw [G.expectedPayoff_eq_iConvexComb]
    exact iConvexComb_single (R := ℝ) b _
  have hcol (μ : G.toStrategicGame.mixedExtension.Profile) (b : B) :
      G.toStrategicGame.expectedPayoff (deviate μ .col (.single b)) .col =
        (μ .row : MixedStrategy A).iConvexComb fun a => G.payoff₂ a b := by
    rw [G.expectedPayoff_eq_iConvexComb]
    exact congrArg _ (funext fun a => iConvexComb_single (R := ℝ) b _)
  cases i with
  | row =>
    rw [hrow ν b, hrow μ b, hrow τ b]
    exact hlin (X := B) _ (hν .col)
  | col =>
    rw [hcol ν b, hcol μ b, hcol τ b]
    exact hlin (X := A) _ (hν .row)

/-- **Perfect equilibria of two-player games.** In a finite two-player game, a profile is a perfect
equilibrium iff it is a Nash equilibrium in which no strategy is weakly dominated by a mixed
strategy. -/
public theorem isPerfectEquilibrium_iff [Finite A] [Finite B]
    {μ : G.toStrategicGame.mixedExtension.Profile} :
    G.toStrategicGame.IsPerfectEquilibrium μ ↔
      G.toStrategicGame.mixedExtension.IsNashEquilibrium μ ∧
        ∀ i p, ¬ G.toStrategicGame.mixedExtension.WeaklyDominates (fun _ => Set.univ) i p
          (μ i) := by
  have (j : TwoPlayer) : Finite (G.toStrategicGame.strategy j) := by
    cases j
    exacts [‹Finite A›, ‹Finite B›]
  let (j : TwoPlayer) := Fintype.ofFinite (G.toStrategicGame.strategy j)
  have (j : TwoPlayer) : Nonempty (G.toStrategicGame.strategy j) := by
    by_contra h
    have := not_nonempty_iff.1 h
    simpa using (μ j).total_of_fintype
  have : Nonempty G.toStrategicGame.Profile := ⟨fun j => Classical.arbitrary _⟩
  refine ⟨fun h => ⟨h.isNashEquilibrium, h.not_weaklyDominates⟩, fun ⟨hnash, hdom⟩ => ?_⟩
  choose q hq hbest using fun i => exists_pos_belief_of_not_weaklyDominates (hdom i)
  -- Each player uses all actions, and the opponent gives a best reply.
  let other : TwoPlayer → TwoPlayer := fun
    | .row => .col
    | .col => .row
  have hother (i j : TwoPlayer) (hj : j ≠ i) : other j = i := by
    cases i <;> cases j <;> simp_all [other]
  let τ : G.toStrategicGame.mixedExtension.Profile := fun j => (q (other j)).map fun σ => σ j
  have hτpos (j : TwoPlayer) (a : G.toStrategicGame.strategy j) : 0 < (τ j).weights a := by
    classical
    have hterm (σ : G.toStrategicGame.Profile) :
        0 ≤ (StdSimplex.single (R := ℝ) (σ j)).weights a := StdSimplex.weights_nonneg _
    rw [← iConvexComb_weights_single, iConvexComb_map, iConvexComb_eq_univ_sum]
    let σ := deviate (Classical.arbitrary G.toStrategicGame.Profile) j a
    refine Finset.sum_pos' (fun σ _ => mul_nonneg ((q _).weights_nonneg σ) (hterm σ))
      ⟨σ, Finset.mem_univ σ, mul_pos (hq _ σ) ?_⟩
    simp [σ]
  have hτ (i : TwoPlayer) :
      G.toStrategicGame.mixedExtension.IsBestResponse τ i (μ i) := by
    have hpay (b : G.toStrategicGame.strategy i) :=
      expectedPayoff_marginals (q i) τ (i := i) (fun j hj => by simp only [τ, hother i j hj]) b
    intro p
    change G.toStrategicGame.expectedPayoff (deviate τ i p) i ≤
      G.toStrategicGame.expectedPayoff (deviate τ i (μ i)) i
    rw [G.toStrategicGame.expectedPayoff_update, G.toStrategicGame.expectedPayoff_update]
    simp only [hpay]
    rw [iConvexComb_comm (μ i)]
    exact (iConvexComb_mono fun b _ => hbest i b).trans_eq (iConvexComb_const p _)
  let t (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)
  have ht0 (k : ℕ) : 0 < t k := by positivity
  have ht1 (k : ℕ) : t k ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) k]
  let ν (k : ℕ) : G.toStrategicGame.mixedExtension.Profile := fun j =>
    { weights := (1 - t k) • (μ j).weights + t k • (τ j).weights
      nonneg := fun a => add_nonneg (mul_nonneg (sub_nonneg.2 (ht1 k)) ((μ j).weights_nonneg a))
        (mul_nonneg (ht0 k).le ((τ j).weights_nonneg a))
      total := by
        rw [Finsupp.sum_fintype _ _ fun _ => rfl]
        simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum, StdSimplex.total_of_fintype]
        ring }
  have hν (k : ℕ) (j : TwoPlayer) (a : G.toStrategicGame.strategy j) :
      (ν k j).weights a = (1 - t k) * (μ j).weights a + t k * (τ j).weights a := rfl
  refine StrategicGame.isPerfectEquilibrium_iff.2 ⟨ν, fun k j a => ?_, fun j a => ?_,
    fun k i => ?_⟩
  · rw [hν]
    exact add_pos_of_nonneg_of_pos
      (mul_nonneg (sub_nonneg.2 (ht1 k)) ((μ j).weights_nonneg a)) (mul_pos (ht0 k) (hτpos j a))
  · simp only [hν]
    have hlim : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    simpa using ((hlim.const_sub 1).mul_const ((μ j).weights a)).add
      (hlim.mul_const ((τ j).weights a))
  · refine (isBestResponse_mixedExtension_iff _ _ i _).2 fun a ha b => ?_
    rw [expectedPayoff_mix (hν k), expectedPayoff_mix (hν k)]
    have h₁ := (isNashEquilibrium_mixedExtension_iff _ μ).1 hnash i a ha b
    have h₂ := (isBestResponse_mixedExtension_iff _ τ i _).1 (hτ i) a ha b
    have := sub_nonneg.2 (ht1 k)
    have := (ht0 k).le
    gcongr

end TwoPlayerGame

end GameTheoryLib
