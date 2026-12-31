module

public import GameTheoryLib.NormalForm.Replicator
public import GameTheoryLib.Repeated.Learning.Reinforcement
public import Mathlib.Analysis.SpecialFunctions.Exp

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cross learning with small steps

In cross learning, the strategy of each player moves towards the last action, and the payoff says
how far. Now each step is multiplied by a small number `l`. We compare the learning rule with the
replicator dynamics of the game.

* On average, one round moves the strategies by `l` times the replicator dynamics
  (`iConvexComb_revise_cross`).
* For a fixed time `T`, the strategies stay close to the replicator dynamics in the first `T / l`
  rounds. The mean square of the distance is at most a constant times `l` (`exists_sq_le_mul`).
* If an action is always better than the other ones, then the player learns this action. The
  probability of a mistake gets exponentially small if `l` goes to zero
  (`exists_lt_le_of_dominant`). If each player has such an action, then the players learn the
  equilibrium (`exists_not_close_le_of_dominant`).

The last two points are different. The second one says nothing about the time after `T / l`. The
third one is about the end, since the players always settle if the payoffs are between zero and one.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), §§6.4.2 and
6.4.3, equations (6.10), (6.15) and (6.17). The comparison with the replicator dynamics is due to
Börgers & Sarin. The proofs here are our own.
-/

namespace GameTheoryLib.Reinforcement

public section

open Convexity Filter MathlibExtras StrategicGame

variable {N : Type*} [Fintype N] [DecidableEq N] {G : StrategicGame N ℝ}

/-- Cross learning with the step `l`: the law of the strategies after `t` rounds. -/
@[expose] noncomputable def crossLaw (G : StrategicGame N ℝ) (l : ℝ)
    (x : ∀ i, MixedStrategy (G.strategy i)) (t : ℕ) :
    StdSimplex ℝ (∀ i, MixedStrategy (G.strategy i)) :=
  law id (fun a i => l * G.payoff a i) x t

variable {l : ℝ} {x : ∀ i, MixedStrategy (G.strategy i)} {i : N}

private theorem iConvexComb_crossLaw_succ (f : (∀ i, MixedStrategy (G.strategy i)) → ℝ) (t : ℕ) :
    (crossLaw G l x (t + 1)).iConvexComb f = (crossLaw G l x t).iConvexComb fun y =>
      (independentProduct y).iConvexComb fun a =>
        f (revise id (fun a i => l * G.payoff a i) y a) := by
  rw [crossLaw, law, Function.iterate_succ_apply', ← iConvexComb_assoc]
  exact iConvexComb_congr fun y _ => iConvexComb_map _ _ _

/-- The change of the probability of `c`, divided by the step. -/
private noncomputable def push (G : StrategicGame N ℝ) (x : ∀ i, MixedStrategy (G.strategy i))
    (i : N) (c : G.strategy i) (a : G.Profile) : ℝ :=
  G.payoff a i * ((StdSimplex.single (R := ℝ) (a i)).weights c - (x i).weights c)

private theorem mul_mem {u : ℝ} (hl : l ∈ Set.Ioc (0 : ℝ) 1) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    l * u ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg hl.1.le hu.1, (mul_le_of_le_one_left hu.1 hl.2).trans hu.2⟩

omit [Fintype N] [DecidableEq N] in
private theorem weights_revise_cross (hG : ∀ a i, G.payoff a i ∈ Set.Icc (0 : ℝ) 1)
    (hl : l ∈ Set.Ioc (0 : ℝ) 1) (a : G.Profile) (c : G.strategy i) :
    (revise id (fun a i => l * G.payoff a i) x a i).weights c =
      (x i).weights c + l * push G x i c a := by
  rw [revise, weights_mix _ _ (mul_mem hl (hG a i)), push, id]
  ring

/-- The average of `push` is the replicator dynamics. -/
private theorem iConvexComb_push (c : G.strategy i) :
    (independentProduct x).iConvexComb (push G x i c) = replicator G x i c := by
  have h₁ : ((independentProduct x).iConvexComb fun a =>
      (StdSimplex.single (R := ℝ) (a i)).weights c * G.payoff (deviate a i c) i) =
      (x i).weights c * G.expectedPayoff
        (deviate (G := G.mixedExtension) x i (StdSimplex.single c)) i := by
    rw [iConvexComb_independentProduct_mul x i
      (fun b => (StdSimplex.single (R := ℝ) b).weights c) (fun a => G.payoff (deviate a i c) i)
      (fun a b => by rw [deviate, deviate, Function.update_idem]), iConvexComb_weights_single,
      iConvexComb_independentProduct_deviate]
  have h₂ : (independentProduct x).iConvexComb (fun a => G.payoff a i) =
      G.expectedPayoff x i := by
    rw [iConvexComb_independentProduct, expectedPayoff]
  have h₃ (a : G.Profile) : push G x i c a =
      (StdSimplex.single (R := ℝ) (a i)).weights c * G.payoff (deviate a i c) i -
        (x i).weights c * G.payoff a i := by
    rw [push]
    by_cases h : a i = c
    · subst h
      rw [deviate, Function.update_eq_self]
      ring
    · rw [StdSimplex.weights_single, Finsupp.single_eq_of_ne (Ne.symm h)]
      ring
  rw [iConvexComb_congr fun a _ => h₃ a, iConvexComb_sub, h₁, iConvexComb_const_mul, h₂,
    replicator]
  ring

/-- **The average of one round.** On average, cross learning with the step `l` moves the strategies
by `l` times the replicator dynamics.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), equation
(6.15). -/
theorem iConvexComb_revise_cross (hG : ∀ a i, G.payoff a i ∈ Set.Icc (0 : ℝ) 1)
    (hl : l ∈ Set.Ioc (0 : ℝ) 1) (c : G.strategy i) :
    ((independentProduct x).iConvexComb fun a =>
      (revise id (fun a i => l * G.payoff a i) x a i).weights c) =
      (x i).weights c + l * replicator G x i c := by
  rw [iConvexComb_congr fun a _ => (weights_revise_cross hG hl a c).trans (add_comm _ _),
    iConvexComb_add_const, iConvexComb_const_mul, iConvexComb_push, add_comm]

/-! ### The distance to the replicator dynamics -/

omit [Fintype N] [DecidableEq N] in
private theorem abs_push_le (hG : ∀ a i, G.payoff a i ∈ Set.Icc (0 : ℝ) 1) (c : G.strategy i)
    (a : G.Profile) : |push G x i c a| ≤ 1 := by
  rw [push, abs_mul, abs_of_nonneg (hG a i).1]
  have h₁ := (x i).weights_nonneg c
  have h₂ := (x i).weights_apply_le_one c
  have h₃ := (StdSimplex.single (R := ℝ) (a i)).weights_nonneg c
  have h₄ := (StdSimplex.single (R := ℝ) (a i)).weights_apply_le_one c
  have h₅ : |(StdSimplex.single (R := ℝ) (a i)).weights c - (x i).weights c| ≤ 1 :=
    abs_le.2 ⟨by linarith, by linarith⟩
  nlinarith [(hG a i).1, (hG a i).2, abs_nonneg
    ((StdSimplex.single (R := ℝ) (a i)).weights c - (x i).weights c)]

private theorem abs_replicator_le (hG : ∀ a i, G.payoff a i ∈ Set.Icc (0 : ℝ) 1)
    (c : G.strategy i) : |replicator G x i c| ≤ 1 := by
  rw [← iConvexComb_push, abs_le]
  constructor
  · calc (-1 : ℝ) = (independentProduct x).iConvexComb fun _ => -1 := (iConvexComb_const _ _).symm
      _ ≤ _ := iConvexComb_mono fun a _ => (abs_le.1 (abs_push_le hG c a)).1
  · calc _ ≤ (independentProduct x).iConvexComb fun _ => (1 : ℝ) :=
          iConvexComb_mono fun a _ => (abs_le.1 (abs_push_le hG c a)).2
      _ = 1 := iConvexComb_const _ _

section Finite

variable [∀ i, Fintype (G.strategy i)]

/-- The sum of the absolute differences of all probabilities. -/
private noncomputable def dist₁ (x y : ∀ i, MixedStrategy (G.strategy i)) : ℝ :=
  ∑ p : Σ i, G.strategy i, |(x p.1).weights p.2 - (y p.1).weights p.2|

/-- The sum of the squares of the differences of all probabilities. -/
private noncomputable def dist₂ (x y : ∀ i, MixedStrategy (G.strategy i)) : ℝ :=
  ∑ p : Σ i, G.strategy i, ((x p.1).weights p.2 - (y p.1).weights p.2) ^ 2

omit [DecidableEq N] in
private theorem abs_sub_le_dist₁ (x y : ∀ i, MixedStrategy (G.strategy i)) (i : N)
    (c : G.strategy i) : |(x i).weights c - (y i).weights c| ≤ dist₁ x y :=
  Finset.single_le_sum
    (f := fun p : Σ i, G.strategy i => |(x p.1).weights p.2 - (y p.1).weights p.2|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ (⟨i, c⟩ : Σ i, G.strategy i))

omit [DecidableEq N] in
private theorem abs_prod_sub_prod_le (x y : ∀ i, MixedStrategy (G.strategy i)) (a : G.Profile) :
    |∏ j, (x j).weights (a j) - ∏ j, (y j).weights (a j)| ≤ dist₁ x y := by
  refine (abs_prod_weights_sub_le x y a).trans_eq ?_
  rw [dist₁, Fintype.sum_sigma]
  rfl

/-- The replicator dynamics are Lipschitz. -/
private theorem exists_abs_replicator_sub_le (hG : ∀ a i, G.payoff a i ∈ Set.Icc (0 : ℝ) 1) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (x y : ∀ i, MixedStrategy (G.strategy i)) (i : N) (c : G.strategy i),
      |replicator G x i c - replicator G y i c| ≤ L * dist₁ x y := by
  classical
  refine ⟨∑ _a : G.Profile, (2 : ℝ), by positivity, fun x y i c => ?_⟩
  have hr (x : ∀ i, MixedStrategy (G.strategy i)) :
      replicator G x i c = ∑ a : G.Profile, (∏ j, (x j).weights (a j)) * push G x i c a := by
    rw [← iConvexComb_push, iConvexComb_eq_univ_sum]
    simp only [independentProduct_weights]
  rw [hr, hr, ← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  have h₁ := abs_prod_sub_prod_le x y a
  have h₂ : |push G x i c a - push G y i c a| ≤ dist₁ x y := by
    have h₃ : push G x i c a - push G y i c a =
        -(G.payoff a i * ((x i).weights c - (y i).weights c)) := by
      rw [push, push]
      ring
    rw [h₃, abs_neg, abs_mul, abs_of_nonneg (hG a i).1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hG a i).2).trans (abs_sub_le_dist₁ x y i c)
  have h₄ : |∏ j, (y j).weights (a j)| ≤ 1 := by
    rw [abs_of_nonneg (Finset.prod_nonneg fun j _ => (y j).weights_nonneg _)]
    exact Finset.prod_le_one₀ (fun j _ => (y j).weights_nonneg _)
      fun j _ => (y j).weights_apply_le_one _
  calc |(∏ j, (x j).weights (a j)) * push G x i c a - (∏ j, (y j).weights (a j)) * push G y i c a|
      = |(∏ j, (x j).weights (a j) - ∏ j, (y j).weights (a j)) * push G x i c a +
          (∏ j, (y j).weights (a j)) * (push G x i c a - push G y i c a)| := by
        congr 1
        ring
    _ ≤ dist₁ x y * 1 + 1 * dist₁ x y := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul]
        exact add_le_add
          (mul_le_mul h₁ (abs_push_le hG c a) (abs_nonneg _) ((abs_nonneg _).trans h₁))
          (mul_le_mul h₄ h₂ (abs_nonneg _) zero_le_one)
    _ = _ := by ring

omit [DecidableEq N] in
private theorem dist₁_sq_le (x y : ∀ i, MixedStrategy (G.strategy i)) :
    dist₁ x y ^ 2 ≤ Fintype.card (Σ i, G.strategy i) * dist₂ x y := by
  have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Σ i, G.strategy i)))
    (f := fun p => |(x p.1).weights p.2 - (y p.1).weights p.2|)
  simp only [sq_abs, Finset.card_univ] at h
  exact h

omit [∀ i, Fintype (G.strategy i)] in
/-- One coordinate of the mean square after one round. -/
private theorem iConvexComb_sq_le (hG : ∀ a i, G.payoff a i ∈ Set.Icc (0 : ℝ) 1)
    (hl : l ∈ Set.Ioc (0 : ℝ) 1) (c : G.strategy i) {z z' f K : ℝ} (hK : 0 ≤ K)
    (hz : |z' - z - l * f| ≤ K * l * l) :
    ((independentProduct x).iConvexComb fun a =>
      ((revise id (fun a i => l * G.payoff a i) x a i).weights c - z') ^ 2) ≤
      (1 + 2 * l) * ((x i).weights c - z) ^ 2 + 3 * l * (replicator G x i c - f) ^ 2 +
        (3 * K ^ 2 + 1) * l ^ 2 := by
  have hl₀ := hl.1
  have h₁ : ((independentProduct x).iConvexComb fun a =>
      ((revise id (fun a i => l * G.payoff a i) x a i).weights c - z') ^ 2) ≤
      ((x i).weights c - z') ^ 2 + 2 * l * ((x i).weights c - z') * replicator G x i c + l ^ 2 := by
    calc _ ≤ (independentProduct x).iConvexComb fun a =>
          2 * l * ((x i).weights c - z') * push G x i c a +
            (((x i).weights c - z') ^ 2 + l ^ 2) := by
          refine iConvexComb_mono fun a _ => ?_
          rw [weights_revise_cross hG hl]
          have h := sq_le_one_iff_abs_le_one _ |>.2 (abs_push_le (x := x) hG c a)
          nlinarith [mul_le_mul_of_nonneg_left h (sq_nonneg l)]
      _ = _ := by
          rw [iConvexComb_add_const, iConvexComb_const_mul, iConvexComb_push]
          ring
  refine h₁.trans ?_
  obtain ⟨s, hs⟩ : ∃ s, s = (z' - z - l * f) / l ^ 2 := ⟨_, rfl⟩
  have hs' : z' = z + l * f + l ^ 2 * s := by
    rw [hs]
    field_simp
    ring
  have hsK : s ^ 2 ≤ K ^ 2 := by
    rw [sq_le_sq, abs_of_nonneg hK, hs, abs_div, abs_of_pos (by positivity : (0 : ℝ) < l ^ 2),
      div_le_iff₀ (by positivity)]
    linarith
  have hsK' := mul_le_mul_of_nonneg_left hsK (sq_nonneg l)
  generalize (x i).weights c = w at *
  generalize replicator G x i c = g at *
  subst hs'
  have hl₂ : l ^ 2 ≤ l := by nlinarith [hl.2]
  have hl₄ : l ^ 2 * (l ^ 2 * s ^ 2) ≤ l ^ 2 * s ^ 2 :=
    mul_le_of_le_one_left (by positivity) (hl₂.trans hl.2)
  have e₁ : 2 * l * ((w - z) * (g - f)) ≤ l * ((w - z) ^ 2 + (g - f) ^ 2) := by
    nlinarith [mul_nonneg hl₀.le (sq_nonneg ((w - z) - (g - f)))]
  have e₂ : -(2 * l ^ 2 * ((w - z) * s)) ≤ l ^ 2 * (w - z) ^ 2 + l ^ 2 * s ^ 2 := by
    nlinarith [mul_nonneg (sq_nonneg l) (sq_nonneg ((w - z) + s))]
  have e₃ : (l * (g - f) - l ^ 2 * s) ^ 2 ≤ 2 * (l ^ 2 * (g - f) ^ 2) + 2 * (l ^ 2 * s ^ 2) := by
    nlinarith [sq_nonneg (l * (g - f) + l ^ 2 * s)]
  have e₄ := mul_le_mul_of_nonneg_right hl₂ (sq_nonneg (w - z))
  have e₅ := mul_le_mul_of_nonneg_right hl₂ (sq_nonneg (g - f))
  have e₆ : (w - (z + l * f + l ^ 2 * s)) ^ 2 + 2 * l * (w - (z + l * f + l ^ 2 * s)) * g + l ^ 2 =
      (w - z) ^ 2 + 2 * l * ((w - z) * (g - f)) - 2 * l ^ 2 * ((w - z) * s) +
        (l * (g - f) - l ^ 2 * s) ^ 2 - (l * g) ^ 2 + l ^ 2 := by ring
  rw [e₆]
  nlinarith [sq_nonneg (l * g)]

/-- A path of the replicator dynamics is close to its tangent. -/
private theorem abs_path_sub_le (hG : ∀ a i, G.payoff a i ∈ Set.Icc (0 : ℝ) 1) {L : ℝ} (hL : 0 ≤ L)
    (hF : ∀ (x y : ∀ i, MixedStrategy (G.strategy i)) (i : N) (c : G.strategy i),
      |replicator G x i c - replicator G y i c| ≤ L * dist₁ x y)
    {y : ℝ → G.mixedExtension.Profile} (hy : IsReplicatorPath G y) {s : ℝ} (hs : 0 ≤ s)
    (hl : 0 < l) (i : N) (c : G.strategy i) :
    |(y (s + l) i).weights c - (y s i).weights c - l * replicator G (y s) i c| ≤
      L * Fintype.card (Σ i, G.strategy i) * l * l := by
  have hsub : Set.Icc s (s + l) ⊆ Set.Ici 0 := fun u hu => hs.trans hu.1
  have hmem : s ∈ Set.Icc s (s + l) := ⟨le_rfl, by linarith⟩
  have h₁ (i : N) (c : G.strategy i) (u : ℝ) (hu : u ∈ Set.Icc s (s + l)) :
      |(y u i).weights c - (y s i).weights c| ≤ l := by
    have h := (convex_Icc s (s + l)).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 1)
      (f := fun s => (y s i).weights c)
      (fun v hv => (hy v (hsub hv) i c).mono hsub) (fun v _ => abs_replicator_le hG c) hmem hu
    rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul, abs_of_nonneg (sub_nonneg.2 hu.1)] at h
    linarith [hu.2]
  have h₂ (u : ℝ) (hu : u ∈ Set.Icc s (s + l)) :
      dist₁ (y u) (y s) ≤ Fintype.card (Σ i, G.strategy i) * l := by
    rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
    exact Finset.sum_le_sum fun p _ => h₁ p.1 p.2 u hu
  have h₃ := (convex_Icc s (s + l)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (C := L * Fintype.card (Σ i, G.strategy i) * l)
    (f := fun u => (y u i).weights c - u * replicator G (y s) i c)
    (f' := fun u => replicator G (y u) i c - replicator G (y s) i c)
    (fun v hv => by
      have h := ((hy v (hsub hv) i c).mono hsub).sub
        ((hasDerivWithinAt_id v _).mul_const (replicator G (y s) i c))
      rw [one_mul] at h
      exact h)
    (fun v hv => (hF _ _ i c).trans (by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (h₂ v hv) hL)) hmem
    (show s + l ∈ Set.Icc s (s + l) from ⟨by linarith, le_rfl⟩)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, add_sub_cancel_left, abs_of_pos hl] at h₃
  refine (congrArg _ ?_).trans_le h₃
  ring

end Finite

/-- **Cross learning with small steps follows the replicator dynamics.** Take a finite game with
payoffs between zero and one, and a time `T`. Let the learning rule and the replicator dynamics
start at the same strategies. Then after `t ≤ T / l` rounds, the mean square of the difference
between each probability and the replicator dynamics at the time `l * t` is at most a constant
times `l`.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), §§6.4.2 and
6.4.3. -/
theorem exists_sq_le_mul [∀ i, Finite (G.strategy i)]
    (hG : ∀ a i, G.payoff a i ∈ Set.Icc (0 : ℝ) 1) (T : ℝ) :
    ∃ C : ℝ, ∀ l ∈ Set.Ioc (0 : ℝ) 1, ∀ y : ℝ → G.mixedExtension.Profile, IsReplicatorPath G y →
      ∀ t : ℕ, l * t ≤ T → ∀ i c, (crossLaw G l (y 0) t).iConvexComb
        (fun x => ((x i).weights c - (y (l * t) i).weights c) ^ 2) ≤ C * l := by
  classical
  have := fun i => Fintype.ofFinite (G.strategy i)
  obtain ⟨L, hL, hF⟩ := exists_abs_replicator_sub_le hG
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = Fintype.card (Σ i, G.strategy i) := ⟨_, rfl⟩
  have hD₀ : 0 ≤ D := hD ▸ Nat.cast_nonneg _
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = 2 + 3 * (D * (L ^ 2 * D)) := ⟨_, rfl⟩
  have hM₀ : 0 ≤ M := by rw [hM]; positivity
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = D * (3 * (L * D) ^ 2 + 1) := ⟨_, rfl⟩
  have hB₀ : 0 ≤ B := by rw [hB]; positivity
  refine ⟨B * T * Real.exp (M * T), fun l hl y hy t ht i c => ?_⟩
  have hl₀ := hl.1
  have hstep (x z z' : ∀ i, MixedStrategy (G.strategy i))
      (hz : ∀ i c, |(z' i).weights c - (z i).weights c - l * replicator G z i c| ≤
        L * D * l * l) :
      ((independentProduct x).iConvexComb fun a =>
        dist₂ (revise id (fun a i => l * G.payoff a i) x a) z') ≤
        (1 + M * l) * dist₂ x z + B * l ^ 2 := by
    simp only [dist₂]
    rw [iConvexComb_finsetSum]
    calc _ ≤ ∑ p : Σ i, G.strategy i, ((1 + 2 * l) * ((x p.1).weights p.2 -
          (z p.1).weights p.2) ^ 2 + 3 * l * (L ^ 2 * (D * dist₂ x z)) +
          (3 * (L * D) ^ 2 + 1) * l ^ 2) := by
          refine Finset.sum_le_sum fun p _ =>
            (iConvexComb_sq_le hG hl p.2 (by positivity) (hz p.1 p.2)).trans ?_
          have h₁ : (replicator G x p.1 p.2 - replicator G z p.1 p.2) ^ 2 ≤
              L ^ 2 * (D * dist₂ x z) := by
            rw [← sq_abs]
            calc _ ≤ (L * dist₁ x z) ^ 2 :=
                  pow_le_pow_left₀ (abs_nonneg _) (hF x z p.1 p.2) 2
              _ = L ^ 2 * dist₁ x z ^ 2 := mul_pow _ _ _
              _ ≤ _ := mul_le_mul_of_nonneg_left (hD ▸ dist₁_sq_le x z) (sq_nonneg _)
          linarith [mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ 3 * l)]
      _ = _ := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
            Finset.sum_const, Finset.card_univ, nsmul_eq_mul, nsmul_eq_mul, ← hD, hM, hB, dist₂]
          ring
  have hmain (t : ℕ) : (crossLaw G l (y 0) t).iConvexComb (fun x => dist₂ x (y (l * t))) ≤
      B * l ^ 2 * t * (1 + M * l) ^ t := by
    induction t with
    | zero =>
      rw [crossLaw, law, Function.iterate_zero, id, iConvexComb_single]
      simp [dist₂]
    | succ t ih =>
      rw [iConvexComb_crossLaw_succ]
      calc _ ≤ (crossLaw G l (y 0) t).iConvexComb fun x =>
            (1 + M * l) * dist₂ x (y (l * t)) + B * l ^ 2 := by
            refine iConvexComb_mono fun x _ => hstep x _ _ fun i c => ?_
            have h := abs_path_sub_le hG hL hF hy (s := l * t) (by positivity) hl₀ i c
            rw [← hD] at h
            rw [Nat.cast_succ, mul_add, mul_one]
            exact h
        _ ≤ (1 + M * l) * (B * l ^ 2 * t * (1 + M * l) ^ t) + B * l ^ 2 := by
            rw [iConvexComb_add_const, iConvexComb_const_mul]
            exact add_le_add_left (mul_le_mul_of_nonneg_left ih (by positivity)) _
        _ ≤ (1 + M * l) * (B * l ^ 2 * t * (1 + M * l) ^ t) +
            B * l ^ 2 * (1 + M * l) ^ (t + 1) := by
            have h : 1 ≤ (1 + M * l) ^ (t + 1) := one_le_pow₀ (by nlinarith)
            exact add_le_add_right (le_mul_of_one_le_right (by positivity) h) _
        _ = _ := by
            rw [Nat.cast_succ]
            ring
  have h₁ : (1 + M * l) ^ t ≤ Real.exp (M * T) := by
    calc (1 + M * l) ^ t ≤ Real.exp (M * l) ^ t :=
          pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (M * l)]) t
      _ = Real.exp (M * (l * t)) := by
          rw [← Real.exp_nat_mul]
          congr 1
          ring
      _ ≤ _ := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ht hM₀)
  calc _ ≤ (crossLaw G l (y 0) t).iConvexComb (fun x => dist₂ x (y (l * t))) :=
        iConvexComb_mono fun x _ => Finset.single_le_sum
          (f := fun p : Σ i, G.strategy i =>
            ((x p.1).weights p.2 - (y (l * t) p.1).weights p.2) ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ (⟨i, c⟩ : Σ i, G.strategy i))
    _ ≤ B * l ^ 2 * t * (1 + M * l) ^ t := hmain t
    _ = B * l * (l * t) * (1 + M * l) ^ t := by ring
    _ ≤ B * l * T * Real.exp (M * T) :=
        mul_le_mul (mul_le_mul_of_nonneg_left ht (by positivity)) h₁ (by positivity)
          (mul_nonneg (by positivity) (le_trans (by positivity) ht))
    _ = _ := by ring

/-! ### Actions that are always better -/

/-- If the action `c` is always better by at least `g`, then the average of `exp (-g p / l)` does
not grow. Here `p` is the probability of `c`. -/
private theorem iConvexComb_exp_le (hG : ∀ a i, G.payoff a i ∈ Set.Icc (0 : ℝ) 1)
    (hl : l ∈ Set.Ioc (0 : ℝ) 1) {c : G.strategy i} {g : ℝ} (hg : 0 ≤ g) (hg₁ : g ≤ 1)
    (hc : ∀ a b, b ≠ c → G.payoff (deviate a i b) i + g ≤ G.payoff (deviate a i c) i) :
    ((independentProduct x).iConvexComb fun a => Real.exp
      (-(g / l) * (revise id (fun a i => l * G.payoff a i) x a i).weights c)) ≤
      Real.exp (-(g / l) * (x i).weights c) := by
  classical
  have hl₀ := hl.1
  obtain ⟨p, hp⟩ : ∃ p, p = (x i).weights c := ⟨_, rfl⟩
  have hp₀ : 0 ≤ p := hp ▸ (x i).weights_nonneg c
  have hp₁ : p ≤ 1 := hp ▸ (x i).weights_apply_le_one c
  have he (a : G.Profile) : Real.exp
      (-(g / l) * (revise id (fun a i => l * G.payoff a i) x a i).weights c) =
      Real.exp (-(g / l) * p) * Real.exp (-g * push G x i c a) := by
    rw [weights_revise_cross hG hl, ← Real.exp_add, hp]
    congr 1
    field_simp
    ring
  rw [iConvexComb_congr fun a _ => he a, iConvexComb_const_mul, ← hp]
  refine mul_le_of_le_one_right (Real.exp_pos _).le ?_
  -- Fix the actions of the other players and average over the own action.
  rw [← iConvexComb_independentProduct_resample x i, iConvexComb_comm]
  refine (iConvexComb_mono (g := fun _ => (1 : ℝ)) fun a _ => ?_).trans_eq (iConvexComb_const _ _)
  have hu := hG (deviate a i c) i
  obtain ⟨u, hu'⟩ : ∃ u, u = G.payoff (deviate a i c) i := ⟨_, rfl⟩
  rw [← hu'] at hu
  have hexp {z : ℝ} (hz : |z| ≤ 1) : Real.exp z ≤ 1 + z + z ^ 2 := by
    linarith [(abs_le.1 (Real.abs_exp_sub_one_sub_id_le hz)).2]
  have h₁ (b : G.strategy i) : Real.exp (-g * push G x i c (Function.update a i b)) ≤
      (g ^ 2 * (1 - p) ^ 2 - g * u - g ^ 2 * p ^ 2 + g ^ 2 * p) *
        (StdSimplex.single (R := ℝ) b).weights c + (1 + g * u * p + g ^ 2 * p ^ 2 - g ^ 2 * p) := by
    have hz : |-g * push G x i c (Function.update a i b)| ≤ 1 := by
      rw [abs_mul, abs_neg, abs_of_nonneg hg]
      exact (mul_le_of_le_one_right hg (abs_push_le hG c _)).trans hg₁
    refine (hexp hz).trans ?_
    rw [push, Function.update_self, ← hp]
    by_cases hb : b = c
    · subst hb
      rw [StdSimplex.weights_single, Finsupp.single_eq_same]
      rw [deviate] at hu'
      rw [← hu']
      have h : (g * (1 - p)) ^ 2 * u ^ 2 ≤ (g * (1 - p)) ^ 2 * 1 :=
        mul_le_mul_of_nonneg_left (pow_le_one₀ hu.1 hu.2) (sq_nonneg _)
      nlinarith
    · have hv := hG (deviate a i b) i
      have hv' := hc a b hb
      rw [← hu'] at hv'
      rw [deviate] at hv hv'
      rw [StdSimplex.weights_single, Finsupp.single_eq_of_ne (Ne.symm hb)]
      have h : (g * p) ^ 2 * G.payoff (Function.update a i b) i ^ 2 ≤ (g * p) ^ 2 * 1 :=
        mul_le_mul_of_nonneg_left (pow_le_one₀ hv.1 hv.2) (sq_nonneg _)
      nlinarith [mul_le_mul_of_nonneg_left hv' (mul_nonneg hg hp₀)]
  calc _ ≤ (x i).iConvexComb fun b => (g ^ 2 * (1 - p) ^ 2 - g * u - g ^ 2 * p ^ 2 + g ^ 2 * p) *
        (StdSimplex.single (R := ℝ) b).weights c + (1 + g * u * p + g ^ 2 * p ^ 2 - g ^ 2 * p) :=
        iConvexComb_mono fun b _ => h₁ b
    _ = 1 := by
        rw [iConvexComb_add_const, iConvexComb_const_mul, iConvexComb_weights_single, ← hp]
        ring

private theorem iConvexComb_crossLaw_exp_le (hG : ∀ a i, G.payoff a i ∈ Set.Icc (0 : ℝ) 1)
    (hl : l ∈ Set.Ioc (0 : ℝ) 1) {c : G.strategy i} {g : ℝ} (hg : g ∈ Set.Icc (0 : ℝ) 1)
    (hc : ∀ a b, b ≠ c → G.payoff (deviate a i b) i + g ≤ G.payoff (deviate a i c) i) (t : ℕ) :
    ((crossLaw G l x t).iConvexComb fun y => Real.exp (-(g / l) * (y i).weights c)) ≤
      Real.exp (-(g / l) * (x i).weights c) := by
  induction t with
  | zero =>
    rw [crossLaw, law, Function.iterate_zero, id, iConvexComb_single]
  | succ t ih =>
    rw [iConvexComb_crossLaw_succ]
    exact (iConvexComb_mono fun y _ => iConvexComb_exp_le hG hl hg.1 hg.2 hc).trans ih

private theorem exists_eventWeight_le [∀ i, Finite (G.strategy i)] [∀ i, Nonempty (G.strategy i)]
    (hG : ∀ a i, G.payoff a i ∈ Set.Ioo (0 : ℝ) 1) (hl : l ∈ Set.Ioc (0 : ℝ) 1) {c : G.Profile}
    {g : ℝ} (hg : g ∈ Set.Icc (0 : ℝ) 1) (s : Finset N)
    (hc : ∀ i ∈ s, ∀ a b, b ≠ c i →
      G.payoff (deviate a i b) i + g ≤ G.payoff (deviate a i (c i)) i) :
    ∃ C q : ℝ, 0 < q ∧ q < 1 ∧ ∀ (x : ∀ i, MixedStrategy (G.strategy i)) (t : ℕ), ∀ δ > 0, δ ≤ 1 →
      eventWeight (crossLaw G l x t) {y | ∃ i ∈ s, (y i).weights (c i) < 1 - δ} ≤
        ∑ i ∈ s, Real.exp (-(g / l) * ((x i).weights (c i) - δ)) + C * q ^ t / √δ := by
  classical
  have hG' (a i) : G.payoff a i ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self (hG a i)
  have hgl : 0 ≤ g / l := div_nonneg hg.1 hl.1.le
  obtain ⟨C, q, hq₀, hq₁, h⟩ := exists_far_le (τ := id) (ρ := fun a i => l * G.payoff a i)
    (fun a => ⟨a, rfl, .refl⟩) fun a i =>
      ⟨mul_pos hl.1 (hG a i).1, (mul_le_of_le_one_left (hG a i).1.le hl.2).trans_lt (hG a i).2⟩
  refine ⟨C, q, hq₀, hq₁, fun x t δ hδ hδ₁ => ?_⟩
  refine le_trans ?_ (add_le_add_right (h x t δ hδ hδ₁) _)
  have h₁ (i : N) (hi : i ∈ s) : ((crossLaw G l x t).iConvexComb fun y =>
      Real.exp (g / l * δ) * Real.exp (-(g / l) * (y i).weights (c i))) ≤
      Real.exp (-(g / l) * ((x i).weights (c i) - δ)) := by
    rw [iConvexComb_const_mul]
    refine (mul_le_mul_of_nonneg_left (iConvexComb_crossLaw_exp_le hG' hl hg (hc i hi) t)
      (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add]
    congr 1
    ring
  refine le_trans ?_ (add_le_add_left (Finset.sum_le_sum h₁) _)
  rw [← iConvexComb_finsetSum, eventWeight, eventWeight, crossLaw, ← iConvexComb_add]
  refine iConvexComb_mono fun y _ => ?_
  have hpos (i : N) : 0 ≤ Real.exp (g / l * δ) * Real.exp (-(g / l) * (y i).weights (c i)) := by
    positivity
  rw [Set.indicator_apply, Set.indicator_apply]
  by_cases h₂ : ∀ a : G.Profile, id a = a → ¬Close δ a y
  · rw [ite_eq_left (show y ∈ {y | ∀ a : G.Profile, id a = a → ¬Close δ a y} from h₂)]
    have := Finset.sum_nonneg fun i (_ : i ∈ s) => hpos i
    split_ifs <;> linarith
  · rw [ite_eq_right (show y ∉ {y | ∀ a : G.Profile, id a = a → ¬Close δ a y} from h₂), add_zero]
    split_ifs with h₄
    · obtain ⟨i, hi, hlt⟩ := h₄
      push Not at h₂
      obtain ⟨a, -, ha⟩ := h₂
      have hne : a i ≠ c i := fun h => by
        have := ha i
        rw [h] at this
        linarith
      have hsum : (y i).weights (a i) + (y i).weights (c i) ≤ 1 := by
        have := Fintype.ofFinite (G.strategy i)
        rw [← Finset.sum_pair hne, ← (y i).total, Finsupp.sum_fintype _ _ fun _ => rfl]
        exact Finset.sum_le_univ_sum_of_nonneg fun b => (y i).weights_nonneg b
      have h₅ : 1 ≤ Real.exp (g / l * δ) * Real.exp (-(g / l) * (y i).weights (c i)) := by
        rw [← Real.exp_add]
        refine Real.one_le_exp ?_
        nlinarith [mul_nonneg hgl (show 0 ≤ δ - (y i).weights (c i) by linarith [ha i])]
      exact h₅.trans (Finset.single_le_sum (f := fun i => Real.exp (g / l * δ) *
        Real.exp (-(g / l) * (y i).weights (c i))) (fun i _ => hpos i) hi)
    · exact Finset.sum_nonneg fun i _ => hpos i

/-- **An action that is always better is learned.** Let the payoffs of a finite game be between zero
and one. For the player `i`, let the action `c` be better than each other action by at least `g`,
for all actions of the other players. Then in the end, the player uses `c` almost always. If `p`
is the probability of `c` at the start, then the probability of the opposite is at most
`exp (-g p / l)`, up to terms for the distance `δ` and the time `t`. This is very small for small
steps `l`. The numbers `C` and `q` depend on `l`, so the players may need more time for smaller
steps. -/
theorem exists_lt_le_of_dominant [∀ i, Finite (G.strategy i)] [∀ i, Nonempty (G.strategy i)]
    (hG : ∀ a i, G.payoff a i ∈ Set.Ioo (0 : ℝ) 1) (hl : l ∈ Set.Ioc (0 : ℝ) 1) {c : G.strategy i}
    {g : ℝ} (hg : g ∈ Set.Icc (0 : ℝ) 1)
    (hc : ∀ a b, b ≠ c → G.payoff (deviate a i b) i + g ≤ G.payoff (deviate a i c) i) :
    ∃ C q : ℝ, 0 < q ∧ q < 1 ∧ ∀ (x : ∀ i, MixedStrategy (G.strategy i)) (t : ℕ), ∀ δ > 0, δ ≤ 1 →
      eventWeight (crossLaw G l x t) {y | (y i).weights c < 1 - δ} ≤
        Real.exp (-(g / l) * ((x i).weights c - δ)) + C * q ^ t / √δ := by
  obtain ⟨d, rfl⟩ : ∃ d : G.Profile, d i = c :=
    ⟨Function.update (fun _ => Classical.arbitrary _) i c, Function.update_self _ _ _⟩
  simpa using exists_eventWeight_le (c := d) hG hl hg {i} (by simpa using hc)

/-- **The equilibrium is learned.** Let the payoffs of a finite game be between zero and one. For
each player `i`, let the action `c i` be better than each other action by at least `g`, for all
actions of the other players. Then in the end, all players use these actions almost always. For
small steps `l`, the probability of the opposite is very small. -/
theorem exists_not_close_le_of_dominant [∀ i, Finite (G.strategy i)]
    [∀ i, Nonempty (G.strategy i)] (hG : ∀ a i, G.payoff a i ∈ Set.Ioo (0 : ℝ) 1)
    (hl : l ∈ Set.Ioc (0 : ℝ) 1) {c : G.Profile} {g : ℝ} (hg : g ∈ Set.Icc (0 : ℝ) 1)
    (hc : ∀ i a b, b ≠ c i →
      G.payoff (deviate a i b) i + g ≤ G.payoff (deviate a i (c i)) i) :
    ∃ C q : ℝ, 0 < q ∧ q < 1 ∧ ∀ (x : ∀ i, MixedStrategy (G.strategy i)) (t : ℕ), ∀ δ > 0, δ ≤ 1 →
      eventWeight (crossLaw G l x t) {y | ¬Close δ c y} ≤
        ∑ i, Real.exp (-(g / l) * ((x i).weights (c i) - δ)) + C * q ^ t / √δ := by
  have h (y : ∀ i, MixedStrategy (G.strategy i)) (δ : ℝ) :
      ¬Close δ c y ↔ ∃ i ∈ Finset.univ, (y i).weights (c i) < 1 - δ := by
    simp only [Close, not_forall, not_le, Finset.mem_univ, true_and]
  simp only [h]
  exact exists_eventWeight_le hG hl hg Finset.univ fun i _ => hc i

end

end GameTheoryLib.Reinforcement
