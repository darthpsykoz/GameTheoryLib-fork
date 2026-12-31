module

public import GameTheoryLib.Examples.NormalForm.MultipleAntennasExistence
public import GameTheoryLib.NormalForm.CorrelatedConcave
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Users with several antennas and one receiver

Each user chooses a covariance matrix for its antennas, and the rates are averages over the states
of the channel. The receiver has several antennas. A public signal tells in which order the receiver
decodes the users, and a user can choose another matrix for each signal. The interference of a user
comes from all users that are decoded later or at the same time.

This has two well-known cases. If all users are decoded at the same time, then each user treats all
others as noise. If all users have different places in the order, then the receiver removes the
signals that it has already decoded. We use one proof for both cases and for all orders in between.

There is always an equilibrium (see `MultipleAntennasExistence`). At two equilibria, the received
signal of each group of users that are decoded at the same time is the same for almost all channels.
This also holds if the choices follow a correlated equilibrium.
-/

namespace GameTheoryLib.Examples.MultipleAntennas

@[expose] public section

open Convexity Filter Function MathlibExtras Matrix MeasureTheory Set
open scoped ComplexOrder

variable {N S R Ω : Type*} {T : N → Type*} [Fintype N] [Fintype R]
  [DecidableEq R] [∀ i, Fintype (T i)]
variable [DecidableEq N] [Fintype S] [MeasurableSpace Ω]
variable {ν : Measure Ω} {H : Ω → ∀ i, Matrix R (T i) ℂ} {p : S → ℝ} {r : S → N → ℕ}
  {C : ∀ i, Set (S → Matrix (T i) (T i) ℂ)}

/-! ### The payoffs only depend on the received signals -/

private theorem payoff_congr {x y : ∀ i, S → Matrix (T i) (T i) ℂ}
    (h : ∀ s, p s ≠ 0 → ∀ᵐ ω ∂ν, ∀ j,
      signal (H ω) (fun j => x j s) j = signal (H ω) (fun j => y j s) j) :
    (game ν H p r C).payoff x = (game ν H p r C).payoff y := by
  funext i
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases hs : p s = 0
  · rw [hs, zero_mul, zero_mul]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [h s hs] with ω hω
  simp only [covariance, hω]

/-- If the received signals are the same for almost all channels, then a profile is an equilibrium
if and only if the other one is. Public signals with probability zero do not count. -/
theorem isNashEquilibrium_congr {σ τ : (game ν H p r C).toStrategicGame.Profile}
    (h : ∀ s, p s ≠ 0 → ∀ᵐ ω ∂ν, ∀ j,
      signal (H ω) (fun j => (σ j).val s) j = signal (H ω) (fun j => (τ j).val s) j) :
    (game ν H p r C).toStrategicGame.IsNashEquilibrium σ ↔
      (game ν H p r C).toStrategicGame.IsNashEquilibrium τ := by
  refine forall_congr' fun i => forall_congr' fun a => ?_
  have h₁ : (game ν H p r C).payoff (fun j => (update σ i a j).val) =
      (game ν H p r C).payoff fun j => (update τ i a j).val := by
    refine payoff_congr fun s hs => ?_
    filter_upwards [h s hs] with ω hω j
    rcases eq_or_ne j i with rfl | hj
    · simp only [signal, update_self]
    · have h₂ := hω j
      simp only [signal, update_of_ne hj] at h₂ ⊢
      exact h₂
  have h₃ : (game ν H p r C).payoff (fun j => (σ j).val) =
      (game ν H p r C).payoff fun j => (τ j).val := payoff_congr h
  change (game ν H p r C).payoff (fun j => (update σ i a j).val) i ≤
      (game ν H p r C).payoff (fun j => (σ j).val) i ↔
    (game ν H p r C).payoff (fun j => (update τ i a j).val) i ≤
      (game ν H p r C).payoff (fun j => (τ j).val) i
  rw [h₁, h₃]

/-- If the channel of a user is almost always zero and the user has two different choices, then the
equilibrium is not unique. -/
theorem not_existsUnique_of_ae_eq_zero {i : N} (hi : ∀ᵐ ω ∂ν, H ω i = 0)
    (hC : (C i).Nontrivial) : ¬∃! τ, (game ν H p r C).toStrategicGame.IsNashEquilibrium τ := by
  rintro ⟨τ, hτ, hu⟩
  obtain ⟨a, ha, hne⟩ := hC.exists_ne (τ i).val
  let σ : (game ν H p r C).toStrategicGame.Profile := update τ i ⟨a, ha⟩
  have hσ : (game ν H p r C).toStrategicGame.IsNashEquilibrium σ := by
    refine (isNashEquilibrium_congr fun s _ => ?_).2 hτ
    filter_upwards [hi] with ω hω j
    rcases eq_or_ne j i with rfl | hj
    · simp [signal, hω]
    · have h : σ j = τ j := update_of_ne hj _ _
      rw [signal, signal, h]
  refine hne ?_
  rw [← hu σ hσ]
  have h : σ i = ⟨a, ha⟩ := update_self i _ _
  rw [h]

/-! ### Uniqueness -/

/-- The channel tells different covariance matrices apart: if the sum of the received signals is
zero for almost all channels, then all matrices are zero. The matrices need not be positive. -/
def Separates (ν : Measure Ω) (H : Ω → ∀ i, Matrix R (T i) ℂ) : Prop :=
  ∀ x : ∀ i, Matrix (T i) (T i) ℂ, (∀ᵐ ω ∂ν, ∑ i, signal (H ω) x i = 0) → x = 0

private theorem eq_of_separates (hC : IsRegular ν H C) (hp : ∀ s, 0 < p s)
    (hsep : Separates ν H) {τ : (game ν H p r C).toStrategicGame.Profile}
    (hτ : (game ν H p r C).toStrategicGame.IsNashEquilibrium τ)
    (μ : StdSimplex ℝ (game ν H p r C).toStrategicGame.Profile)
    (hμ : (game ν H p r C).toStrategicGame.IsCorrelatedEquilibrium μ)
    (σ : (game ν H p r C).toStrategicGame.Profile) (hσ : σ ∈ μ.weights.support) : σ = τ := by
  refine funext fun i => Subtype.ext (funext fun s => ?_)
  -- Only compare the users of the group of user `i`.
  have h := hsep (fun j => if r s j = r s i then (σ j).val s - (τ j).val s else 0) (by
    filter_upwards [sum_signal_eq hC (fun s => (hp s).le) hμ hτ hσ (hp s)] with ω hω
    have h₁ := sub_eq_zero.2 (hω (r s i))
    rw [← Finset.sum_sub_distrib, Finset.sum_filter] at h₁
    rw [← h₁]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp [signal, Matrix.mul_sub, Matrix.sub_mul, *])
  have h₂ := congrFun h i
  simp only [ite_true, Pi.zero_apply] at h₂
  exact sub_eq_zero.1 h₂

/-- **There is exactly one equilibrium**, if the channel tells different covariance matrices apart
and all public signals have a positive probability.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), Theorems 187
and 188. The book refers to Belmega et al. (2010) for the proof. We have not compared the paper. -/
theorem existsUnique_isNashEquilibrium (hC : IsRegular ν H C) (hp : ∀ s, 0 < p s)
    (hne : ∀ i, (C i).Nonempty) (hsep : Separates ν H) :
    ∃! τ, (game ν H p r C).toStrategicGame.IsNashEquilibrium τ := by
  obtain ⟨τ, hτ⟩ := exists_isNashEquilibrium (r := r) hC (fun s => (hp s).le) hne
  exact ⟨τ, hτ, fun σ hσ => (hτ.isCorrelatedEquilibrium_iff_of_forall_mem_support
    (eq_of_separates hC hp hsep hτ)).2 σ hσ⟩

/-- **There is only one correlated equilibrium.** It recommends the equilibrium with probability
one.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), §8.2.2.1,
page 220, if each user treats all others as noise. -/
theorem isCorrelatedEquilibrium_iff (hC : IsRegular ν H C) (hp : ∀ s, 0 < p s)
    (hsep : Separates ν H) {τ : (game ν H p r C).toStrategicGame.Profile}
    (hτ : (game ν H p r C).toStrategicGame.IsNashEquilibrium τ)
    (μ : StdSimplex ℝ (game ν H p r C).toStrategicGame.Profile) :
    (game ν H p r C).toStrategicGame.IsCorrelatedEquilibrium μ ↔ μ = .single τ :=
  (hτ.isCorrelatedEquilibrium_iff_of_forall_mem_support (eq_of_separates hC hp hsep hτ)).1 μ

end

end GameTheoryLib.Examples.MultipleAntennas
