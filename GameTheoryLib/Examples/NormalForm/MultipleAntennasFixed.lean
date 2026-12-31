module

public import GameTheoryLib.Examples.NormalForm.MultipleAntennasFading
public import Mathlib.LinearAlgebra.LinearIndependent.Defs

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp

/-!
# Several antennas and fixed channels

Now the channel does not change. If the receiver decodes the users one after the other in a random
order, then there is still exactly one equilibrium. It is enough that no channel is zero and that
all orders have a positive probability. The channels can have a small rank. This holds for the three
kinds of budgets of the book.

At two equilibria, the received signals of each user are the same. A user does not send in a
direction that does not reach the receiver, because it could use this power for all directions. So
the covariance matrices are also the same.

If each user treats all others as noise, then there is exactly one equilibrium if the columns of all
channels together are linearly independent. We do not treat other channels in this case.
-/

namespace GameTheoryLib.Examples.MultipleAntennas

@[expose] public section

open Convexity Filter Function MathlibExtras Matrix MeasureTheory Set
open scoped ComplexOrder

variable {N S R : Type*} {T : N → Type*} [Fintype N] [DecidableEq N] [Fintype S] [Fintype R]
  [DecidableEq R] [∀ i, Fintype (T i)] {h : ∀ i, Matrix R (T i) ℂ} {p : S → ℝ} {r : S → N → ℕ}
  {C : ∀ i, Set (S → Matrix (T i) (T i) ℂ)} {P : N → ℝ}

/-- The game with the fixed channel `h`. -/
noncomputable abbrev fixedGame (h : ∀ i, Matrix R (T i) ℂ) (p : S → ℝ) (r : S → N → ℕ)
    (C : ∀ i, Set (S → Matrix (T i) (T i) ℂ)) :
    ConstrainedGame N (fun i => S → Matrix (T i) (T i) ℂ) ℝ :=
  game (Measure.dirac ()) (fun _ => h) p r C

omit [Fintype N] [DecidableEq N] [Fintype S] [Fintype R] [DecidableEq R] [∀ i, Fintype (T i)] in
/-- A fixed channel satisfies the conditions of the game. -/
theorem isRegular_fixed (hv : ∀ i, Convex ℝ (C i)) (hc : ∀ i, IsCompact (C i))
    (hpsd : ∀ i, ∀ x ∈ C i, ∀ s, (x s).PosSemidef) :
    IsRegular (Measure.dirac ()) (fun _ => h) C :=
  ⟨aestronglyMeasurable_const, fun _ _ _ => integrable_const _, hv, hc, hpsd⟩

omit [Fintype S] [DecidableEq N] [Fintype R] [DecidableEq R] in
/-- **All users at the same time.** If the columns of all channels together are linearly
independent, then the channel tells different covariance matrices apart.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), §8.2.1.1,
page 213, where the condition is that the matrix of all channels has full column rank. The second
condition of the book follows from this one. -/
theorem separates_fixed
    (hh : LinearIndependent ℂ fun (c : Σ i, T i) (a : R) => h c.1 a c.2) :
    Separates (Measure.dirac ()) fun _ : Unit => h := by
  intro x hx
  have h₀ : ∑ i, signal h x i = 0 := by simpa using hx
  have hli := Fintype.linearIndependent_iff.1 hh
  -- First remove the channels on the left, then the channels on the right.
  have h₁ (i : N) (b : T i) (a : R) : (x i * (h i)ᴴ) b a = 0 := by
    refine hli (fun c => (x c.1 * (h c.1)ᴴ) c.2 a) ?_ ⟨i, b⟩
    funext a'
    have h₂ := congrFun (congrFun h₀ a') a
    rw [Matrix.sum_apply] at h₂
    rw [Finset.sum_apply, Fintype.sum_sigma]
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h₂
    rw [signal, Matrix.mul_assoc, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun c _ => mul_comm _ _
  classical
  funext i
  ext b b'
  have h₃ := hli (fun c => if hc : c.1 = i then star (x i b (hc ▸ c.2)) else 0) (by
    funext a
    rw [Finset.sum_apply, Fintype.sum_sigma, Finset.sum_eq_single i (fun j _ hj => by simp [hj])
      (by simp)]
    have h₄ := congrArg star (h₁ i b a)
    rw [Matrix.mul_apply, star_sum] at h₄
    simpa [mul_comm] using h₄) ⟨i, b'⟩
  simpa using h₃

/-- **All users at the same time.** If the columns of all channels together are linearly
independent, then there is exactly one equilibrium.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), §8.2.1.1,
page 213. -/
theorem existsUnique_isNashEquilibrium_fixed_sameTime
    (hh : LinearIndependent ℂ fun (c : Σ i, T i) (a : R) => h c.1 a c.2) (hP : ∀ i, 0 ≤ P i) :
    ∃! τ, (fixedGame h (fun _ : Unit => 1) (fun _ _ => 0)
      fun i => budget (fun _ => 1) (P i)).toStrategicGame.IsNashEquilibrium τ :=
  existsUnique_isNashEquilibrium (isRegular_fixed (fun _ => convex_budget)
    (fun _ => isCompact_budget fun _ => one_pos) fun _ _ hx => hx.1) (fun _ => one_pos)
    (fun i => nonempty_budget (hP i)) (separates_fixed hh)

/-! ### One user after the other -/

omit [Fintype N] [DecidableEq N] in
/-- More power in all directions gives a positive slope if the channel is not zero. -/
private theorem trace_inv_mul_pos {X : Matrix R R ℂ} (hX : X.PosDef) {i : N} (hi : h i ≠ 0) :
    0 < RCLike.re (X⁻¹ * (h i * (h i)ᴴ)).trace := by
  have hp := hX.inv.posSemidef.conjTranspose_mul_mul_same (h i)
  have h₁ : (X⁻¹ * (h i * (h i)ᴴ)).trace = ((h i)ᴴ * X⁻¹ * h i).trace := by
    rw [← Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc]
  rw [h₁]
  have h₂ := RCLike.nonneg_iff.1 hp.trace_nonneg
  refine h₂.1.lt_of_ne fun h₀ => hi ?_
  have h₃ : (h i)ᴴ * X⁻¹ * h i = 0 :=
    hp.trace_eq_zero_iff.1 (RCLike.ext (by simpa using h₀.symm) (by simpa using h₂.2))
  ext a b
  classical
  have h₄ : h i *ᵥ Pi.single b 1 = 0 := by
    by_contra hne
    have h₅ := hX.inv.dotProduct_mulVec_pos hne
    have h₆ : star (h i *ᵥ Pi.single b 1) ⬝ᵥ (X⁻¹ *ᵥ (h i *ᵥ Pi.single b 1)) =
        star (Pi.single b 1) ⬝ᵥ (((h i)ᴴ * X⁻¹ * h i) *ᵥ Pi.single b 1) := by
      rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]
    rw [h₆, h₃, zero_mulVec, dotProduct_zero] at h₅
    exact h₅.false
  simpa using congrFun h₄ a

/-- For each signal, only the power counts for the set, and not the direction. -/
def OnlyPower {A : Type*} [Fintype A] (C : Set (S → Matrix A A ℂ)) : Prop :=
  ∀ x ∈ C, ∀ y : S → Matrix A A ℂ, (∀ s, (y s).PosSemidef) →
    (∀ s, RCLike.re (y s).trace = RCLike.re (x s).trace) → y ∈ C

/-- A budget for the average power only depends on the power. -/
theorem onlyPower_budget {A : Type*} [Fintype A] {P : ℝ} : OnlyPower (budget (A := A) p P) :=
  fun _ hx _ hy htr => ⟨hy, by simpa only [htr] using hx.2⟩

omit [Fintype S] in
/-- A budget for each signal only depends on the power. -/
theorem onlyPower_spatial {A : Type*} [Fintype A] {P : ℝ} : OnlyPower (spatial (A := A) S P) :=
  fun _ hx _ hy htr s => ⟨hy s, (htr s).trans_le (hx s).2⟩

/-- **At an equilibrium, no user wastes power.** If a direction `u` does not reach the receiver,
then the covariance matrix is zero in this direction. -/
theorem mulVec_eq_zero_of_isNashEquilibrium (hp : ∀ s, 0 < p s)
    (hC : IsRegular (Measure.dirac ()) (fun _ => h) C)
    {σ : (fixedGame h p r C).toStrategicGame.Profile}
    (hσ : (fixedGame h p r C).toStrategicGame.IsNashEquilibrium σ) {i : N} (hC' : OnlyPower (C i))
    (hi : h i ≠ 0) (s : S) {u : T i → ℂ} (hu : h i *ᵥ u = 0) : (σ i).val s *ᵥ u = 0 := by
  classical
  by_contra hne
  set Q := (σ i).val s with hQ
  have hQp : Q.PosSemidef := hC.posSemidef i _ (σ i).property s
  have hu₀ : u ≠ 0 := fun h₀ => hne (by rw [h₀, mulVec_zero])
  obtain ⟨b₀, -⟩ := Function.ne_iff.1 hu₀
  have hcard : (0 : ℝ) < Fintype.card (T i) := Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨b₀⟩)
  let c : ℝ := RCLike.re (star u ⬝ᵥ u)
  have hc₁ : ((c : ℝ) : ℂ) = star u ⬝ᵥ u := by
    have h₁ : (0 : ℂ) ≤ star u ⬝ᵥ u := dotProduct_star_self_nonneg u
    exact (RCLike.ext_iff.2 ⟨by simp [c], by simp [(RCLike.nonneg_iff.1 h₁).2]⟩)
  have hc : 0 < c := by
    have h₁ : (0 : ℂ) < star u ⬝ᵥ u := dotProduct_star_self_pos_iff.2 hu₀
    exact (RCLike.pos_iff.1 h₁).1
  -- The power in the direction `u`.
  let q : ℝ := RCLike.re (star u ⬝ᵥ (Q *ᵥ u))
  have hq : 0 < q := by
    have h₁ := hQp.dotProduct_mulVec_nonneg u
    refine (RCLike.nonneg_iff.1 h₁).1.lt_of_ne fun h₀ => hne ?_
    refine (hQp.dotProduct_mulVec_zero_iff).1 (RCLike.ext ?_ ?_)
    · simpa using h₀.symm
    · simpa using (RCLike.nonneg_iff.1 h₁).2
  -- Remove this direction, and use the power for all directions.
  let K : Matrix (T i) (T i) ℂ := 1 - (c⁻¹ : ℝ) • vecMulVec u (star u)
  have hK : Kᴴ = K := by
    simp [K, conjTranspose_smul, conjTranspose_vecMulVec]
  have hKK : K * K = K := by
    have h₁ : vecMulVec u (star u) * vecMulVec u (star u) = (c : ℝ) • vecMulVec u (star u) := by
      rw [vecMulVec_mul_vecMulVec, ← hc₁]
      ext
      simp [vecMulVec_apply]
      ring
    simp only [K, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, Matrix.smul_mul,
      Matrix.mul_smul, h₁, smul_smul]
    rw [inv_mul_cancel₀ hc.ne', one_smul, sub_self, smul_zero, sub_zero]
  have hhK : h i * K = h i := by
    simp only [K, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, mul_vecMulVec, hu,
      zero_vecMulVec, smul_zero, sub_zero]
  let δ : ℝ := c⁻¹ * q / Fintype.card (T i)
  have hδ : 0 < δ := by positivity
  let Q' : Matrix (T i) (T i) ℂ := K * Q * K + δ • 1
  have hQ' : Q'.PosSemidef := by
    refine PosSemidef.add ?_ (PosSemidef.one.smul hδ.le)
    have := hQp.mul_mul_conjTranspose_same K
    rwa [hK] at this
  have htr : RCLike.re Q'.trace = RCLike.re Q.trace := by
    have h₁ : (K * Q * K).trace = Q.trace - (c⁻¹ : ℝ) • (star u ⬝ᵥ (Q *ᵥ u)) := by
      rw [trace_mul_comm, ← Matrix.mul_assoc, hKK]
      simp only [K, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, trace_sub, trace_smul]
      rw [vecMulVec_mul, trace_vecMulVec, dotProduct_comm, ← dotProduct_mulVec]
    have h₂ : δ * Fintype.card (T i) = c⁻¹ * q := by
      simp only [δ]
      field_simp
    simp only [Q', trace_add, trace_smul, trace_one, map_add, RCLike.smul_re, h₁, map_sub,
      RCLike.natCast_re]
    linarith
  have hsig : h i * Q' * (h i)ᴴ - h i * Q * (h i)ᴴ = δ • (h i * (h i)ᴴ) := by
    have h₁ : K * (h i)ᴴ = (h i)ᴴ := by
      have := congrArg conjTranspose hhK
      rwa [conjTranspose_mul, hK] at this
    have h₂ : h i * (K * Q * K) * (h i)ᴴ = h i * Q * (h i)ᴴ := by
      rw [Matrix.mul_assoc K, ← Matrix.mul_assoc (h i) K, hhK, Matrix.mul_assoc, Matrix.mul_assoc,
        h₁, ← Matrix.mul_assoc]
    simp only [Q', Matrix.mul_add, Matrix.add_mul, h₂, add_sub_cancel_left, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_one]
  let y : S → Matrix (T i) (T i) ℂ := update (σ i).val s Q'
  have hy : y ∈ C i := by
    refine hC' _ (σ i).property y (fun t => ?_) fun t => ?_
    · rcases eq_or_ne t s with rfl | ht
      · rwa [show y t = Q' from update_self _ _ _]
      · rw [show y t = (σ i).val t from update_of_ne ht _ _]
        exact hC.posSemidef i _ (σ i).property t
    · rcases eq_or_ne t s with rfl | ht
      · rw [show y t = Q' from update_self _ _ _, htr]
      · rw [show y t = (σ i).val t from update_of_ne ht _ _]
  -- The slope towards this matrix is positive.
  have h₁ := (isOwnSlope (p := p) (r := r) hC).nonpos hC.convex hσ i hy
  rw [slope, Finset.sum_eq_single s (fun t _ ht => ?_) (by simp)] at h₁
  · have hX : (covariance h {j | r s j ≤ r s i} fun j => (σ j).val s).PosDef :=
      PosDef.one.add_posSemidef (posSemidef_sum _ fun j _ =>
        posSemidef_signal (hC.posSemidef j _ (σ j).property s))
    rw [integral_dirac, show y s = Q' from update_self _ _ _, hsig, Matrix.mul_smul, trace_smul,
      RCLike.smul_re] at h₁
    exact h₁.not_gt (mul_pos (hp s) (mul_pos hδ (trace_inv_mul_pos hX hi)))
  · rw [show y t = (σ i).val t from update_of_ne ht _ _]
    simp

omit [Fintype R] [DecidableEq R] in
private theorem mul_eq_zero_of_forall {A B : Type*} [Fintype A] {g : Matrix R A ℂ}
    {D : Matrix A A ℂ} (hg : ∀ u : A → ℂ, g *ᵥ u = 0 → D *ᵥ u = 0) {E : Matrix A B ℂ}
    (hE : g * E = 0) : D * E = 0 := by
  ext a b
  have h₁ : g *ᵥ (fun c => E c b) = 0 := funext fun a => congrFun (congrFun hE a) b
  exact congrFun (hg _ h₁) a

omit [Fintype R] [DecidableEq R] in
/-- Let `D` be the difference of two covariance matrices with the same received signal. If `D` is
zero in all directions that do not reach the receiver, then `D` is zero. -/
theorem eq_zero_of_signal_eq_zero {A : Type*} [Fintype A] {g : Matrix R A ℂ} {D : Matrix A A ℂ}
    (hD : D.IsHermitian) (hg : ∀ u : A → ℂ, g *ᵥ u = 0 → D *ᵥ u = 0) (h : g * D * gᴴ = 0) :
    D = 0 := by
  have h₂ : D * (D * gᴴ) = 0 := mul_eq_zero_of_forall hg (by rwa [← Matrix.mul_assoc])
  have h₃ : g * (D * D) = 0 := by
    have := congrArg conjTranspose h₂
    simpa only [conjTranspose_mul, conjTranspose_conjTranspose, hD.eq, conjTranspose_zero,
      Matrix.mul_assoc] using this
  have h₄ : D * (D * D) = 0 := mul_eq_zero_of_forall hg h₃
  have h₅ : D * D = 0 := by
    have h₆ : (D * D)ᴴ * (D * D) = 0 := by
      rw [conjTranspose_mul, hD.eq, Matrix.mul_assoc, h₄, Matrix.mul_zero]
    exact conjTranspose_mul_self_eq_zero.1 h₆
  have h₆ : Dᴴ * D = 0 := by rw [hD.eq, h₅]
  exact conjTranspose_mul_self_eq_zero.1 h₆

/-- **One user after the other.** If no channel is zero and all orders have a positive probability,
then there is exactly one equilibrium. It is also the only correlated equilibrium. The numbers
`r s i` are the places in the order for the signal `s`.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), §8.2.1.2,
page 216, for the set `spatial`, see `onlyPower_spatial`. For the set `budget`, the book says that
the equilibrium need not be unique, and it gives sufficient conditions on the ranks of the channels.
The proof is our own. -/
theorem exists_only_equilibrium_fixed (hp : ∀ s, 0 < p s) (hr : ∀ s, Injective (r s))
    (hh : ∀ i, h i ≠ 0) (hC : IsRegular (Measure.dirac ()) (fun _ => h) C)
    (hC' : ∀ i, OnlyPower (C i)) (hne : ∀ i, (C i).Nonempty) :
    ∃ τ, (fixedGame h p r C).toStrategicGame.IsNashEquilibrium τ ∧
      (∀ μ, (fixedGame h p r C).toStrategicGame.IsCorrelatedEquilibrium μ ↔
        μ = .single τ) ∧
      ∀ σ, (fixedGame h p r C).toStrategicGame.IsNashEquilibrium σ →
        σ = τ := by
  obtain ⟨τ, hτ⟩ := exists_isNashEquilibrium (r := r) hC (fun s => (hp s).le) hne
  refine ⟨τ, hτ, hτ.isCorrelatedEquilibrium_iff_of_forall_mem_support fun μ hμ σ hσ => ?_⟩
  have hsig (s : S) (i : N) : signal h (fun j => (σ j).val s) i =
      signal h (fun j => (τ j).val s) i := by
    have h₁ := sum_signal_eq hC (fun s => (hp s).le) hμ hτ hσ (hp s)
    rw [ae_dirac_eq] at h₁
    have h₂ := h₁ (r s i)
    simpa [(hr s).eq_iff, Finset.filter_eq'] using h₂
  have hσ' : (fixedGame h p r C).toStrategicGame.IsNashEquilibrium σ :=
    (isNashEquilibrium_congr fun s _ => .of_forall fun _ j => hsig s j).2 hτ
  refine funext fun i => Subtype.ext (funext fun s => sub_eq_zero.1 ?_)
  refine eq_zero_of_signal_eq_zero (g := h i) ((hC.posSemidef i _ (σ i).property s).1.sub
    (hC.posSemidef i _ (τ i).property s).1) (fun u hu => ?_) ?_
  · rw [sub_mulVec, mulVec_eq_zero_of_isNashEquilibrium hp hC hσ' (hC' i) (hh i) s hu,
      mulVec_eq_zero_of_isNashEquilibrium hp hC hτ (hC' i) (hh i) s hu, sub_zero]
  · rw [Matrix.mul_sub, Matrix.sub_mul]
    exact sub_eq_zero.2 (hsig s i)

/-- **One user after the other, with a budget for the average power.**

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), §8.2.1.2,
page 216, where the book says that the equilibrium need not be unique. -/
theorem existsUnique_isNashEquilibrium_fixed_budget (hp : ∀ s, 0 < p s)
    (hr : ∀ s, Injective (r s)) (hh : ∀ i, h i ≠ 0) (hP : ∀ i, 0 ≤ P i) :
    ∃! τ, (fixedGame h p r fun i => budget p (P i)).toStrategicGame.IsNashEquilibrium τ := by
  obtain ⟨τ, hτ, -, hu⟩ := exists_only_equilibrium_fixed hp hr hh
    (isRegular_fixed (fun i => convex_budget (A := T i) (p := p) (P := P i))
      (fun _ => isCompact_budget hp) fun _ _ hx => hx.1) (fun _ => onlyPower_budget)
    fun i => nonempty_budget (hP i)
  exact ⟨τ, hτ, hu⟩

/-- **One user after the other, with a choice in time only.**

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), §8.2.1.2,
page 216. -/
theorem existsUnique_isNashEquilibrium_fixed_temporal [∀ i, DecidableEq (T i)] (hp : ∀ s, 0 < p s)
    (hr : ∀ s, Injective (r s)) (hh : ∀ i, h i ≠ 0) (hP : ∀ i, 0 ≤ P i) :
    ∃! τ, (fixedGame h p r fun i => temporal p (P i)).toStrategicGame.IsNashEquilibrium τ := by
  have hC := isRegular_fixed (h := h) (fun i => convex_temporal (A := T i) (p := p) (P := P i))
    (fun _ => isCompact_temporal hp) fun i _ hx => posSemidef_of_mem_temporal (hP i) hx
  obtain ⟨τ, hτ⟩ := exists_isNashEquilibrium (r := r) hC (fun s => (hp s).le)
    fun _ => nonempty_temporal
  refine ⟨τ, hτ, (hτ.isCorrelatedEquilibrium_iff_of_forall_mem_support fun μ hμ σ hσ => ?_).2⟩
  refine funext fun i => Subtype.ext (funext fun s => ?_)
  have h₁ := sum_signal_eq hC (fun s => (hp s).le) hμ hτ hσ (hp s)
  rw [ae_dirac_eq] at h₁
  have h₂ : signal h (fun j => (σ j).val s) i = signal h (fun j => (τ j).val s) i := by
    simpa [(hr s).eq_iff, Finset.filter_eq'] using h₁ (r s i)
  obtain ⟨α, -, hα⟩ := (σ i).property
  obtain ⟨β, -, hβ⟩ := (τ i).property
  rw [← hα, ← hβ]
  simp only [signal, ← hα, ← hβ, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one] at h₂
  have h₃ : (α s * P i - β s * P i) • (h i * (h i)ᴴ) = 0 := by rw [sub_smul, h₂, sub_self]
  have h₄ : h i * (h i)ᴴ ≠ 0 := fun h₀ => hh i (self_mul_conjTranspose_eq_zero.1 h₀)
  simp only
  rw [sub_eq_zero.1 ((smul_eq_zero.1 h₃).resolve_right h₄)]

end

end GameTheoryLib.Examples.MultipleAntennas
