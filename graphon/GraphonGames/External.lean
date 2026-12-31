import GraphonGames.CutNorm
import GraphonGames.LinearQuadratic
import GraphonGames.Stability
import Graphon.CutNorm
import Graphon.Operator

/-!
# Games on graphons of the external graphon library

The library https://github.com/cameronfreer/graphon defines graphons on a probability space as
symmetric kernels with values in `[0, 1]`, up to almost everywhere equality. This file turns them
into kernels of graphon games.

* Its integral operator is the operator of this package.
* The norm of the operator is at most `1`, and it is the largest eigenvalue.
* If graphons converge in the cut norm, then the equilibria converge.

The cut norm compares graphons with fixed labels. The cut distance, which also relabels the
players, is not used here.
-/

open Filter MeasureTheory Topology GraphonGames

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]

namespace Graphon

/-- A graphon as a square-integrable kernel. -/
noncomputable def toLp (W : Graphon α μ) : Lp ℝ 2 (μ.prod μ) :=
  (MemLp.of_bound W.toAEEqFun.aestronglyMeasurable 1 W.graphon_abs_le_one).toLp _

theorem coeFn_toLp (W : Graphon α μ) : W.toLp =ᵐ[μ.prod μ] W.toAEEqFun := MemLp.coeFn_toLp _

theorem toLp_swap (W : Graphon α μ) : ∀ᵐ p ∂μ.prod μ, W.toLp p.swap = W.toLp p := by
  filter_upwards [W.symm_ae, W.coeFn_toLp, ae_prod_swap W.coeFn_toLp] with p h₁ h₂ h₃
  rw [h₂, h₃, h₁]

theorem toLp_mem_Icc (W : Graphon α μ) : ∀ᵐ p ∂μ.prod μ, W.toLp p ∈ Set.Icc 0 1 := by
  filter_upwards [W.ae_mem_Icc, W.coeFn_toLp] with p h₁ h₂
  rwa [h₂]

/-- The operator of this package is the integral operator of the external library. -/
theorem coeFn_kernelOp_toLp (W : Graphon α μ) (f : Lp ℝ 2 μ) :
    kernelOp W.toLp f =ᵐ[μ] W.kernelOpFun f := by
  filter_upwards [GraphonGames.coeFn_kernelOp W.toLp f, Measure.ae_ae_of_ae_prod W.coeFn_toLp]
    with x h₁ h₂
  rw [h₁, kernelOpFun]
  exact integral_congr_ae (h₂.mono fun y hy => by simp only [hy, smul_eq_mul])

/-- The operator of a graphon has norm at most `1`, also for actions in several dimensions. -/
theorem norm_kernelOp_toLp_le_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (W : Graphon α μ) : ‖(kernelOp W.toLp : Lp E 2 μ →L[ℝ] Lp E 2 μ)‖ ≤ 1 := by
  refine (norm_kernelOp_le _).trans ((Lp.norm_le_of_ae_bound zero_le_one ?_).trans
    (by simp [measureUnivNNReal]))
  filter_upwards [W.toLp_mem_Icc] with p hp
  rw [Real.norm_of_nonneg hp.1]
  exact hp.2

/-- **The norm of a nonzero graphon operator is its largest eigenvalue**, with a nonnegative
eigenfunction. -/
theorem exists_nonneg_eigenfunction (W : Graphon α μ)
    (h0 : (kernelOp W.toLp : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) ≠ 0) :
    ∃ f : Lp ℝ 2 μ, 0 ≤ f ∧ f ≠ 0 ∧
      kernelOp W.toLp f = ‖(kernelOp W.toLp : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)‖ • f :=
  exists_nonneg_kernelOp_eq_norm_smul W.toLp_swap (W.toLp_mem_Icc.mono fun _ h => h.1) h0

/-- The distance of two graphon operators is at most the cube root of four times the cut norm of
the difference of the graphons. -/
theorem norm_kernelOp_sub_pow_three_le (U W : Graphon α μ) :
    ‖(kernelOp U.toLp - kernelOp W.toLp : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)‖ ^ 3 ≤
      4 * (SignedGraphon.sub U W).toSymmKernel.cutNorm := by
  set D := SignedGraphon.sub U W
  have hD : ⇑(U.toLp - W.toLp) =ᵐ[μ.prod μ] D.toAEEqFun := by
    filter_upwards [Lp.coeFn_sub U.toLp W.toLp, U.coeFn_toLp, W.coeFn_toLp,
      AEEqFun.coeFn_sub U.toAEEqFun W.toAEEqFun] with p h₁ h₂ h₃ h₄
    rw [h₁, Pi.sub_apply, h₂, h₃]
    exact h₄.symm
  have hint : Integrable D.toAEEqFun (μ.prod μ) :=
    .of_bound D.toAEEqFun.aestronglyMeasurable 1 D.ae_abs_le_one
  have habs (S T : Set α) : |D.toSymmKernel.rectIntegral S T| ≤ 1 := by
    refine (norm_setIntegral_le_of_norm_le_const_ae' (f := D.toAEEqFun) (C := 1)
      (measure_lt_top _ _)
      (D.ae_abs_le_one.mono fun p hp _ => hp)).trans ?_
    rw [one_mul]
    exact measureReal_le_one
  rw [← map_sub]
  refine norm_kernelOp_pow_three_le ?_ (fun S T hS hT => ?_) ?_
  · filter_upwards [D.symm', hD, ae_prod_swap hD] with p h₁ h₂ h₃
    rw [h₂, h₃, h₁]
  · rw [setIntegral_congr_ae (hS.prod hT) (hD.mono fun p hp _ => hp)]
    change |D.toSymmKernel.rectIntegral S T| ≤ _
    have hb₁ (S T : Set α) : ⨆ (_ : MeasurableSet T), |D.toSymmKernel.rectIntegral S T| ≤ 1 :=
      Real.iSup_le (fun _ => habs S T) zero_le_one
    have hb₂ (S : Set α) : ⨆ (T : Set α) (_ : MeasurableSet T),
        |D.toSymmKernel.rectIntegral S T| ≤ 1 := Real.iSup_le (hb₁ S) zero_le_one
    have hb₃ (S : Set α) : ⨆ (_ : MeasurableSet S) (T : Set α) (_ : MeasurableSet T),
        |D.toSymmKernel.rectIntegral S T| ≤ 1 := Real.iSup_le (fun _ => hb₂ S) zero_le_one
    unfold SymmKernel.cutNorm
    refine le_trans ?_ (le_ciSup ⟨1, Set.forall_mem_range.mpr hb₃⟩ S)
    rw [ciSup_pos hS]
    refine le_trans ?_ (le_ciSup ⟨1, Set.forall_mem_range.mpr (hb₁ S)⟩ T)
    rw [ciSup_pos hT]
  · filter_upwards [hD, D.ae_abs_le_one] with p h₁ h₂
    rwa [h₁]

/-- **Graphons that converge in the cut norm have convergent operators.** -/
theorem tendsto_kernelOp_of_cutNorm {ι : Type*} {F : Filter ι} {W : ι → Graphon α μ}
    {V : Graphon α μ}
    (h : Tendsto (fun n => (SignedGraphon.sub (W n) V).toSymmKernel.cutNorm) F (𝓝 0)) :
    Tendsto (fun n => (kernelOp (W n).toLp : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)) F
      (𝓝 (kernelOp V.toLp)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h₁ : Tendsto (fun n => ‖(kernelOp (W n).toLp - kernelOp V.toLp :
      Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)‖ ^ 3) F (𝓝 0) :=
    squeeze_zero (fun _ => by positivity) (fun n => norm_kernelOp_sub_pow_three_le (W n) V)
      (by simpa using h.const_mul 4)
  have h₂ := h₁.rpow_const (p := (1 / 3 : ℝ)) (.inr (by norm_num))
  rw [Real.zero_rpow (by norm_num)] at h₂
  refine h₂.congr fun n => ?_
  rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
  norm_num

end Graphon

namespace GraphonGames

/-- The graphon game on `W` with the given actions and payoffs. -/
noncomputable def onGraphon {E : Type*} [NormedAddCommGroup E] (W : Graphon α μ)
    (S : α → Set E) (u : α → E → E → ℝ) : GraphonGame α E μ where
  kernel := W.toLp
  actions := S
  payoff := u

variable {m ℓ : ℝ}

section

variable {E : Type*} [NormedAddCommGroup E] (W : Graphon α μ) (S : α → Set E) (u : α → E → E → ℝ)

@[simp] theorem actions_onGraphon : (onGraphon W S u).actions = S := rfl

@[simp] theorem payoff_onGraphon : (onGraphon W S u).payoff = u := rfl

theorem isBestResponse_onGraphon_iff {x : α} {z a : E} :
    (onGraphon W S u).IsBestResponse x z a ↔ a ∈ S x ∧ IsMaxOn (fun b => u x b z) (S x) a :=
  Iff.rfl

end

/-- Regularity does not depend on the graphon. -/
theorem GraphonGame.IsRegular.onGraphon {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] {W : Graphon α μ} {S : α → Set E} {u : α → E → E → ℝ}
    (h : (onGraphon W S u).IsRegular m ℓ) (V : Graphon α μ) : (onGraphon V S u).IsRegular m ℓ :=
  ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8, h.9⟩

/-- **If the concavity exceeds the interaction, then the game has exactly one equilibrium on every
graphon.** -/
theorem existsUnique_isNashEquilibrium_onGraphon {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {W : Graphon α μ} {S : α → Set E} {u : α → E → E → ℝ} {z₀ : E}
    (hG : (onGraphon W S u).IsRegular m ℓ) (h₀ : MemLp (fun x => hG.response x z₀) 2 μ)
    (h : ℓ < m) : ∃! s, (onGraphon W S u).IsNashEquilibrium s := by
  obtain ⟨s, hs, -⟩ := hG.existsUnique_isNashEquilibrium h₀
    ((mul_le_of_le_one_right hG.nonneg W.norm_kernelOp_toLp_le_one).trans_lt h)
  exact ⟨s, (hs s).mpr rfl, fun t ht => (hs t).mp ht⟩

/-- If the operators of graphons converge in norm, then the equilibria converge. -/
theorem tendsto_equilibrium_of_kernelOp {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {ι : Type*}
    {F : Filter ι} {W : ι → Graphon α μ} {V : Graphon α μ} {S : α → Set E} {u : α → E → E → ℝ}
    {z₀ : E} (hG : (onGraphon V S u).IsRegular m ℓ)
    (h₀ : MemLp (fun x => hG.response x z₀) 2 μ)
    (h : ℓ * ‖(kernelOp V.toLp : Lp E 2 μ →L[ℝ] Lp E 2 μ)‖ < m)
    (hW : Tendsto (fun n => (kernelOp (W n).toLp : Lp E 2 μ →L[ℝ] Lp E 2 μ)) F
      (𝓝 (kernelOp V.toLp)))
    {s : ι → Lp E 2 μ} {t : Lp E 2 μ} (hs : ∀ n, (onGraphon (W n) S u).IsNashEquilibrium (s n))
    (ht : (onGraphon V S u).IsNashEquilibrium t) : Tendsto s F (𝓝 t) := by
  have hr (n : ι) (x : α) : (hG.onGraphon (W n)).response x z₀ = hG.response x z₀ := by
    have hb : (onGraphon (W n) S u).IsBestResponse x z₀ (hG.response x z₀) := by
      rw [isBestResponse_onGraphon_iff, ← isBestResponse_onGraphon_iff V]
      exact hG.isBestResponse_response x z₀
    exact ((hG.onGraphon (W n)).isBestResponse_iff.mp hb).symm
  have h₀' (n : ι) : MemLp (fun x => (hG.onGraphon (W n)).response x z₀) 2 μ := by
    simpa only [hr n] using h₀
  have hd : (0 : Lp ℝ 2 μ) ≤ 0 := le_refl _
  refine hG.tendsto_of_isNashEquilibrium (Γ := fun n => onGraphon (W n) S u)
    (fun n => hG.onGraphon (W n)) h₀' h
    (fun _ _ => by rw [actions_onGraphon, actions_onGraphon]) (d := fun _ => 0) (fun _ => hd)
    (fun n => ?_) hW tendsto_const_nhds hs ht
  filter_upwards [Lp.coeFn_zero ℝ 2 μ] with x hx a _ b _ z
  rw [hx, Pi.zero_apply, zero_mul, payoff_onGraphon, payoff_onGraphon, sub_self]

/-- **If graphons converge in the cut norm, then the equilibria converge.** The limit game must
have weak interaction. The games before the limit can have several equilibria, and every choice of
them converges. -/
theorem tendsto_equilibrium_of_cutNorm {ι : Type*} {F : Filter ι} {W : ι → Graphon α μ}
    {V : Graphon α μ} {S : α → Set ℝ} {u : α → ℝ → ℝ → ℝ} {z₀ : ℝ}
    (hG : (onGraphon V S u).IsRegular m ℓ) (h₀ : MemLp (fun x => hG.response x z₀) 2 μ)
    (h : ℓ * ‖(kernelOp V.toLp : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)‖ < m)
    (hW : Tendsto (fun n => (SignedGraphon.sub (W n) V).toSymmKernel.cutNorm) F (𝓝 0))
    {s : ι → Lp ℝ 2 μ} {t : Lp ℝ 2 μ} (hs : ∀ n, (onGraphon (W n) S u).IsNashEquilibrium (s n))
    (ht : (onGraphon V S u).IsNashEquilibrium t) : Tendsto s F (𝓝 t) :=
  tendsto_equilibrium_of_kernelOp hG h₀ h (Graphon.tendsto_kernelOp_of_cutNorm hW) hs ht

/-- **Example: the constant graphon.** On the limit of the random graphs `G(n, p)`, let every
player earn `a (β z + θ) - a² / 2` from the action `a ≥ 0`, with `0 ≤ β < 1` and `θ ≥ 0`. Then in
the unique equilibrium everybody plays `θ / (1 - β p)`. -/
theorem isNashEquilibrium_constGraphon_iff (p : Set.Icc (0 : ℝ) 1) {β θ : ℝ} (hβ : 0 ≤ β)
    (hβ₁ : β < 1) (hθ : 0 ≤ θ) {s : Lp ℝ 2 μ} :
    (lqGame (Graphon.constGraphon p).toLp β (fun _ => θ) (Set.Ici 0)).IsNashEquilibrium s ↔
      s = Lp.const 2 μ (θ / (1 - β * p)) := by
  set K := (Graphon.constGraphon p : Graphon α μ).toLp
  have hG := isRegular_lqGame (K := K) (β := β) (θ := fun _ : α => θ) measurable_const
    isClosed_Ici (convex_Ici 0) ⟨0, Set.mem_Ici.mpr le_rfl⟩
  have hlt : |β| * ‖(kernelOp K : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)‖ < 1 := by
    rw [abs_of_nonneg hβ]
    exact (mul_le_of_le_one_right hβ (Graphon.norm_kernelOp_toLp_le_one _)).trans_lt hβ₁
  obtain ⟨s₀, hs₀, -⟩ := hG.existsUnique_isNashEquilibrium
    (memLp_response_lqGame (memLp_const θ) (convex_Ici 0) hG 0) hlt
  have hp : 0 < 1 - β * p := by nlinarith [p.2.1, p.2.2]
  set c := θ / (1 - β * p) with hc
  have hc0 : 0 ≤ c := div_nonneg hθ hp.le
  have he : β * (p * c) + θ = c := by
    rw [hc]
    field_simp
    ring
  suffices hb : (lqGame K β (fun _ => θ) (Set.Ici 0)).IsNashEquilibrium (Lp.const 2 μ c) by
    rw [hs₀, ← (hs₀ _).mp hb]
  have hK : ∀ᵐ q ∂μ.prod μ, K q = p := by
    filter_upwards [(Graphon.constGraphon p : Graphon α μ).coeFn_toLp,
      AEEqFun.coeFn_const (α × α) (p : ℝ)] with q h₁ h₂
    rw [h₁, Graphon.constGraphon_toAEEqFun, h₂]
    rfl
  filter_upwards [coeFn_kernelOp K (Lp.const 2 μ c), Measure.ae_ae_of_ae_prod hK,
    Lp.coeFn_const (p := 2) (μ := μ) c] with x h₁ h₂ h₃
  have h₄ : (lqGame K β (fun _ => θ) (Set.Ici 0)).aggregate (Lp.const 2 μ c) x = p * c := by
    refine h₁.trans ?_
    rw [integral_congr_ae (g := fun _ => (p : ℝ) * c)]
    · simp
    · filter_upwards [h₂, Lp.coeFn_const (p := 2) (μ := μ) c] with y h₅ h₆
      rw [h₅, h₆]
      rfl
  rw [h₃, h₄]
  have h₅ := isBestResponse_lqGame (K := K) (β := β) (θ := fun _ : α => θ) (S := Set.Ici 0)
    (x := x) (z := p * c) (by rw [he]; exact hc0)
  rwa [he] at h₅

end GraphonGames
