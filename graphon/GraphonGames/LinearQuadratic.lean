module

public import GraphonGames.Equilibrium

import GraphonGames.BestResponse
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Linear-quadratic graphon games

Player `x` chooses a number `a` and earns `a (β z + θ x) - a² / 2`, where `z` is the local
aggregate. Without constraints, or with nonnegative actions and data, the unique equilibrium is
the Neumann series `∑ βᵏ Tᵏ θ`, where `T` is the graphon operator. For constant `θ`, this is the
Bonacich centrality of the graphon.
-/

namespace GraphonGames

public section

open MeasureTheory Set

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- The linear-quadratic graphon game with peer effect `β`, returns `θ` and feasible actions `S`,
which are the same for all players. -/
@[expose]
noncomputable def lqGame (K : Lp ℝ 2 (μ.prod μ)) (β : ℝ) (θ : α → ℝ) (S : Set ℝ) :
    GraphonGame α ℝ μ where
  kernel := K
  actions := fun _ => S
  payoff := fun x a z => a * (β * z + θ x) - a ^ 2 / 2

variable {K : Lp ℝ 2 (μ.prod μ)} {β : ℝ} {θ : α → ℝ} {S : Set ℝ}

theorem isRegular_lqGame (hθ : Measurable θ) (hS : IsClosed S) (hv : Convex ℝ S)
    (hne : S.Nonempty) : (lqGame K β θ S).IsRegular 1 |β| where
  pos := one_pos
  nonneg := abs_nonneg β
  isClosed := fun _ => hS
  nonempty := fun _ => hne
  strongConcaveOn := fun x z => by
    refine ⟨hv, fun a _ b _ s t _ _ hst => ?_⟩
    obtain rfl : t = 1 - s := by linarith
    simp only [lqGame, smul_eq_mul, Real.norm_eq_abs, sq_abs]
    exact le_of_eq (by ring)
  continuousOn := fun x z => by
    simp only [lqGame]
    fun_prop
  cross_le := fun x a _ b _ z w => by
    simp only [lqGame, Real.norm_eq_abs]
    rw [← abs_mul, ← abs_mul]
    refine le_trans (le_of_eq (by ring)) (le_abs_self _)
  measurable_payoff := fun z => by
    simp only [lqGame]
    fun_prop
  exists_selections := by
    have : Nonempty S := hne.to_subtype
    refine ⟨fun n _ => TopologicalSpace.denseSeq S n, fun n => measurable_const,
      fun n _ => (TopologicalSpace.denseSeq S n).2, fun _ a ha => ?_⟩
    have h := TopologicalSpace.denseRange_denseSeq S ⟨a, ha⟩
    have h' := image_closure_subset_closure_image continuous_subtype_val (mem_image_of_mem _ h)
    rwa [← range_comp] at h'

/-- If `β z + θ x` is feasible, then it is the best response. -/
theorem isBestResponse_lqGame {x : α} {z : ℝ} (h : β * z + θ x ∈ S) :
    (lqGame K β θ S).IsBestResponse x z (β * z + θ x) :=
  ⟨h, fun a _ => by
    change a * (β * z + θ x) - a ^ 2 / 2 ≤ (β * z + θ x) * (β * z + θ x) - (β * z + θ x) ^ 2 / 2
    nlinarith [sq_nonneg (a - (β * z + θ x))]⟩

/-- The best responses move at most as much as the point that is best without constraints. -/
private theorem norm_sub_le_of_isBestResponse (hv : Convex ℝ S) (hS : IsClosed S)
    {x : α} {z a b : ℝ} (ha : (lqGame K β θ S).IsBestResponse x z a) (hb : b ∈ S) :
    ‖a - b‖ ≤ ‖β * z + θ x - b‖ := by
  have h₁ := (isRegular_lqGame (K := K) (β := 1) (θ := fun _ : α => (0 : ℝ)) measurable_const hS hv
    ⟨b, hb⟩).strongConcaveOn x (β * z + θ x)
  have h₂ := (isRegular_lqGame (K := K) (β := 1) (θ := fun _ : α => (0 : ℝ)) measurable_const hS hv
    ⟨b, hb⟩).strongConcaveOn x b
  have h := norm_sub_le_of_isMaxOn one_pos (norm_nonneg (β * z + θ x - b)) h₁ h₂ ha.1 hb
    (fun c hc => by have := ha.2 hc; simpa [lqGame] using this)
    (fun c _ => by simp [lqGame]; nlinarith [sq_nonneg (c - b)])
    (by
      simp only [lqGame, Real.norm_eq_abs]
      rw [← abs_mul]
      exact le_trans (le_of_eq (by ring)) (le_abs_self _))
  simpa using h

variable [IsFiniteMeasure μ]

theorem memLp_response_lqGame (hθ₂ : MemLp θ 2 μ) (hv : Convex ℝ S)
    (hG : (lqGame K β θ S).IsRegular 1 |β|) (z : ℝ) :
    MemLp (fun x => hG.response x z) 2 μ := by
  rcases isEmpty_or_nonempty α with hα | ⟨⟨x₀⟩⟩
  · simp [Subsingleton.elim (fun x => hG.response x z) 0]
  obtain ⟨b, hb⟩ := hG.nonempty x₀
  have h : MemLp (fun x => hG.response x z - b) 2 μ :=
    ((memLp_const (β * z)).add hθ₂ |>.sub (memLp_const b)).of_le
      ((hG.measurable_response z).sub_const b).aestronglyMeasurable
      (.of_forall fun x => norm_sub_le_of_isBestResponse hv (hG.isClosed x₀)
        (hG.isBestResponse_response x z) hb)
  exact (memLp_congr_ae (.of_forall fun x => by simp)).mp (h.add (memLp_const b))

/-- The Neumann series `∑ βᵏ Tᵏ θ` of the graphon operator. For `θ = 1`, it is the Bonacich
centrality of the graphon. -/
@[expose]
noncomputable def bonacich (K : Lp ℝ 2 (μ.prod μ)) (β : ℝ) (θ : Lp ℝ 2 μ) : Lp ℝ 2 μ :=
  ∑' k : ℕ, β ^ k • ((kernelOp K : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) ^ k) θ

theorem hasSum_bonacich (h : |β| * ‖(kernelOp K : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)‖ < 1)
    (θ : Lp ℝ 2 μ) :
    HasSum (fun k : ℕ => β ^ k • ((kernelOp K : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) ^ k) θ)
      (bonacich K β θ) := by
  have h₁ : ‖β • (kernelOp K : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)‖ < 1 := by
    rwa [norm_smul, Real.norm_eq_abs]
  have h₂ := (summable_geometric_of_norm_lt_one h₁).hasSum
  have h₃ := h₂.mapL (ContinuousLinearMap.apply ℝ (Lp ℝ 2 μ) θ)
  refine Summable.hasSum (h₃.summable.congr fun k => ?_)
  simp [smul_pow]

/-- The centrality solves `s = β T s + θ`. -/
theorem bonacich_eq (h : |β| * ‖(kernelOp K : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)‖ < 1) (θ : Lp ℝ 2 μ) :
    β • kernelOp K (bonacich K β θ) + θ = bonacich K β θ := by
  have h₁ := hasSum_bonacich h θ
  have h₂ := (h₁.mapL (β • (kernelOp K : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ))).tsum_eq
  have h₃ : bonacich K β θ = ∑' k : ℕ, β ^ k • ((kernelOp K : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) ^ k) θ :=
    rfl
  conv_rhs => rw [h₃, h₁.summable.tsum_eq_zero_add, pow_zero, pow_zero, one_smul, add_comm]
  congr 1
  refine h₂.symm.trans (tsum_congr fun k => ?_)
  simp [pow_succ', smul_smul, mul_comm]

/-- With nonnegative data, the centrality is nonnegative. -/
theorem bonacich_nonneg (h : |β| * ‖(kernelOp K : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)‖ < 1) (hβ : 0 ≤ β)
    (hK : ∀ᵐ p ∂μ.prod μ, 0 ≤ K p) {θ : Lp ℝ 2 μ} (hθ : 0 ≤ θ) : 0 ≤ bonacich K β θ := by
  have hT (f : Lp ℝ 2 μ) (hf : 0 ≤ f) : 0 ≤ kernelOp K f := by
    rw [← Lp.coeFn_nonneg] at hf ⊢
    filter_upwards [coeFn_kernelOp K f, Measure.ae_ae_of_ae_prod hK] with x h₁ h₂
    rw [h₁]
    refine integral_nonneg_of_ae ?_
    filter_upwards [h₂, hf] with y h₃ h₄
    exact mul_nonneg h₃ h₄
  refine (hasSum_bonacich h θ).nonneg fun k => ?_
  suffices h' : 0 ≤ ((kernelOp K : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) ^ k) θ by
    rw [← Lp.coeFn_nonneg] at h' ⊢
    filter_upwards [h', Lp.coeFn_smul (β ^ k) (((kernelOp K : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) ^ k) θ)]
      with x h₁ h₂
    rw [h₂]
    exact mul_nonneg (pow_nonneg hβ k) h₁
  induction k with
  | zero => simpa using hθ
  | succ k ih =>
    rw [pow_succ']
    exact hT _ ih

/-- **The equilibrium of a linear-quadratic graphon game is the Bonacich centrality.** The
hypothesis `hS` says that the centrality profile is feasible. It holds without constraints, and
by `bonacich_nonneg` for nonnegative actions and nonnegative data.

Reference: Parise & Ozdaglar, *Graphon Games: A Statistical Framework for Network Games and
Interventions* (arXiv:1802.00080v5), Example 2. -/
theorem isNashEquilibrium_lqGame_iff (hθ : Measurable θ) (hθ₂ : MemLp θ 2 μ) (hS : IsClosed S)
    (hv : Convex ℝ S) (h : |β| * ‖(kernelOp K : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)‖ < 1)
    (hmem : ∀ᵐ x ∂μ, bonacich K β (hθ₂.toLp θ) x ∈ S) {s : Lp ℝ 2 μ} :
    (lqGame K β θ S).IsNashEquilibrium s ↔ s = bonacich K β (hθ₂.toLp θ) := by
  rcases isEmpty_or_nonempty α with hα | ⟨⟨x₀⟩⟩
  · have : Subsingleton (Lp ℝ 2 μ) := ⟨fun f g => Lp.ext (.of_forall fun x => (hα.false x).elim)⟩
    exact ⟨fun _ => Subsingleton.elim _ _, fun _ => .of_forall fun x => (hα.false x).elim⟩
  by_cases hμ : μ = 0
  · subst hμ
    have : Subsingleton (Lp ℝ 2 (0 : Measure α)) := ⟨fun f g => Lp.ext (by
      rw [ae_zero]
      exact Filter.eventually_bot)⟩
    exact ⟨fun _ => Subsingleton.elim _ _, fun _ => by simp [GraphonGame.IsNashEquilibrium]⟩
  have : (ae μ).NeBot := ae_neBot.mpr hμ
  obtain ⟨y, hy⟩ := hmem.exists
  have hG := isRegular_lqGame (K := K) (β := β) hθ hS hv ⟨_, hy⟩
  obtain ⟨s₀, hs₀, -⟩ := hG.existsUnique_isNashEquilibrium (memLp_response_lqGame hθ₂ hv hG 0) h
  suffices hb : (lqGame K β θ S).IsNashEquilibrium (bonacich K β (hθ₂.toLp θ)) by
    rw [hs₀, ← (hs₀ _).mp hb]
  have he := bonacich_eq h (hθ₂.toLp θ)
  set c := bonacich K β (hθ₂.toLp θ)
  have hx : ∀ᵐ x ∂μ, β * kernelOp K c x + θ x = c x := by
    filter_upwards [Lp.coeFn_add (β • kernelOp K c) (hθ₂.toLp θ), Lp.coeFn_smul β (kernelOp K c),
      hθ₂.coeFn_toLp] with x h₁ h₂ h₃
    rw [he, Pi.add_apply, h₂, h₃] at h₁
    exact h₁.symm
  filter_upwards [hx, hmem] with x h₁ h₂
  have h₃ := isBestResponse_lqGame (K := K) (β := β) (θ := θ) (S := S) (x := x)
    (z := kernelOp K c x) (h₁.symm ▸ h₂)
  rwa [h₁] at h₃

end

end GraphonGames
