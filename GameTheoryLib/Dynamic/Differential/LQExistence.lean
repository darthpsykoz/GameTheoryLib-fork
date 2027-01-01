module

public import GameTheoryLib.Dynamic.Differential.LQ
public import Mathlib.Topology.Instances.Matrix

import GameTheoryLib.Dynamic.Differential.Trajectory
import GameTheoryLib.MathlibExtras.Riccati
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity

/-!
# Existence for linear-quadratic differential games

The results for linear-quadratic differential games assume a solution of the Riccati equation, and
that plays exist. If the coefficients are continuous, both can be proved. The Riccati
equation has a solution on the whole horizon if the control is at least as strong as the
disturbance, and also if the weight of the disturbance is large enough. Linear feedback rules always
have a play.

So for a large weight of the disturbance, the game has a feedback saddle, and the controller
attenuates every continuous disturbance.
-/

namespace GameTheoryLib.ZeroSumDifferentialLQGame

@[expose] public section

open Matrix Set Filter MathlibExtras

section Continuity

variable {α n m k : Type*} [TopologicalSpace α] {s : Set α}

private theorem continuousOn_mul [Fintype m] {M : α → Matrix n m ℝ} {N : α → Matrix m k ℝ}
    (hM : ContinuousOn M s) (hN : ContinuousOn N s) : ContinuousOn (fun t => M t * N t) s :=
  (continuous_fst.matrix_mul continuous_snd).comp_continuousOn (hM.prodMk hN)

private theorem continuousOn_mulVec [Fintype m] {M : α → Matrix n m ℝ} {v : α → m → ℝ}
    (hM : ContinuousOn M s) (hv : ContinuousOn v s) : ContinuousOn (fun t => M t *ᵥ v t) s :=
  (continuous_fst.matrix_mulVec continuous_snd).comp_continuousOn (hM.prodMk hv)

private theorem continuousOn_dotProduct [Fintype m] {v w : α → m → ℝ} (hv : ContinuousOn v s)
    (hw : ContinuousOn w s) : ContinuousOn (fun t => v t ⬝ᵥ w t) s :=
  (continuous_fst.dotProduct continuous_snd).comp_continuousOn (hv.prodMk hw)

private theorem continuousOn_transpose {M : α → Matrix n m ℝ} (hM : ContinuousOn M s) :
    ContinuousOn (fun t => (M t)ᵀ) s :=
  continuous_id.matrix_transpose.comp_continuousOn hM

private theorem continuousOn_smul (c : ℝ) {M : α → Matrix n m ℝ} (hM : ContinuousOn M s) :
    ContinuousOn (fun t => c • M t) s :=
  (continuous_const_smul c).comp_continuousOn hM

end Continuity

variable {n m k : Type*} [Fintype n] [Fintype m] [Fintype k]

/-- All coefficients are continuous on the horizon.

Reference: Başar & Olsder, *Dynamic Noncooperative Game Theory* (2nd ed.), §6.5.1,
Definition 6.5. -/
structure HasContinuousCoefficients (G : ZeroSumDifferentialLQGame n m k) : Prop where
  /-- The effect of the state is continuous. -/
  A : ContinuousOn G.A (Icc 0 G.horizon)
  /-- The effect of the control is continuous. -/
  B : ContinuousOn G.B (Icc 0 G.horizon)
  /-- The effect of the disturbance is continuous. -/
  D : ContinuousOn G.D (Icc 0 G.horizon)
  /-- The weights of the state are continuous. -/
  Q : ContinuousOn G.Q (Icc 0 G.horizon)
  /-- The weights of the control are continuous. -/
  R : ContinuousOn G.R (Icc 0 G.horizon)

/-- The states are not rewarded, and every control has a cost. -/
structure HasPosWeights (G : ZeroSumDifferentialLQGame n m k) : Prop where
  /-- The running cost of the state is not negative. -/
  Q : ∀ t ∈ Icc 0 G.horizon, (G.Q t).PosSemidef
  /-- The cost of the control is positive. -/
  R : ∀ t ∈ Icc 0 G.horizon, (G.R t).PosDef
  /-- The cost of the final state is not negative. -/
  finalQ : G.finalQ.PosSemidef

variable {G : ZeroSumDifferentialLQGame n m k} {γ : ℝ} {P : ℝ → Matrix n n ℝ}

/-- A linear feedback rule for both players, plus any continuous actions, has a play from every
time and state. With a zero gain for one player, this is a feedback rule of the other player against
given actions. -/
theorem exists_isPlay_linear (hG : G.HasContinuousCoefficients) {F : ℝ → Matrix m n ℝ}
    {H : ℝ → Matrix k n ℝ} {u : ℝ → m → ℝ} {w : ℝ → k → ℝ}
    (hF : ContinuousOn F (Icc 0 G.horizon)) (hH : ContinuousOn H (Icc 0 G.horizon))
    (hu : ContinuousOn u (Icc 0 G.horizon)) (hw : ContinuousOn w (Icc 0 G.horizon)) {s : ℝ}
    (hs : s ∈ Icc 0 G.horizon) (x₀ : n → ℝ) :
    ∃ x : ℝ → n → ℝ, x s = x₀ ∧ (G.toDifferentialGame γ).IsPlay s x
      fun t => (F t *ᵥ x t + u t, H t *ᵥ x t + w t) := by
  have hsub : Icc s G.horizon ⊆ Icc 0 G.horizon := Icc_subset_Icc_left hs.1
  let L (t : ℝ) : Matrix n n ℝ := G.A t + G.B t * F t + G.D t * H t
  let c (t : ℝ) : n → ℝ := G.B t *ᵥ u t + G.D t *ᵥ w t
  have hL : ContinuousOn L (Icc s G.horizon) :=
    ((hG.A.add (continuousOn_mul hG.B hF)).add (continuousOn_mul hG.D hH)).mono hsub
  have hc : ContinuousOn c (Icc s G.horizon) :=
    ((continuousOn_mulVec hG.B hu).add (continuousOn_mulVec hG.D hw)).mono hsub
  have hdyn (t : ℝ) (x : n → ℝ) : (G.toDifferentialGame γ).dynamics t x
      (F t *ᵥ x + u t, H t *ᵥ x + w t) = L t *ᵥ x + c t := by
    simp only [toDifferentialGame, L, c, add_mulVec, mulVec_add, ← mulVec_mulVec]
    abel
  open scoped Matrix.Norms.Operator in
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hL
  refine DifferentialGame.exists_isPlay (G := G.toDifferentialGame γ) (K := M.toNNReal)
    (p := fun t x => (F t *ᵥ x + u t, H t *ᵥ x + w t)) hs.2 (fun t ht => ?_) (fun x => ?_) ?_ x₀
  · simp only [hdyn]
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [dist_add_right, dist_eq_norm, dist_eq_norm, ← mulVec_sub]
    exact (linfty_opNorm_mulVec _ _).trans (mul_le_mul_of_nonneg_right
      ((hM t ht).trans (Real.le_coe_toNNReal M)) (norm_nonneg _))
  · simp only [hdyn]
    exact (continuousOn_mulVec hL continuousOn_const).add hc
  · have hm : MapsTo Prod.fst (Icc s G.horizon ×ˢ (univ : Set (n → ℝ))) (Icc 0 G.horizon) :=
      fun _ hz => hsub hz.1
    have hx : ContinuousOn (fun z : ℝ × (n → ℝ) => z.2) (Icc s G.horizon ×ˢ univ) :=
      continuousOn_snd
    have hu' := (continuousOn_mulVec (hF.comp continuousOn_fst hm) hx).add
      (hu.comp continuousOn_fst hm)
    have hw' := (continuousOn_mulVec (hH.comp continuousOn_fst hm) hx).add
      (hw.comp continuousOn_fst hm)
    exact ((continuousOn_dotProduct hx (continuousOn_mulVec (hG.Q.comp continuousOn_fst hm) hx)).add
      (continuousOn_dotProduct hu' (continuousOn_mulVec (hG.R.comp continuousOn_fst hm) hu'))).sub
        (continuousOn_const.mul (continuousOn_dotProduct hw' hw'))

variable [DecidableEq m]

omit [Fintype n] [Fintype k] in
private theorem continuousOn_inv_R (hG : G.HasContinuousCoefficients)
    (hR : ∀ t ∈ Icc 0 G.horizon, (G.R t).PosDef) :
    ContinuousOn (fun t => (G.R t)⁻¹) (Icc 0 G.horizon) := fun t ht =>
  (continuousAt_matrix_inv _ (by
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ (hR t ht).det_pos.ne')).comp_continuousWithinAt (hG.R t ht)

private theorem IsRiccatiSolution.continuousOn_matrix (h : G.IsRiccatiSolution γ P) :
    ContinuousOn P (Icc 0 G.horizon) :=
  continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun j => h.continuousOn i j

/-- Against every continuous disturbance, the controller has a play from every time and state. -/
theorem IsRiccatiSolution.exists_isPlay_controller (h : G.IsRiccatiSolution γ P)
    (hG : G.HasContinuousCoefficients) (hR : ∀ t ∈ Icc 0 G.horizon, (G.R t).PosDef)
    {w : ℝ → k → ℝ} (hw : ContinuousOn w (Icc 0 G.horizon)) {s : ℝ} (hs : s ∈ Icc 0 G.horizon)
    (x₀ : n → ℝ) :
    ∃ x : ℝ → n → ℝ, x s = x₀ ∧
      (G.toDifferentialGame γ).IsPlay s x fun t => (G.controller P t (x t), w t) := by
  have hF : ContinuousOn (fun t => -((G.R t)⁻¹ * (G.B t)ᵀ * P t)) (Icc 0 G.horizon) :=
    (continuousOn_mul (continuousOn_mul (continuousOn_inv_R hG hR) (continuousOn_transpose hG.B))
      h.continuousOn_matrix).neg
  obtain ⟨x, hx₀, hx⟩ := exists_isPlay_linear (γ := γ) hG hF (H := 0) continuousOn_const
    (u := 0) continuousOn_const hw hs x₀
  refine ⟨x, hx₀, ?_⟩
  simpa [controller, neg_mulVec, ← mulVec_mulVec] using hx

/-- If both players use their feedback rules, then there is a play from every time and state. -/
theorem IsRiccatiSolution.exists_isPlay (h : G.IsRiccatiSolution γ P)
    (hG : G.HasContinuousCoefficients) (hR : ∀ t ∈ Icc 0 G.horizon, (G.R t).PosDef) {s : ℝ}
    (hs : s ∈ Icc 0 G.horizon) (x₀ : n → ℝ) :
    ∃ x : ℝ → n → ℝ, x s = x₀ ∧ (G.toDifferentialGame γ).IsPlay s x
      fun t => (G.controller P t (x t), G.disturbance γ P t (x t)) := by
  have hF : ContinuousOn (fun t => -((G.R t)⁻¹ * (G.B t)ᵀ * P t)) (Icc 0 G.horizon) :=
    (continuousOn_mul (continuousOn_mul (continuousOn_inv_R hG hR) (continuousOn_transpose hG.B))
      h.continuousOn_matrix).neg
  have hH : ContinuousOn (fun t => (γ ^ 2)⁻¹ • ((G.D t)ᵀ * P t)) (Icc 0 G.horizon) :=
    continuousOn_smul _ (continuousOn_mul (continuousOn_transpose hG.D) h.continuousOn_matrix)
  obtain ⟨x, hx₀, hx⟩ := exists_isPlay_linear (γ := γ) hG hF hH (u := 0) continuousOn_const
    (w := 0) continuousOn_const hs x₀
  refine ⟨x, hx₀, ?_⟩
  simpa [controller, disturbance, neg_mulVec, smul_mulVec, ← mulVec_mulVec] using hx

/-- If the weights are positive semidefinite, then the value is not negative. -/
theorem IsRiccatiSolution.quadraticValue_nonneg (h : G.IsRiccatiSolution γ P) (hγ : γ ≠ 0)
    (hG : G.HasContinuousCoefficients) (hW : G.HasPosWeights) {s : ℝ} (hs : s ∈ Icc 0 G.horizon)
    (x₀ : n → ℝ) : 0 ≤ quadraticValue P (s, x₀) := by
  obtain ⟨x, rfl, hx⟩ := h.exists_isPlay_controller hG hW.R (w := 0) continuousOn_const hs x₀
  refine le_trans (add_nonneg (intervalIntegral.integral_nonneg hs.2 fun t ht => ?_) ?_)
    ((h.solvesIsaacs hγ fun t ht => hW.R t (Ioo_subset_Icc_self ht)).cost_le hs hx)
  · have ht : t ∈ Icc 0 G.horizon := ⟨hs.1.trans ht.1, ht.2⟩
    have hQ := (hW.Q t ht).dotProduct_mulVec_nonneg (x t)
    have hR := (hW.R t ht).posSemidef.dotProduct_mulVec_nonneg (G.controller P t (x t))
    simpa [toDifferentialGame] using add_nonneg hQ hR
  · simpa [toDifferentialGame] using hW.finalQ.dotProduct_mulVec_nonneg (x G.horizon)

private theorem isRiccatiSolution_of_hasDerivWithinAt (hfinal : P G.horizon = G.finalQ)
    (hsymm : ∀ t ∈ Icc 0 G.horizon, (P t).IsSymm)
    (hd : ∀ t ∈ Icc 0 G.horizon, HasDerivWithinAt P
      (-((G.A t)ᵀ * P t + P t * G.A t + G.Q t - P t * (G.B t * (G.R t)⁻¹ * (G.B t)ᵀ -
        (γ ^ 2)⁻¹ • (G.D t * (G.D t)ᵀ)) * P t)) (Icc 0 G.horizon) t) :
    G.IsRiccatiSolution γ P where
  continuousOn i j := fun t ht =>
    ((continuous_apply_apply i j).continuousAt.comp_continuousWithinAt
      (hd t ht).continuousWithinAt)
  hasDerivAt t ht i j := by
    have h := (hasDerivWithinAt_pi (φ := fun t => (P t : n → n → ℝ))).mp
      (hd t (Ioo_subset_Icc_self ht)) i
    exact (hasDerivWithinAt_pi.mp h j).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  final := hfinal
  isSymm t ht := hsymm t (Ioo_subset_Icc_self ht)

omit [Fintype n] [Fintype k] in
private theorem continuousOn_control (hG : G.HasContinuousCoefficients)
    (hR : ∀ t ∈ Icc 0 G.horizon, (G.R t).PosDef) :
    ContinuousOn (fun t => G.B t * (G.R t)⁻¹ * (G.B t)ᵀ) (Icc 0 G.horizon) :=
  continuousOn_mul (continuousOn_mul hG.B (continuousOn_inv_R hG hR)) (continuousOn_transpose hG.B)

omit [Fintype n] [Fintype m] [DecidableEq m] in
private theorem continuousOn_disturbance (hG : G.HasContinuousCoefficients) :
    ContinuousOn (fun t => G.D t * (G.D t)ᵀ) (Icc 0 G.horizon) :=
  continuousOn_mul hG.D (continuousOn_transpose hG.D)

/-- **Existence if the control is at least as strong as the disturbance.** The Riccati equation has
a positive semidefinite solution on the whole horizon.

Reference: Başar & Olsder, *Dynamic Noncooperative Game Theory* (2nd ed.), §6.5.2,
Remark 6.21. -/
theorem exists_isRiccatiSolution (hT : 0 ≤ G.horizon) (hG : G.HasContinuousCoefficients)
    (hW : G.HasPosWeights) (h : ∀ t ∈ Icc 0 G.horizon, (G.B t * (G.R t)⁻¹ * (G.B t)ᵀ -
      (γ ^ 2)⁻¹ • (G.D t * (G.D t)ᵀ)).PosSemidef) :
    ∃ P, G.IsRiccatiSolution γ P ∧ ∀ t ∈ Icc 0 G.horizon, (P t).PosSemidef := by
  obtain ⟨P, hP, hpos, hd⟩ := exists_riccati_of_posSemidef
    (S := fun t => G.B t * (G.R t)⁻¹ * (G.B t)ᵀ - (γ ^ 2)⁻¹ • (G.D t * (G.D t)ᵀ)) hT hG.A
    ((continuousOn_control hG hW.R).sub (continuousOn_smul _ (continuousOn_disturbance hG))) hG.Q
    hW.finalQ h hW.Q
  exact ⟨P, isRiccatiSolution_of_hasDerivWithinAt hP (fun t ht => (hpos t ht).isHermitian) hd, hpos⟩

/-- **Existence for a large weight of the disturbance.** For all large `γ`, the Riccati equation has
a positive semidefinite solution on the whole horizon.

Reference: Başar & Olsder, *Dynamic Noncooperative Game Theory* (2nd ed.), §6.5.2,
Theorem 6.19. The theorem in the book also shows that there is a critical value. -/
theorem eventually_exists_isRiccatiSolution (hT : 0 ≤ G.horizon)
    (hG : G.HasContinuousCoefficients) (hW : G.HasPosWeights) :
    ∀ᶠ γ in atTop, ∃ P, G.IsRiccatiSolution γ P ∧
      ∀ t ∈ Icc 0 G.horizon, (P t).PosSemidef := by
  have hS (t : ℝ) (ht : t ∈ Icc 0 G.horizon) :
      (G.B t * (G.R t)⁻¹ * (G.B t)ᵀ).PosSemidef := by
    simpa using (hW.R t ht).posSemidef.inv.mul_mul_conjTranspose_same (G.B t)
  have hlim : Tendsto (fun γ : ℝ => (γ ^ 2)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop two_ne_zero)
  filter_upwards [hlim.eventually (eventually_exists_riccati hT hG.A
    (continuousOn_control hG hW.R) hG.Q (continuousOn_disturbance hG) hW.finalQ hS hW.Q
    fun t _ => isSymm_mul_transpose_self (G.D t)), eventually_gt_atTop 0]
    with γ ⟨P, hP, hs, hd⟩ hγ
  have h := isRiccatiSolution_of_hasDerivWithinAt hP hs hd
  exact ⟨P, h, fun t ht => .of_dotProduct_mulVec_nonneg (hs t ht) fun x => by
    simpa [quadraticValue] using h.quadraticValue_nonneg hγ.ne' hG hW ht x⟩

omit [DecidableEq m] in
/-- **Feedback saddles exist for a large weight of the disturbance.** In particular, the rules have
a play from every time and state.

Reference: Başar & Olsder, *Dynamic Noncooperative Game Theory* (2nd ed.), §6.5.2,
Theorem 6.19. -/
theorem eventually_exists_isFeedbackSaddle (hT : 0 ≤ G.horizon)
    (hG : G.HasContinuousCoefficients) (hW : G.HasPosWeights) :
    ∀ᶠ γ in atTop, ∃ (p : ℝ → (n → ℝ) → m → ℝ) (q : ℝ → (n → ℝ) → k → ℝ),
      (G.toDifferentialGame γ).IsFeedbackSaddle p q := by
  classical
  filter_upwards [eventually_exists_isRiccatiSolution hT hG hW, eventually_gt_atTop 0]
    with γ ⟨P, hP, _⟩ hγ
  exact ⟨G.controller P, G.disturbance γ P,
    (hP.solvesIsaacs hγ.ne' fun t ht => hW.R t (Ioo_subset_Icc_self ht)).isFeedbackSaddle
      fun _ hs => hP.exists_isPlay hG hW.R hs⟩

omit [DecidableEq m] in
/-- **Disturbance attenuation is possible.** For all large `γ` there is a feedback rule that, from
the origin and against every continuous disturbance, has a play and keeps the energy of the output
at or below `γ²` times the energy of the disturbance.

Reference: Başar & Bernhard, *$H_\infty$-Optimal Control and Related Minimax Design Problems*
(2nd ed.), §4.3.1, Theorem 4.5. In the book, the weight of the control is the identity. -/
theorem eventually_exists_attenuation (hT : 0 ≤ G.horizon)
    (hG : G.HasContinuousCoefficients) (hW : G.HasPosWeights) :
    ∀ᶠ γ in atTop, ∃ p : ℝ → (n → ℝ) → m → ℝ, ∀ w : ℝ → k → ℝ,
      ContinuousOn w (Icc 0 G.horizon) → ∃ x : ℝ → n → ℝ, x 0 = 0 ∧
        (G.toDifferentialGame γ).IsPlay 0 x (fun t => (p t (x t), w t)) ∧
        (∫ t in (0)..G.horizon, (x t ⬝ᵥ G.Q t *ᵥ x t + p t (x t) ⬝ᵥ G.R t *ᵥ p t (x t))) +
          x G.horizon ⬝ᵥ G.finalQ *ᵥ x G.horizon ≤
            γ ^ 2 * ∫ t in (0)..G.horizon, w t ⬝ᵥ w t := by
  classical
  filter_upwards [eventually_exists_isRiccatiSolution hT hG hW, eventually_gt_atTop 0]
    with γ ⟨P, hP, _⟩ hγ
  refine ⟨G.controller P, fun w hw => ?_⟩
  obtain ⟨x, hx₀, hx⟩ := hP.exists_isPlay_controller hG hW.R hw (left_mem_Icc.mpr hT) 0
  exact ⟨x, hx₀, hx, hP.hinf_bound hγ.ne' (fun t ht => hW.R t (Ioo_subset_Icc_self ht)) hT hx hx₀
    ((continuousOn_dotProduct hw hw).intervalIntegrable_of_Icc hT)⟩

end

end GameTheoryLib.ZeroSumDifferentialLQGame
