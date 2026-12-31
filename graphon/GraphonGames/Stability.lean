module

public import GraphonGames.Response

import GraphonGames.BestResponse
import Mathlib.Tactic.Linarith

/-!
# Equilibria depend continuously on the graphon and on the payoffs

With weak interaction, the distance between the equilibria of two graphon games is at most a
constant times the distance between the graphon operators plus the distance between the payoffs.
So the equilibria of games on a convergent sequence of networks converge to the equilibrium of
the graphon game.
-/

namespace GraphonGames.GraphonGame

public section

open Filter MeasureTheory Set Topology

variable {α E : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] {G G' : GraphonGame α E μ} {m ℓ ℓ' : ℝ}

/-- **Equilibria are stable under changes of the graphon and of the payoffs.** The function `d`
bounds, for each player, the change of payoff differences between the two games.

Reference: Parise & Ozdaglar, *Graphon Games: A Statistical Framework for Network Games and
Interventions* (arXiv:1802.00080v5), Theorem 3. There, `d` comes from a
parameter of the payoffs. -/
theorem IsRegular.norm_sub_le_of_isNashEquilibrium (hG : G.IsRegular m ℓ)
    (hG' : G'.IsRegular m ℓ') {z₀ : E} (h₀ : MemLp (fun x => hG.response x z₀) 2 μ)
    (h : ℓ * ‖(kernelOp G.kernel : Lp E 2 μ →L[ℝ] Lp E 2 μ)‖ < m)
    (hact : ∀ x, G'.actions x = G.actions x) {d : Lp ℝ 2 μ} (hd : 0 ≤ d)
    (hpay : ∀ᵐ x ∂μ, ∀ a ∈ G.actions x, ∀ b ∈ G.actions x, ∀ z,
      (G.payoff x a z - G.payoff x b z) - (G'.payoff x a z - G'.payoff x b z) ≤ d x * ‖a - b‖)
    {s s' : Lp E 2 μ} (hs : G.IsNashEquilibrium s) (hs' : G'.IsNashEquilibrium s') :
    ‖s - s'‖ ≤
      (ℓ * ‖(kernelOp (G.kernel - G'.kernel) : Lp E 2 μ →L[ℝ] Lp E 2 μ)‖ * ‖s'‖ + ‖d‖) /
        (m - ℓ * ‖(kernelOp G.kernel : Lp E 2 μ →L[ℝ] Lp E 2 μ)‖) := by
  set T : Lp E 2 μ →L[ℝ] Lp E 2 μ := kernelOp G.kernel
  set D : Lp E 2 μ →L[ℝ] Lp E 2 μ := kernelOp (G.kernel - G'.kernel)
  have hm := hG.pos
  have h₁ : ‖s - hG.responseLp h₀ (G'.aggregate s')‖ ≤ ℓ / m * (‖T‖ * ‖s - s'‖ + ‖D‖ * ‖s'‖) := by
    conv_lhs => rw [← (hG.isNashEquilibrium_iff h₀).mp hs]
    refine (hG.norm_responseLp_sub_le h₀ _ _).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (div_nonneg hG.nonneg hm.le)
    have e : G.aggregate s - G'.aggregate s' = T (s - s') + D s' := by
      simp only [T, D, aggregate, map_sub, sub_apply]
      abel
    rw [e]
    exact (norm_add_le _ _).trans (add_le_add (T.le_opNorm _) (D.le_opNorm _))
  have h₂ : ‖hG.responseLp h₀ (G'.aggregate s') - s'‖ ≤ 1 / m * ‖d‖ := by
    refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
    filter_upwards [Lp.coeFn_sub (hG.responseLp h₀ (G'.aggregate s')) s', hs', hpay,
      hG.coeFn_responseLp h₀ (G'.aggregate s'), (Lp.coeFn_nonneg d).mpr hd] with x h₁ h₂ h₃ h₄ h₅
    have h₆ := hG.isBestResponse_response x (G'.aggregate s' x)
    obtain ⟨h₇, h₈⟩ := h₂
    have h₉ := hG'.strongConcaveOn x (G'.aggregate s' x)
    rw [hact x] at h₇ h₈ h₉
    rw [h₁, Pi.sub_apply, h₄, Real.norm_of_nonneg h₅, one_div_mul_eq_div]
    exact norm_sub_le_of_isMaxOn hm h₅ (hG.strongConcaveOn x _) h₉ h₆.1 h₇ h₆.2 h₈
      (h₃ _ h₆.1 _ h₇ _)
  have h₃ : ‖s - s'‖ ≤ ℓ / m * (‖T‖ * ‖s - s'‖ + ‖D‖ * ‖s'‖) + 1 / m * ‖d‖ := by
    rw [← sub_add_sub_cancel s (hG.responseLp h₀ (G'.aggregate s')) s']
    exact (norm_add_le _ _).trans (add_le_add h₁ h₂) |>.trans_eq (by rw [sub_add_sub_cancel])
  rw [le_div_iff₀ (sub_pos.mpr h)]
  have h₄ := mul_le_mul_of_nonneg_left h₃ hm.le
  have e : m * (ℓ / m * (‖T‖ * ‖s - s'‖ + ‖D‖ * ‖s'‖) + 1 / m * ‖d‖) =
      ℓ * (‖T‖ * ‖s - s'‖ + ‖D‖ * ‖s'‖) + ‖d‖ := by field_simp
  rw [e] at h₄
  linarith

/-- **Equilibria of network games converge to the equilibrium of the graphon game.** Let the
graphon operators of the games `Γ n` converge to the one of `G` in norm, and let the payoffs
converge in the sense that the bounds `d n` tend to zero. If `G` has weak interaction, then all
choices of equilibria of the games `Γ n` converge to the equilibrium of `G`.

The operators converge if the kernels converge in `L²`, because `kernelOp` is continuous. For
graphons, `Graphon.tendsto_kernelOp_of_cutNorm` shows that convergence in the cut norm is
enough. -/
theorem IsRegular.tendsto_of_isNashEquilibrium {ι : Type*} {F : Filter ι}
    {Γ : ι → GraphonGame α E μ} (hG : G.IsRegular m ℓ) (hΓ : ∀ n, (Γ n).IsRegular m ℓ) {z₀ : E}
    (h₀ : ∀ n, MemLp (fun x => (hΓ n).response x z₀) 2 μ)
    (h : ℓ * ‖(kernelOp G.kernel : Lp E 2 μ →L[ℝ] Lp E 2 μ)‖ < m)
    (hact : ∀ n x, (Γ n).actions x = G.actions x) {d : ι → Lp ℝ 2 μ} (hd : ∀ n, 0 ≤ d n)
    (hpay : ∀ n, ∀ᵐ x ∂μ, ∀ a ∈ G.actions x, ∀ b ∈ G.actions x, ∀ z,
      ((Γ n).payoff x a z - (Γ n).payoff x b z) - (G.payoff x a z - G.payoff x b z) ≤
        d n x * ‖a - b‖)
    (hker : Tendsto (fun n => (kernelOp (Γ n).kernel : Lp E 2 μ →L[ℝ] Lp E 2 μ)) F
      (𝓝 (kernelOp G.kernel))) (hd0 : Tendsto d F (𝓝 0))
    {s : ι → Lp E 2 μ} {t : Lp E 2 μ} (hs : ∀ n, (Γ n).IsNashEquilibrium (s n))
    (ht : G.IsNashEquilibrium t) : Tendsto s F (𝓝 t) := by
  let L : Lp ℝ 2 (μ.prod μ) →L[ℝ] Lp E 2 μ →L[ℝ] Lp E 2 μ := kernelOp
  have hT : Tendsto (fun n => ‖L (Γ n).kernel‖) F (𝓝 ‖L G.kernel‖) :=
    hker.norm
  have hD : Tendsto (fun n => ‖L ((Γ n).kernel - G.kernel)‖) F (𝓝 0) := by
    simp only [map_sub]
    exact tendsto_iff_norm_sub_tendsto_zero.mp hker
  have hev : ∀ᶠ n in F, ℓ * ‖L (Γ n).kernel‖ < m := (hT.const_mul ℓ).eventually_lt_const h
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) (hev.mono fun n hn => ?_)
    (g := fun n => (ℓ * ‖L ((Γ n).kernel - G.kernel)‖ * ‖t‖ + ‖d n‖) /
      (m - ℓ * ‖L (Γ n).kernel‖)) ?_
  · exact (hΓ n).norm_sub_le_of_isNashEquilibrium hG (h₀ n) hn (fun x => (hact n x).symm) (hd n)
      (by simpa only [hact n] using hpay n) (hs n) ht
  · have h₁ := ((hD.const_mul ℓ).mul_const ‖t‖).add hd0.norm
    have h₂ := h₁.div ((hT.const_mul ℓ).const_sub m) (sub_pos.mpr h).ne'
    rw [mul_zero, zero_mul, norm_zero, add_zero, zero_div] at h₂
    exact h₂

end

end GraphonGames.GraphonGame
