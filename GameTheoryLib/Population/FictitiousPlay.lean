module

public import GameTheoryLib.Population.BestResponse
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import GameTheoryLib.MathlibExtras.Dissipation
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Fictitious play in continuous time

In fictitious play, the state is the average of all choices up to now, and the present choices are
best replies to this average. In continuous time, the state then moves in the direction of a best
reply, but more and more slowly: at the time `t`, the speed is divided by `t`
(`IsFictitiousPlayPath`). We start at the time `1`.

If the time is measured on a logarithmic scale, then this is the best response dynamics
(`isFictitiousPlayPath_iff`). So all results for these dynamics carry over: for Lipschitz payoffs, a
path starts at each state (`exists_isFictitiousPlayPath`), and both dynamics have the same limit
points (`mapClusterPt_comp_exp_iff`).

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), equation
(3.66).
-/

namespace GameTheoryLib.ClassGame

public section

open Convexity Filter MathlibExtras MeasureTheory Set
open scoped NNReal Topology

variable {Θ : Type*} {A : Θ → Type*} {G : ClassGame Θ A} {x : ℝ → ∀ θ, StdSimplex ℝ (A θ)}

/-- **Fictitious play in continuous time**, from the time `1` on. The path `x` is Lipschitz in time.
At almost all times `t`, the state of each class moves in the direction of a best reply for the
present state, with the factor `1 / t`.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), equation
(3.66), with all masses equal to one. -/
@[expose] def IsFictitiousPlayPath (G : ClassGame Θ A) (x : ℝ → ∀ θ, StdSimplex ℝ (A θ)) : Prop :=
  (∃ K : ℝ, ∀ s, 1 ≤ s → ∀ t, 1 ≤ t → ∀ θ a,
    |(x s θ).weights a - (x t θ).weights a| ≤ K * |s - t|) ∧
  ∀ᵐ t : ℝ, 1 < t → ∀ θ, ∃ q, G.IsBestReply (x t) θ q ∧
    ∀ a, HasDerivAt (fun s => (x s θ).weights a)
      ((q.weights a - (x t θ).weights a) / t) t

/-- Null sets of times stay null sets if the time is measured on another scale. -/
private theorem ae_comp {p : ℝ → Prop} (hp : ∀ᵐ t : ℝ, p t) {f g : ℝ → ℝ} {S : Set ℝ}
    (hg : DifferentiableOn ℝ g (f '' S)) (hgf : ∀ s ∈ S, g (f s) = s) :
    ∀ᵐ s : ℝ, s ∈ S → p (f s) := by
  rw [ae_iff] at hp ⊢
  have h₁ : volume (f '' S ∩ {t | ¬p t}) = 0 := measure_mono_null inter_subset_right hp
  have h₂ := addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
    (hg.mono inter_subset_left) h₁
  refine measure_mono_null (fun s hs => ?_) h₂
  simp only [mem_ofPred_eq, Classical.not_imp] at hs
  exact ⟨f s, ⟨mem_image_of_mem f hs.1, hs.2⟩, hgf s hs.1⟩

private theorem abs_log_sub_le {s t : ℝ} (hs : 1 ≤ s) (ht : 1 ≤ t) :
    |Real.log s - Real.log t| ≤ |s - t| := by
  wlog hst : s ≤ t generalizing s t
  · rw [abs_sub_comm, abs_sub_comm s]
    exact this ht hs (le_of_not_ge hst)
  have hs₀ : 0 < s := one_pos.trans_le hs
  have ht₀ : 0 < t := one_pos.trans_le ht
  rw [abs_of_nonpos (sub_nonpos.2 (Real.log_le_log hs₀ hst)), abs_of_nonpos (sub_nonpos.2 hst),
    neg_sub, neg_sub, ← Real.log_div ht₀.ne' hs₀.ne']
  refine (Real.log_le_sub_one_of_pos (div_pos ht₀ hs₀)).trans ?_
  rw [div_sub_one hs₀.ne']
  exact div_le_self (sub_nonneg.2 hst) hs

/-- **A logarithmic scale of time.** A path follows fictitious play if and only if it follows the
best response dynamics with the time `log t`. -/
theorem isFictitiousPlayPath_iff :
    G.IsFictitiousPlayPath x ↔ G.IsBestResponsePath fun s => x (Real.exp s) := by
  constructor
  · rintro ⟨⟨K, hK⟩, hd⟩
    have hd' : ∀ᵐ s : ℝ, 0 < s → ∀ θ, ∃ q, G.IsBestReply (x (Real.exp s)) θ q ∧
        ∀ a, HasDerivAt (fun s => (x (Real.exp s) θ).weights a)
          (q.weights a - (x (Real.exp s) θ).weights a) s := by
      have h₁ := ae_comp hd (f := Real.exp) (g := Real.log) (S := Ioi 0)
        (fun t ht => by
          obtain ⟨s, -, rfl⟩ := ht
          exact (Real.differentiableAt_log (Real.exp_pos s).ne').differentiableWithinAt)
        fun s _ => Real.log_exp s
      filter_upwards [h₁] with s hs hs₀ θ
      obtain ⟨q, hq, hq'⟩ := hs hs₀ (Real.one_lt_exp_iff.2 hs₀) θ
      refine ⟨q, hq, fun a => ((hq' a).comp s (Real.hasDerivAt_exp s)).congr_deriv ?_⟩
      exact div_mul_cancel₀ _ (Real.exp_pos s).ne'
    refine ⟨⟨1, fun s hs t ht θ a => ?_⟩, hd'⟩
    refine abs_sub_le_of_ae (f := fun s => (x (Real.exp s) θ).weights a) (fun T => ?_) ?_ hs ht
    · obtain ⟨L, hL⟩ := (Real.contDiff_exp (n := 1)).contDiffOn.exists_lipschitzOnWith
        (by decide) (convex_Icc 0 T) isCompact_Icc
      refine ⟨K.toNNReal * L, LipschitzOnWith.of_dist_le_mul fun r hr s hs => ?_⟩
      refine (hK _ (Real.one_le_exp hr.1) _ (Real.one_le_exp hs.1) θ a).trans ?_
      rw [NNReal.coe_mul, mul_assoc]
      exact mul_le_mul (Real.le_coe_toNNReal K) (hL.dist_le_mul r hr s hs) (abs_nonneg _)
        (NNReal.coe_nonneg _)
    · filter_upwards [hd'] with s hs hs₀
      obtain ⟨q, -, hq⟩ := hs hs₀ θ
      refine ⟨_, hq a, abs_le.2 ⟨?_, ?_⟩⟩
      · linarith [q.weights_nonneg a, (x (Real.exp s) θ).weights_apply_le_one a]
      · linarith [q.weights_apply_le_one a, (x (Real.exp s) θ).weights_nonneg a]
  · rintro ⟨⟨K, hK⟩, hd⟩
    have hx (t : ℝ) (ht : 1 ≤ t) : Real.exp (Real.log t) = t := Real.exp_log (one_pos.trans_le ht)
    refine ⟨⟨|K|, fun s hs t ht θ a => ?_⟩, ?_⟩
    · have h₁ := hK _ (Real.log_nonneg hs) _ (Real.log_nonneg ht) θ a
      simp only [hx s hs, hx t ht] at h₁
      exact h₁.trans (mul_le_mul (le_abs_self K) (abs_log_sub_le hs ht) (abs_nonneg _)
        (abs_nonneg K))
    · have h₁ := ae_comp hd (f := Real.log) (g := Real.exp) (S := Ioi 1)
        Real.differentiable_exp.differentiableOn fun t ht => hx t (le_of_lt ht)
      filter_upwards [h₁] with t ht ht₁ θ
      have ht₀ : 0 < t := one_pos.trans ht₁
      obtain ⟨q, hq, hq'⟩ := ht ht₁ (Real.log_pos ht₁) θ
      simp only [hx t ht₁.le] at hq hq'
      refine ⟨q, hq, fun a => ?_⟩
      have h₂ := (hq' a).comp t (Real.hasDerivAt_log ht₀.ne')
      rw [← div_eq_mul_inv] at h₂
      refine h₂.congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds ht₁] with s hs
      rw [Function.comp_apply, hx s (le_of_lt hs)]

/-- **Existence.** If the payoffs are Lipschitz in the state, then a path of fictitious play in
continuous time starts at each state. -/
theorem exists_isFictitiousPlayPath [Fintype Θ] [∀ θ, Fintype (A θ)]
    (hG : ∀ θ a, IsLipschitzOnStates fun x => G.payoff x θ a) (p : ∀ θ, StdSimplex ℝ (A θ)) :
    ∃ x, G.IsFictitiousPlayPath x ∧ x 1 = p := by
  obtain ⟨y, hy, hy₀⟩ := exists_isBestResponsePath hG p
  refine ⟨fun t => y (Real.log t), isFictitiousPlayPath_iff.2 ?_, ?_⟩
  · simpa only [Real.log_exp] using hy
  · simpa only [Real.log_one] using hy₀

/-- The limit points of a path do not depend on the scale of time. -/
theorem mapClusterPt_comp_exp_iff {z : ∀ θ, StdSimplex ℝ (A θ)} :
    MapClusterPt z atTop (fun s => x (Real.exp s)) ↔ MapClusterPt z atTop x := by
  have h : map (fun s => x (Real.exp s)) atTop = map x atTop := by
    conv_rhs => rw [← Real.map_exp_atTop, Filter.map_map]
    rfl
  exact iff_of_eq (congrArg (ClusterPt z) h)

end

end GameTheoryLib.ClassGame
