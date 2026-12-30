module

public import GameTheoryLib.Coalitional.Bargaining.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-!
# Bargaining solutions that maximize the welfare of the gains

A welfare function assigns a number to the gains of all players. If it is continuous, increasing,
and prefers the middle of two gain vectors with the same welfare, then every bargaining game has
exactly one agreement with the largest welfare. This solution is efficient and does not depend on
irrelevant alternatives. If the welfare function treats all players in the same way, then the
solution is symmetric. If a change of units multiplies the welfare by a constant, then the solution
does not depend on the units.
-/

open Set

namespace GameTheoryLib

namespace BargainingGame

variable {N : Type*}

@[expose] public section

/-- The welfare function `W` is suited for bargaining: it is continuous, positive if everybody
gains, increasing, and it prefers the middle of two gain vectors with the same welfare. The last two
conditions are only needed where the welfare is positive. -/
structure IsWelfare (W : (N → ℝ) → ℝ) : Prop where
  continuousOn : ContinuousOn W (Ici 0)
  pos (g : N → ℝ) : (∀ i, 0 < g i) → 0 < W g
  lt_of_le (g h : N → ℝ) : 0 ≤ g → g ≤ h → g ≠ h → 0 < W g → W g < W h
  lt_midpoint (g h : N → ℝ) : 0 ≤ g → 0 ≤ h → g ≠ h → 0 < W g → W g = W h →
    W g < W ((1 / 2 : ℝ) • g + (1 / 2 : ℝ) • h)

/-- The agreement `x` has the largest welfare among the agreements that are at least as good as the
disagreement point for everybody. -/
def IsWelfareSolution (W : (N → ℝ) → ℝ) (G : BargainingGame N) (x : N → ℝ) : Prop :=
  x ∈ G.alternatives ∧ G.disagreement ≤ x ∧
    ∀ y ∈ G.alternatives, G.disagreement ≤ y → W (y - G.disagreement) ≤ W (x - G.disagreement)

open Classical in
/-- The agreement with the largest welfare, if there is one. -/
noncomputable def welfareSolution (W : (N → ℝ) → ℝ) (G : BargainingGame N) : N → ℝ :=
  if h : ∃ x, G.IsWelfareSolution W x then h.choose else G.disagreement

variable {W : (N → ℝ) → ℝ} {G : BargainingGame N} {x y : N → ℝ}

theorem IsWelfare.exists_isWelfareSolution (hW : IsWelfare W) (G : BargainingGame N) :
    ∃ x, G.IsWelfareSolution W x := by
  have hcont : ContinuousOn (fun x => W (x - G.disagreement))
      (G.alternatives ∩ Ici G.disagreement) :=
    hW.continuousOn.comp (by fun_prop) fun x hx => fun i => sub_nonneg.2 (hx.2 i)
  obtain ⟨x, ⟨hx, hd⟩, h⟩ := (G.isCompact.inter_right isClosed_Ici).exists_isMaxOn
    ⟨_, G.disagreement_mem, mem_Ici.2 le_rfl⟩ hcont
  exact ⟨x, hx, hd, fun y hy hy' => h ⟨hy, hy'⟩⟩

/-- The largest welfare is positive. -/
theorem IsWelfare.pos_of_isWelfareSolution (hW : IsWelfare W) (hx : G.IsWelfareSolution W x) :
    0 < W (x - G.disagreement) := by
  obtain ⟨y, hy, hlt⟩ := G.exists_lt
  exact (hW.pos _ fun i => sub_pos.2 (hlt i)).trans_le (hx.2.2 y hy fun i => (hlt i).le)

theorem IsWelfare.unique (hW : IsWelfare W) (hx : G.IsWelfareSolution W x)
    (hy : G.IsWelfareSolution W y) : x = y := by
  by_contra hne
  have heq : W (x - G.disagreement) = W (y - G.disagreement) :=
    le_antisymm (hy.2.2 x hx.1 hx.2.1) (hx.2.2 y hy.1 hy.2.1)
  have h := hW.lt_midpoint (x - G.disagreement) (y - G.disagreement)
    (fun i => sub_nonneg.2 (hx.2.1 i)) (fun i => sub_nonneg.2 (hy.2.1 i))
    (fun h => hne (sub_left_injective h)) (hW.pos_of_isWelfareSolution hx) heq
  have hmid : (1 / 2 : ℝ) • (x - G.disagreement) + (1 / 2 : ℝ) • (y - G.disagreement) =
      ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) - G.disagreement := by
    module
  rw [hmid] at h
  refine h.not_ge (hx.2.2 _ (G.convex hx.1 hy.1 (by norm_num) (by norm_num) (by norm_num))
    fun i => ?_)
  have := hx.2.1 i
  have := hy.2.1 i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linarith

theorem IsWelfare.isWelfareSolution_welfareSolution (hW : IsWelfare W) (G : BargainingGame N) :
    G.IsWelfareSolution W (G.welfareSolution W) := by
  have h := hW.exists_isWelfareSolution G
  rw [welfareSolution, dite_eq_left h]
  exact h.choose_spec

theorem IsWelfare.isWelfareSolution_iff_eq (hW : IsWelfare W) :
    G.IsWelfareSolution W x ↔ x = G.welfareSolution W :=
  ⟨fun h => hW.unique h (hW.isWelfareSolution_welfareSolution G),
    fun h => h ▸ hW.isWelfareSolution_welfareSolution G⟩

/-- The solution with the largest welfare is efficient. -/
theorem IsWelfare.isEfficient (hW : IsWelfare W) (G : BargainingGame N) :
    G.IsEfficient (G.welfareSolution W) := by
  have h := hW.isWelfareSolution_welfareSolution G
  intro y hy hle
  by_contra hne
  exact (hW.lt_of_le _ _ (fun i => sub_nonneg.2 (h.2.1 i))
    (fun i => sub_le_sub_right (hle i) _)
    (fun h => hne (sub_left_injective h).symm) (hW.pos_of_isWelfareSolution h)).not_ge
      (h.2.2 y hy (h.2.1.trans hle))

/-- Agreements that were not chosen do not matter for the solution with the largest welfare. -/
theorem IsWelfare.welfareSolution_eq_of_subset (hW : IsWelfare W) {H : BargainingGame N}
    (hd : G.disagreement = H.disagreement) (hsub : G.alternatives ⊆ H.alternatives)
    (hmem : H.welfareSolution W ∈ G.alternatives) :
    G.welfareSolution W = H.welfareSolution W := by
  have h := hW.isWelfareSolution_welfareSolution H
  refine (hW.isWelfareSolution_iff_eq.1 ⟨hmem, hd ▸ h.2.1, fun y hy hy' => ?_⟩).symm
  rw [hd]
  exact h.2.2 y (hsub hy) (hd ▸ hy')

/-- If the welfare does not depend on the names of the players, then everybody gets the same in a
symmetric game. -/
theorem IsWelfare.welfareSolution_apply_eq (hW : IsWelfare W)
    (hsymm : ∀ (g : N → ℝ) (π : Equiv.Perm N), W (g ∘ π) = W g) (hG : G.IsSymmetric) (i j : N) :
    G.welfareSolution W i = G.welfareSolution W j := by
  classical
  have h := hW.isWelfareSolution_welfareSolution G
  set π := Equiv.swap i j
  have hd (k : N) : G.disagreement (π k) = G.disagreement k := hG.1 _ _
  have hcomp : G.welfareSolution W ∘ π - G.disagreement =
      (G.welfareSolution W - G.disagreement) ∘ π := by
    funext k
    simp only [Pi.sub_apply, Function.comp_apply, hd]
  have : G.IsWelfareSolution W (G.welfareSolution W ∘ π) :=
    ⟨hG.2 _ h.1 _, fun k => (hd k).symm.trans_le (h.2.1 (π k)), fun y hy hy' => by
      rw [hcomp, hsymm]
      exact h.2.2 y hy hy'⟩
  simpa [π] using congrFun (hW.unique this h) j

/-- If a change of the units multiplies the welfare by a constant, then the solution does not depend
on the units and the origins of the utilities. -/
theorem IsWelfare.welfareSolution_rescale (hW : IsWelfare W)
    (hscale : ∀ a : N → ℝ, (∀ i, 0 < a i) → ∃ c, 0 < c ∧ ∀ g, 0 ≤ g → W (a * g) = c * W g)
    (G : BargainingGame N) (a b : N → ℝ) (ha : ∀ i, 0 < a i) :
    (G.rescale a b ha).welfareSolution W = a * G.welfareSolution W + b := by
  have h := hW.isWelfareSolution_welfareSolution G
  obtain ⟨c, hc, hW'⟩ := hscale a ha
  have hsub (y : N → ℝ) : a * y + b - (G.rescale a b ha).disagreement =
      a * (y - G.disagreement) := by
    funext i
    simp only [rescale, Pi.sub_apply, Pi.add_apply, Pi.mul_apply]
    ring
  refine (hW.isWelfareSolution_iff_eq.1 ⟨mem_image_of_mem _ h.1, fun i => ?_, ?_⟩).symm
  · exact add_le_add_left (mul_le_mul_of_nonneg_left (h.2.1 i) (ha i).le) _
  · rintro _ ⟨y, hy, rfl⟩ hd
    have hd' : G.disagreement ≤ y := fun i =>
      le_of_mul_le_mul_left (le_of_add_le_add_right (hd i)) (ha i)
    rw [hsub, hsub, hW' (y - _) fun i => sub_nonneg.2 (hd' i),
      hW' (_ - _) fun i => sub_nonneg.2 (h.2.1 i)]
    exact mul_le_mul_of_nonneg_left (h.2.2 y hy hd') hc.le

end

end BargainingGame

end GameTheoryLib
