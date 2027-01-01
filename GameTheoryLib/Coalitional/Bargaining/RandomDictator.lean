module

public import GameTheoryLib.Coalitional.Bargaining.Multiplication

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bargaining or tossing a coin

If the players cannot agree, they can draw lots: one of them is chosen at random and takes the best
possible payoff, and the others get nothing more than without an agreement. Bargaining should be at
least as good as this for everybody.

The Nash solution has this property. It is even the only solution with this property that is
independent of irrelevant alternatives. This is a theorem of Moulin. Symmetry, efficiency and the
choice of units do not have to be assumed. If the lots have unequal probabilities, then the same is
true for the Nash solution with these probabilities as weights.
-/

open Set

namespace GameTheoryLib

namespace BargainingGame

public section

variable {N : Type*}

/-- The player `i` is chosen with the probability `w i` and gets the best possible payoff, and the
others get the disagreement payoffs. The solution is at least as good as this for everybody.

Reference: Thomson, *Cooperative Models of Bargaining* (1994), §4.1, midpoint domination, for equal
probabilities. -/
@[expose] def BeatsRandomDictator (w : N → ℝ) (φ : BargainingGame N → N → ℝ) : Prop :=
  ∀ G : BargainingGame N, G.IsComprehensive →
    ∀ i, G.disagreement i + w i * (G.utopia i - G.disagreement i) ≤ φ G i

/-- Independence of irrelevant alternatives, for the games in which the players can give up payoffs.

Reference: Thomson, *Cooperative Models of Bargaining* (1994), contraction independence. -/
@[expose] def IsContractionIndependent (φ : BargainingGame N → N → ℝ) : Prop :=
  ∀ G H : BargainingGame N, G.IsComprehensive → H.IsComprehensive →
    G.disagreement = H.disagreement → G.alternatives ⊆ H.alternatives → φ H ∈ G.alternatives →
      φ G = φ H

variable [Fintype N] {w : N → ℝ}

private theorem utopia_shareOne (i : N) : (shareOne N).utopia i = 1 := by
  classical
  exact utopia_eq (fun x hx =>
    (Finset.single_le_sum (fun i _ => hx.1 i) (Finset.mem_univ i)).trans hx.2)
      ⟨Pi.single i 1, ⟨Pi.single_nonneg.2 zero_le_one, by simp⟩, Pi.single_eq_same i 1⟩

/-- **The Nash solution and random dictators.** The weights `w` are positive and sum to one. A
solution gives each game an agreement, is at least as good for everybody as a random dictator who is
chosen with the probabilities `w`, and is independent of irrelevant alternatives if and only if it
is the Nash solution with the weights `w`. -/
theorem beatsRandomDictator_iff (hw : ∀ i, 0 < w i) (hsum : ∑ i, w i = 1)
    {φ : BargainingGame N → N → ℝ} :
    ((∀ G : BargainingGame N, G.IsComprehensive → φ G ∈ G.alternatives) ∧
      BeatsRandomDictator w φ ∧ IsContractionIndependent φ) ↔
        ∀ G : BargainingGame N, G.IsComprehensive → φ G = G.weightedNashSolution w := by
  have hW := isWelfare_weightedProduct hw
  have hmem (G : BargainingGame N) : G.weightedNashSolution w ∈ G.alternatives :=
    (hW.isWelfareSolution_welfareSolution G).1
  constructor
  · rintro ⟨h₁, h₂, h₃⟩ G hG
    have hlt := disagreement_lt_weightedNashSolution hw G
    have hle := (eq_weightedNashSolution_iff_sum_le hw (hmem G) hlt).1 rfl
    have hx := hmem G
    set x := G.weightedNashSolution w
    have hgain (i : N) : 0 < x i - G.disagreement i := sub_pos.2 (hlt i)
    -- A large game in which the random dictator already gives `x`.
    let a : N → ℝ := fun i => (x i - G.disagreement i) / w i
    have ha (i : N) : 0 < a i := div_pos (hgain i) (hw i)
    let H := (shareOne N).rescale a G.disagreement ha
    have hH : H.IsComprehensive := isNormalized_shareOne.2.rescale a G.disagreement ha
    have hd : H.disagreement = G.disagreement := by
      change a * 0 + G.disagreement = _
      rw [mul_zero, zero_add]
    have hu (i : N) : H.utopia i = a i + G.disagreement i := by
      rw [show H.utopia = _ from utopia_rescale _ _ _ ha]
      simp [utopia_shareOne]
    have hge (i : N) : x i ≤ φ H i := by
      refine le_trans (le_of_eq ?_) (h₂ H hH i)
      rw [hu, hd]
      have := (hw i).ne'
      simp only [a]
      field_simp
      ring
    have hφ : φ H = x := by
      obtain ⟨z, hz, hzφ⟩ := h₁ H hH
      have hzw (i : N) : w i ≤ z i := by
        have h := hge i
        rw [← hzφ] at h
        change x i ≤ a i * z i + G.disagreement i at h
        have h' : a i * w i ≤ a i * z i := by
          rw [show a i * w i = x i - G.disagreement i from div_mul_cancel₀ _ (hw i).ne']
          linarith
        exact le_of_mul_le_mul_left h' (ha i)
      have hzeq : z = w := by
        have hs := (Finset.sum_eq_sum_iff_of_le fun i _ => hzw i).1
          ((Finset.sum_le_sum fun i _ => hzw i).antisymm (hz.2.trans hsum.ge))
        exact funext fun i => (hs i (Finset.mem_univ i)).symm
      rw [← hzφ, hzeq]
      funext i
      change a i * w i + G.disagreement i = x i
      rw [show a i * w i = x i - G.disagreement i from div_mul_cancel₀ _ (hw i).ne']
      ring
    have hsub : G.alternatives ⊆ H.alternatives := by
      intro y hy
      refine ⟨fun i => w i * ((y i - G.disagreement i) / (x i - G.disagreement i)),
        ⟨fun i => mul_nonneg (hw i).le
          (div_nonneg (sub_nonneg.2 ((hG y hy).1 i)) (hgain i).le), (hle y hy).trans hsum.le⟩,
        funext fun i => ?_⟩
      have h₁ := (hw i).ne'
      have h₂ := (hgain i).ne'
      change a i * (w i * ((y i - G.disagreement i) / (x i - G.disagreement i))) +
        G.disagreement i = y i
      simp only [a]
      field_simp
      ring
    rw [← hφ]
    exact h₃ G H hG hH hd.symm hsub (hφ ▸ hx)
  · intro h
    refine ⟨fun G hG => h G hG ▸ hmem G, fun G hG i => ?_, fun G H hG hH hd hsub hφ => ?_⟩
    · rw [h G hG]
      have hlt := disagreement_lt_weightedNashSolution hw G
      have hgain := sub_pos.2 (hlt i)
      obtain ⟨y, hy, hyi⟩ := G.exists_eq_utopia i
      have hle := (eq_weightedNashSolution_iff_sum_le hw (hmem G) hlt).1 rfl y hy
      have hi := (Finset.single_le_sum (f := fun i => w i * ((y i - G.disagreement i) /
        (G.weightedNashSolution w i - G.disagreement i))) (fun j _ => mul_nonneg (hw j).le
          (div_nonneg (sub_nonneg.2 ((hG y hy).1 j)) (sub_pos.2 (hlt j)).le))
            (Finset.mem_univ i)).trans (hle.trans hsum.le)
      rw [hyi, ← mul_div_assoc, div_le_one hgain] at hi
      linarith
    · rw [h G hG, h H hH]
      rw [h H hH] at hφ
      exact hW.welfareSolution_eq_of_subset hd hsub hφ

/-- **The theorem of Moulin.** A solution gives each game an agreement, is at least as good for
everybody as a random dictator with equal probabilities, and is independent of irrelevant
alternatives if and only if it is the Nash solution.

Reference: Thomson, *Cooperative Models of Bargaining* (1994), Theorem 4. -/
theorem beatsRandomDictator_iff_nashSolution [Nonempty N] {φ : BargainingGame N → N → ℝ} :
    ((∀ G : BargainingGame N, G.IsComprehensive → φ G ∈ G.alternatives) ∧
      BeatsRandomDictator (fun _ => (Fintype.card N : ℝ)⁻¹) φ ∧ IsContractionIndependent φ) ↔
        ∀ G : BargainingGame N, G.IsComprehensive → φ G = G.nashSolution := by
  have hcard : (0 : ℝ) < Fintype.card N := Nat.cast_pos.2 Fintype.card_pos
  have hw (i : N) : 0 < (fun _ : N => (Fintype.card N : ℝ)⁻¹) i := inv_pos.2 hcard
  have heq (G : BargainingGame N) : G.weightedNashSolution (fun _ => (Fintype.card N : ℝ)⁻¹) =
      G.nashSolution := by
    have h := G.isNashSolution_nashSolution
    refine ((eq_weightedNashSolution_iff_sum_le hw h.1 h.lt).2 fun y hy => ?_).symm
    rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_inv_cancel₀ hcard.ne', inv_mul_le_iff₀ hcard, mul_one]
    exact h.sum_div_le hy
  rw [beatsRandomDictator_iff hw (by simp [hcard.ne'])]
  simp only [heq]

end

end BargainingGame

end GameTheoryLib
