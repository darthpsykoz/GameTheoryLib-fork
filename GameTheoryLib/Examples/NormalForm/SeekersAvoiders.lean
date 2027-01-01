module

public import GameTheoryLib.NormalForm.LargeGames

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Seekers and avoiders

There are two places, `n` seekers and `n` avoiders. A seeker likes company: the payoff is the share
of all players at the own place. An avoider does not: the payoff is minus this share.

For every `n ≥ 1`, this game has no Nash equilibrium in pure actions
(`not_isNashEquilibrium`). A seeker only stays at the place with more people. Then no avoider
stays there, so there are at least as many people at the other place. But there is always a pure
profile at which nobody can gain more than `5 / n` (`exists_isApproxNashEquilibrium`).
-/

namespace GameTheoryLib.Examples.SeekersAvoiders

open Convexity Finset MathlibExtras StrategicGame

public section

variable {n : ℕ}

/-- The player `(true, k)` is a seeker, and `(false, k)` is an avoider. The actions are the two
places. -/
@[expose] noncomputable def payoff (i : Bool × Fin n) (a : Bool) (q : StdSimplex ℝ Bool) : ℝ :=
  if i.1 then q.weights a else -q.weights a

/-- After a move to the other place, there is one more player at this place. -/
private theorem card_update (σ : Bool × Fin n → Bool) (i : Bool × Fin n) :
    #{j | Function.update σ i (!σ i) j = !σ i} = #{j | σ j = !σ i} + 1 := by
  rw [← card_insert_of_notMem (s := ({j | σ j = !σ i} : Finset _)) (a := i) (by simp)]
  congr 1
  ext j
  by_cases h : j = i
  · subst h
    simp
  · simp [h]

/-- There is no Nash equilibrium in pure actions. -/
theorem not_isNashEquilibrium [NeZero n] (σ : Bool × Fin n → Bool) :
    ¬ (distributionGame (fun _ a => a) (payoff (n := n))).IsNashEquilibrium σ := by
  intro h
  have hN : (0 : ℝ) < Fintype.card (Bool × Fin n) := by exact_mod_cast Fintype.card_pos
  -- A seeker is at the larger place, and an avoider is not.
  have hs (k : Fin n) : #{j | σ j = !σ (true, k)} + 1 ≤ #{j | σ j = σ (true, k)} := by
    have h₁ : payoff (true, k) (Function.update σ (true, k) (!σ (true, k)) (true, k))
        (empiricalLaw (Function.update σ (true, k) (!σ (true, k)))) ≤
        payoff (true, k) (σ (true, k)) (empiricalLaw σ) := h (true, k) (!σ (true, k))
    rw [Function.update_self] at h₁
    simp only [payoff, ite_true, weights_empiricalLaw, card_update] at h₁
    exact_mod_cast (div_le_div_iff_of_pos_right hN).1 h₁
  have ha (k : Fin n) : #{j | σ j = σ (false, k)} ≤ #{j | σ j = !σ (false, k)} + 1 := by
    have h₁ : payoff (false, k) (Function.update σ (false, k) (!σ (false, k)) (false, k))
        (empiricalLaw (Function.update σ (false, k) (!σ (false, k)))) ≤
        payoff (false, k) (σ (false, k)) (empiricalLaw σ) := h (false, k) (!σ (false, k))
    rw [Function.update_self] at h₁
    simp only [payoff, Bool.false_eq_true, ite_false, weights_empiricalLaw, card_update,
      neg_le_neg_iff] at h₁
    exact_mod_cast (div_le_div_iff_of_pos_right hN).1 h₁
  -- The two places together have `2 n` players, so the numbers do not differ by one.
  have hsum (b : Bool) : #{j | σ j = b} + #{j | σ j = !b} = 2 * n := by
    have h₁ := card_filter_add_card_filter_not (s := univ) fun j => σ j = b
    have h₂ : ({j | ¬ σ j = b} : Finset _) = ({j | σ j = !b} : Finset (Bool × Fin n)) := by
      ext j
      cases b <;> simp
    rw [h₂] at h₁
    simpa using h₁
  let b := σ (true, 0)
  have h₀ := hs 0
  have h₁ (k : Fin n) : σ (false, k) = !b := by
    by_contra hk
    have hk : σ (false, k) = b := by simpa using hk
    have h₂ := ha k
    have h₃ := hsum b
    rw [hk] at h₂
    change _ + 1 ≤ #{j | σ j = b} at h₀
    change #{j | σ j = !b} + 1 ≤ _ at h₀
    lia
  -- So all avoiders are at the smaller place, which has at least `n` players.
  have h₂ : n ≤ #{j | σ j = !b} := by
    have h₃ : (univ.image fun k : Fin n => (false, k)) ⊆ ({j | σ j = !b} : Finset _) := by
      intro j hj
      obtain ⟨k, -, rfl⟩ := mem_image.1 hj
      simpa using h₁ k
    have h₄ := card_le_card h₃
    rwa [card_image_of_injective _ (Prod.mk_right_injective false), card_univ, Fintype.card_fin]
      at h₄
  have h₃ := hsum b
  change #{j | σ j = !b} + 1 ≤ #{j | σ j = b} at h₀
  lia

/-- There is a pure profile at which nobody can gain more than `5 / n`. -/
theorem exists_isApproxNashEquilibrium [NeZero n] :
    ∃ σ : Bool × Fin n → Bool,
      (distributionGame (fun _ a => a) (payoff (n := n))).IsApproxNashEquilibrium (5 / n) σ := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  obtain ⟨σ, hσ⟩ := exists_isApproxNashEquilibrium_of_lipschitz (u := payoff (n := n))
    (fun _ a => a) zero_le_one fun i a p q => by
      have h : |p.weights a - q.weights a| ≤ 1 * l1Dist p q := by
        rw [one_mul]
        exact single_le_sum (f := fun a => |p.weights a - q.weights a|)
          (fun _ _ => abs_nonneg _) (mem_univ a)
      unfold payoff
      split_ifs
      · exact h
      · rwa [neg_sub_neg, abs_sub_comm]
  refine ⟨σ, ?_⟩
  convert hσ using 1
  simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
  push_cast
  field_simp
  norm_num

end

end GameTheoryLib.Examples.SeekersAvoiders
