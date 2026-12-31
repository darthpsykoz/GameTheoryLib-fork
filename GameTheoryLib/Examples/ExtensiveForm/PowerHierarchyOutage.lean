module

public import GameTheoryLib.Examples.ExtensiveForm.PowerHierarchy

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# An order of moves for the outage probability

This continues `PowerHierarchy` with the success rate `exp (-c / x)`. This is one minus an outage
probability.

- There is a plan for each number of users (`exists_isPlan_exp`). So there is always an equilibrium
  if the users move one after the other. If they move at the same time, then there is none for
  `(K - 1) * c ≥ 1` (`order_helps`).
- For two users with `c = 1`, the powers are `2` and `3` (`two_users`).

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), §§7.3.1
and 7.5.
-/

namespace GameTheoryLib.Examples.PowerControl

public section

open Finset
open scoped NNReal

variable {K : ℕ}

/-- If there is a best ratio for each load, then there is a plan for each number of users. -/
theorem exists_isPlan {f : ℝ → ℝ} (hf : ∀ b, 0 ≤ b → ∃ γ, IsTarget f b γ) (K : ℕ) :
    ∃ γ : Fin K → ℝ, IsPlan f γ := by
  induction K with
  | zero => exact ⟨Fin.elim0, fun i => i.elim0⟩
  | succ K ih =>
    obtain ⟨γ, hγ⟩ := ih
    -- Add a new user who moves first.
    obtain ⟨g, hg⟩ := hf (1 / restShare γ 0 - 1) (sub_nonneg.2
      ((one_le_div (hγ.restShare_pos (Nat.zero_le K))).2 (hγ.restShare_le_one 0)))
    have hrest (k : ℕ) : restShare (Fin.cons g γ : Fin (K + 1) → ℝ) (k + 1) = restShare γ k := by
      simp [restShare, sum_filter, Fin.sum_univ_succ, powerShare]
    refine ⟨Fin.cons g γ, fun i => ?_⟩
    induction i using Fin.cases with
    | zero => simpa [load, hrest] using hg
    | succ i => simpa [load, hrest] using hγ i

/-- For the success rate `exp (-c / x)`, the best ratio under the load `b` is `c / (1 + c * b)`. -/
theorem isTarget_exp {b c : ℝ} (hc : 0 < c) (hb : 0 ≤ b) :
    IsTarget (fun x => Real.exp (-(c / x))) b (c / (1 + c * b)) := by
  have hd : 0 < 1 + c * b := by positivity
  have hform {x : ℝ} (hx : 0 < x) : loadedEfficiency (fun x => Real.exp (-(c / x))) b x =
      Real.exp (-(c * b)) / c * ((c / x - c * b) * Real.exp (-(c / x - c * b))) := by
    have h1 : Real.exp (-(c / x)) = Real.exp (-(c * b)) * Real.exp (-(c / x - c * b)) := by
      rw [← Real.exp_add]
      ring_nf
    rw [loadedEfficiency, h1]
    field_simp
  refine ⟨by positivity, ?_, fun x hx _ hne => ?_⟩
  · rw [← mul_div_assoc, div_lt_one hd]
    linarith
  · have hval : c / (c / (1 + c * b)) - c * b = 1 := by
      field_simp
      ring
    rw [hform (by positivity : 0 < c / (1 + c * b)), hval]
    rcases hx.eq_or_lt with rfl | hx
    · simp only [loadedEfficiency, div_zero]
      positivity
    · rw [hform hx]
      refine mul_lt_mul_of_pos_left ?_ (by positivity)
      have hne' : c / x - c * b - 1 ≠ 0 := fun h => hne (by
        rw [eq_div_iff hd.ne']
        field_simp at h
        linarith)
      have := Real.add_one_lt_exp hne'
      generalize c / x - c * b = v at *
      rw [one_mul]
      calc v * Real.exp (-v) < Real.exp (v - 1) * Real.exp (-v) := by
            gcongr
            linarith
        _ = Real.exp (-1) := by rw [← Real.exp_add]; ring_nf

/-- **An order always leads to an equilibrium.** For the success rate `exp (-c / x)` and each number
of users, there is a plan. Without an order, this needs `(K - 1) * c < 1`. -/
theorem exists_isPlan_exp {c : ℝ} (hc : 0 < c) (K : ℕ) :
    ∃ γ : Fin K → ℝ, IsPlan (fun x => Real.exp (-(c / x))) γ :=
  exists_isPlan (fun _ hb => ⟨_, isTarget_exp hc hb⟩) K

/-- For the success rate `exp (-c / x)` with `(K - 1) * c ≥ 1`, there is no equilibrium if all users
move at the same time, but there is one if they move in an order. -/
theorem order_helps {h : Fin K → ℝ≥0} {s : ℝ≥0} {R : Fin K → ℝ}
    (hh : ∀ i, 0 < h i) (hs : 0 < s) (hR : ∀ i, 0 < R i) {c : ℝ≥0} (hc : 0 < c)
    (hK : 1 ≤ ((K : ℝ) - 1) * c) :
    (¬ ∃ q, (game h s R fun x => Real.exp (-(c / x))).IsNashEquilibrium q) ∧
      ∃ σ : Fin K → (Fin K → ℝ≥0) → ℝ≥0, UsesPast σ ∧
        IsOrderedEquilibrium (efficiency h s R fun x => Real.exp (-(c / x))) σ := by
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  have : Nonempty (Fin K) := by
    rcases Nat.eq_zero_or_pos K with rfl | hK0
    · norm_num at hK
      linarith
    · exact ⟨⟨0, hK0⟩⟩
  constructor
  · rw [exists_isNashEquilibrium_iff hh hs hR (isPeak_exp hc'), Fintype.card_fin]
    exact hK.not_gt
  · obtain ⟨γ, hγ⟩ := exists_isPlan_exp hc' K
    exact exists_isOrderedEquilibrium hγ hh hs hR

/-! ### Two users -/

/-- For two users with the success rate `exp (-1 / x)`, the first user has the ratio `1 / 2` and the
second one has the ratio `1`. -/
theorem isPlan_two : IsPlan (fun x => Real.exp (-(1 / x))) ![1 / 2, 1] := by
  have h1 : load ![(1 / 2 : ℝ), 1] 1 = 0 := by
    simp [load, restShare, sum_filter, Fin.sum_univ_two]
  have h0 : load ![(1 / 2 : ℝ), 1] 0 = 1 := by
    simp [load, restShare, sum_filter, Fin.sum_univ_two, powerShare]
    norm_num
  intro i
  fin_cases i
  · have := isTarget_exp (c := 1) one_pos zero_le_one
    norm_num at this h0 ⊢
    rwa [h0]
  · have := isTarget_exp (c := 1) one_pos le_rfl
    norm_num at this h1 ⊢
    rwa [h1]

/-- Two users with unit gains and unit noise choose the powers `2` and `3`, one after the other. If
they move at the same time, then there is no equilibrium. -/
theorem two_users {σ : Fin 2 → (Fin 2 → ℝ≥0) → ℝ≥0} (hσ : UsesPast σ)
    (hE : IsOrderedEquilibrium
      (efficiency (fun _ => 1) 1 (fun _ => 1) fun x => Real.exp (-(1 / x))) σ)
    {p : Fin 2 → ℝ≥0} (hp : ∀ i, p i = σ i p) : (p 0 : ℝ) = 2 ∧ (p 1 : ℝ) = 3 := by
  have h := received_eq isPlan_two (fun _ => one_pos) one_pos (fun _ => one_pos) hσ hE hp
  have e0 : powerShare ![(1 / 2 : ℝ), 1] 0 * (1 / restShare ![(1 / 2 : ℝ), 1] 0) = 2 := by
    simp [powerShare, restShare, Fin.sum_univ_two]
    norm_num
  have e1 : powerShare ![(1 / 2 : ℝ), 1] 1 * (1 / restShare ![(1 / 2 : ℝ), 1] 0) = 3 := by
    simp [powerShare, restShare, Fin.sum_univ_two]
    norm_num
  have h0 := h 0
  have h1 := h 1
  rw [NNReal.coe_one, one_mul, e0] at h0
  rw [NNReal.coe_one, one_mul, e1] at h1
  exact ⟨h0, h1⟩

end

end GameTheoryLib.Examples.PowerControl
