module

public import GameTheoryLib.Examples.Population.BaseStations
public import GameTheoryLib.Population.PriceOfAnarchy

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# The price of anarchy for base stations

Many users choose one of several base stations, as in
`GameTheoryLib.Examples.Population.BaseStations`. At the equilibrium, the total rate is at least
half of the best total rate. No better factor is possible: with one very good station and many other
stations, the ratio comes close to two.
-/

namespace GameTheoryLib.Examples.BaseStations

public section

open Convexity PopulationGame

variable {B : Type*} {σ : B → ℝ} {K P : ℝ}

/-- If a station gets more users, then their total rate does not fall. -/
theorem monotoneOn_mul_rate (hσ : ∀ s, 0 < σ s) (hK : 0 < K) (hP : 0 < P) (s : B) :
    MonotoneOn (fun x => x * rate σ K P s x) (Set.Ici 0) := by
  intro y hy x hx hyx
  rcases (Set.mem_Ici.1 hy).eq_or_lt with rfl | hy₀
  · have := hσ s
    have hx₀ : 0 ≤ x := hx
    simpa [rate] using mul_nonneg hx₀ (Real.log_nonneg (le_add_of_nonneg_right (by positivity) :
      1 ≤ 1 + P / (σ s + K * x * P)))
  have hσs := hσ s
  have hx₀ : 0 < x := hy₀.trans_le hyx
  have hu : 0 < P / (σ s + K * x * P) := by positivity
  have h₁ : P / (σ s + K * y * P) ≤ x / y * (P / (σ s + K * x * P)) := by
    rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg (mul_nonneg hP.le hσs.le) (sub_nonneg.2 hyx)]
  have h₂ := one_add_mul_self_le_rpow_one_add (by linarith : -1 ≤ P / (σ s + K * x * P))
    ((one_le_div hy₀).2 hyx)
  have h₃ : rate σ K P s y ≤ x / y * rate σ K P s x := by
    rw [rate, rate, ← Real.log_rpow (by positivity)]
    exact Real.log_le_log (by positivity) (by linarith)
  calc y * rate σ K P s y ≤ y * (x / y * rate σ K P s x) := mul_le_mul_of_nonneg_left h₃ hy₀.le
    _ = x * rate σ K P s x := by field_simp

/-- **The total rate at the equilibrium is at least half of the best total rate.**

Compare Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), equation
(8.29). The source has no bound. -/
theorem welfare_le_two_mul [Finite B] (hσ : ∀ s, 0 < σ s) (hK : 0 < K) (hP : 0 < P)
    {x : StdSimplex ℝ B} (hx : (loadGame (rate σ K P)).IsNashEquilibrium x) (y : StdSimplex ℝ B) :
    (loadGame (rate σ K P)).welfare y ≤ 2 * (loadGame (rate σ K P)).welfare x :=
  hx.welfare_le_two_mul (fun s => (strictAntiOn_rate hσ hK hP s).antitoneOn)
    (fun s u hu => by
      have := hσ s
      have hu₀ := hu.1
      exact Real.log_nonneg (le_add_of_nonneg_right (by positivity)))
    (fun s => (monotoneOn_mul_rate hσ hK hP s).mono Set.Icc_subset_Ici_self) y

/-- The noise of one very good station and `N` other stations. -/
@[expose]
def manyNoise (N : ℕ) (δ : ℝ) : Option (Fin N) → ℝ
  | none => δ ^ 2
  | some _ => 1 + δ ^ 2

/-- The state in which the share `δ` is at the good station, and the other users divide equally. -/
private noncomputable def spread {N : ℕ} (hN : 0 < N) {δ : ℝ} (h₀ : 0 ≤ δ) (h₁ : δ ≤ 1) :
    StdSimplex ℝ (Option (Fin N)) :=
  ⟨Finsupp.equivFunOnFinite.symm fun s => s.elim δ fun _ => (1 - δ) / N, fun s => by
    rcases s with _ | s
    · exact h₀
    · exact div_nonneg (sub_nonneg.2 h₁) N.cast_nonneg, by
    have : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
    rw [Finsupp.sum_fintype _ _ fun _ => rfl]
    simp [Fintype.sum_option]
    field_simp
    ring⟩

/-- **The factor two is the best one.** For each factor below two, there are finitely many stations
and an equilibrium such that the total rate times the factor is lower than in some other state. -/
theorem exists_welfare_lt {ρ : ℝ} (hρ : ρ < 2) :
    ∃ (N : ℕ) (σ : Option (Fin N) → ℝ) (K P : ℝ) (x y : StdSimplex ℝ (Option (Fin N))),
      (∀ s, 0 < σ s) ∧ 0 < K ∧ 0 < P ∧ (loadGame (rate σ K P)).IsNashEquilibrium x ∧
        ρ * (loadGame (rate σ K P)).welfare x < (loadGame (rate σ K P)).welfare y := by
  -- It is enough to consider `ρ ≥ 1`.
  wlog hρ₁ : 1 ≤ ρ generalizing ρ
  · obtain ⟨N, σ, K, P, x, y, hσ, hK, hP, hx, h⟩ := this one_lt_two le_rfl
    refine ⟨N, σ, K, P, x, y, hσ, hK, hP, hx,
      (mul_le_mul_of_nonneg_right (not_le.1 hρ₁).le ?_).trans_lt h⟩
    linarith [welfare_le_two_mul hσ hK hP hx y]
  let δ := (2 - ρ) / 7
  have hδ : 0 < δ := by simp only [δ]; linarith
  have hδ₁ : δ ≤ 1 / 7 := by simp only [δ]; linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ ^ 2)
  have hN₀ : (0 : ℝ) < N := (by positivity : (0 : ℝ) < 1 / δ ^ 2).trans hN
  have hN₁ : 0 < N := by exact_mod_cast hN₀
  have hN₂ : 1 / (N : ℝ) < δ ^ 2 := by
    rw [div_lt_comm₀ hN₀ (by positivity)]
    exact hN
  have hσ : ∀ s, 0 < manyNoise N δ s := by
    rintro (_ | s) <;> simp only [manyNoise] <;> positivity
  have hP : 0 < δ ^ 2 := by positivity
  have hK : 0 < 1 / δ ^ 2 := by positivity
  have hKP (u : ℝ) : 1 / δ ^ 2 * u * δ ^ 2 = u := by field_simp
  have hlog {t : ℝ} (ht : 0 < t) : δ ^ 2 / (t + δ ^ 2) ≤ Real.log (1 + δ ^ 2 / t) := by
    have h := Real.one_sub_inv_le_log_of_pos (by positivity : 0 < 1 + δ ^ 2 / t)
    refine le_trans (le_of_eq ?_) h
    field_simp
    ring
  refine ⟨N, manyNoise N δ, 1 / δ ^ 2, δ ^ 2, .single none, spread hN₁ hδ.le (by linarith), hσ, hK,
    hP, ?_, ?_⟩
  · rw [isNashEquilibrium_iff_forall_mem_support]
    intro a ha b
    have : a = none := by
      simpa using ha
    subst this
    rcases b with _ | b
    · exact le_rfl
    · have h : δ ^ 2 + 1 / δ ^ 2 * δ ^ 2 = 1 + δ ^ 2 := by
        field_simp
        ring
      simp [loadGame, rate, manyNoise, -one_div, h]
  · have h₁ : (loadGame (rate (manyNoise N δ) (1 / δ ^ 2) (δ ^ 2))).welfare (.single none) ≤
        δ ^ 2 := by
      rw [welfare, groupPayoff_single]
      simp only [loadGame, rate, manyNoise, hKP, StdSimplex.weights_single, Finsupp.single_eq_same]
      have h := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + δ ^ 2 / (δ ^ 2 + 1))
      have : δ ^ 2 / (δ ^ 2 + 1) ≤ δ ^ 2 := div_le_self hP.le (by linarith)
      linarith
    have hw₀ : (spread hN₁ hδ.le (by linarith : δ ≤ 1)).weights none = δ := rfl
    have hw₁ (i : Fin N) : (spread hN₁ hδ.le (by linarith : δ ≤ 1)).weights (some i) =
      (1 - δ) / N := rfl
    have hs : 0 < (1 - δ) / N := div_pos (by linarith) hN₀
    have hs₁ : (1 - δ) / N ≤ δ ^ 2 :=
      (div_le_div_of_nonneg_right (by linarith) hN₀.le).trans hN₂.le
    have h₂ : δ * (δ ^ 2 / (δ ^ 2 + δ + δ ^ 2)) +
        (1 - δ) * (δ ^ 2 / (1 + δ ^ 2 + (1 - δ) / N + δ ^ 2)) ≤
          (loadGame (rate (manyNoise N δ) (1 / δ ^ 2) (δ ^ 2))).welfare
          (spread hN₁ hδ.le (by linarith)) := by
      rw [welfare, groupPayoff_eq_sum, Fintype.sum_option]
      simp only [loadGame, rate, manyNoise, hKP, hw₀, hw₁, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      rw [← mul_assoc, mul_div_cancel₀ _ hN₀.ne']
      exact add_le_add (mul_le_mul_of_nonneg_left (hlog (by positivity)) hδ.le)
        (mul_le_mul_of_nonneg_left (hlog (by positivity)) (by linarith))
    have h₃ : 1 - 2 * δ ≤ δ / (δ ^ 2 + δ + δ ^ 2) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [pow_pos hδ 3]
    have h₄ : 1 - 3 * δ ^ 2 ≤ 1 / (1 + δ ^ 2 + (1 - δ) / N + δ ^ 2) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [mul_nonneg hP.le hs.le, mul_pos hP hP]
    have h₅ : ρ < (1 - 2 * δ) + (1 - δ) * (1 - 3 * δ ^ 2) := by
      have : ρ = 2 - 7 * δ := by simp only [δ]; ring
      rw [this]
      nlinarith [pow_pos hδ 3]
    calc _ ≤ ρ * δ ^ 2 := mul_le_mul_of_nonneg_left h₁ (by linarith)
      _ < ((1 - 2 * δ) + (1 - δ) * (1 - 3 * δ ^ 2)) * δ ^ 2 := mul_lt_mul_of_pos_right h₅ hP
      _ ≤ (δ / (δ ^ 2 + δ + δ ^ 2) + (1 - δ) * (1 / (1 + δ ^ 2 + (1 - δ) / N + δ ^ 2))) * δ ^ 2 :=
        mul_le_mul_of_nonneg_right (add_le_add h₃ (mul_le_mul_of_nonneg_left h₄ (by linarith)))
          hP.le
      _ = _ := by ring
      _ ≤ _ := h₂

end

end GameTheoryLib.Examples.BaseStations
