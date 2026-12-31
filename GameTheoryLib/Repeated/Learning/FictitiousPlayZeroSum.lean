module

public import GameTheoryLib.NormalForm.ReplicatorPaths
public import GameTheoryLib.NormalForm.ZeroSum.MatrixValue
public import GameTheoryLib.Repeated.Learning.FictitiousPlay.LimitPoints
public import GameTheoryLib.Repeated.Learning.ZeroSumPlay

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Fictitious play in zero-sum games

Fictitious play finds the value of each matrix game. After enough rounds, the frequencies of the
past choices are nearly optimal strategies (`MatrixGame.exists_forall_isValue_sum_le`), and the best
average payoff against them is close to the value (`MatrixGame.tendsto_iSup_fictitiousPlay`).

In a finite game with two players and a constant sum of the payoffs, the beliefs of each fictitious
play come close to Nash equilibria (`StrategicGame.hasFictitiousPlayProperty_of_sum_eq`). The number
of rounds that this takes does not depend on the play. If there is only one equilibrium, then the
beliefs converge to it.

Reference: Raghavan, *Zero-sum two-person games*, Handbook of Game Theory with Economic
Applications, Volume 2 (1994), Section 3, without a proof.
-/

namespace GameTheoryLib

public section

open Filter
open scoped Topology

namespace MatrixGame

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {A : Matrix ι κ ℝ} {v : ℝ}

/-- **Fictitious play finds nearly optimal strategies.** The row player gets the entries of `A`, and
the column player pays them. The number `v` is the value. (In `IsValue`, the player of the rows
pays, so it is used for the transposed matrix.) After enough rounds, no row earns more than `v + ε`
on average against the past columns, and no column pays less than `v - ε` on average against the
past rows. -/
theorem exists_forall_isValue_sum_le (h : IsValue A.transpose v) (b : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ S : ℕ, ∀ (r : ℕ → ι) (c : ℕ → κ),
      (∀ t i, ∑ s ∈ Finset.range t, A i (c s) ≤ ∑ s ∈ Finset.range t, A (r t) (c s) + b) →
      (∀ t j, ∑ s ∈ Finset.range t, A (r s) (c t) ≤ ∑ s ∈ Finset.range t, A (r s) j + b) →
      ∀ t ≥ S, (∀ i, ∑ s ∈ Finset.range t, A i (c s) ≤ (v + ε) * t) ∧
        ∀ j, (v - ε) * t ≤ ∑ s ∈ Finset.range t, A (r s) j := by
  obtain ⟨S, hS⟩ := exists_forall_sum_sub_sum_le A b hε
  obtain ⟨⟨x, hx, hx₁, hxv⟩, y, hy, hy₁, hyv⟩ := h
  refine ⟨S, fun r c hr hc t ht => ⟨fun i => ?_, fun j => ?_⟩⟩
  · -- Compare with the optimal strategy of the column player.
    calc ∑ s ∈ Finset.range t, A i (c s)
        = ∑ j, x j * ∑ s ∈ Finset.range t, A i (c s) := by rw [← Finset.sum_mul, hx₁, one_mul]
      _ ≤ ∑ j, x j * (∑ s ∈ Finset.range t, A (r s) j + ε * t) :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hS r c hr hc t ht i j) (hx j)
      _ = ∑ s ∈ Finset.range t, ∑ j, x j * A (r s) j + ε * t := by
          simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hx₁, one_mul,
            Finset.mul_sum]
          rw [Finset.sum_comm]
      _ ≤ ∑ s ∈ Finset.range t, v + ε * t := by
          gcongr with s
          exact hxv (r s)
      _ = (v + ε) * t := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          ring
  · -- Compare with the optimal strategy of the row player.
    have h₁ : v * t ≤ ∑ s ∈ Finset.range t, A (r s) j + ε * t :=
      calc v * t = ∑ s ∈ Finset.range t, v := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]
        _ ≤ ∑ s ∈ Finset.range t, ∑ i, A i (c s) * y i := by
            gcongr with s
            exact hyv (c s)
        _ = ∑ i, y i * ∑ s ∈ Finset.range t, A i (c s) := by
            rw [Finset.sum_comm]
            simp only [Finset.mul_sum, mul_comm]
        _ ≤ ∑ i, y i * (∑ s ∈ Finset.range t, A (r s) j + ε * t) :=
            Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hS r c hr hc t ht i j) (hy i)
        _ = _ := by rw [← Finset.sum_mul, hy₁, one_mul]
    linarith

/-- **The value as a limit.** In fictitious play, the average payoff of the best row against the
past columns converges to the value.

Reference: Raghavan, *Zero-sum two-person games*, Handbook of Game Theory with Economic
Applications, Volume 2 (1994), Section 3, without a proof. -/
theorem tendsto_iSup_fictitiousPlay (h : IsValue A.transpose v) {r : ℕ → ι} {c : ℕ → κ}
    (hr : ∀ t i, ∑ s ∈ Finset.range t, A i (c s) ≤ ∑ s ∈ Finset.range t, A (r t) (c s))
    (hc : ∀ t j, ∑ s ∈ Finset.range t, A (r s) (c t) ≤ ∑ s ∈ Finset.range t, A (r s) j) :
    Tendsto (fun t : ℕ => ⨆ i, (∑ s ∈ Finset.range t, A i (c s)) / t) atTop (𝓝 v) := by
  have : Nonempty ι := ⟨r 0⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨S, hS⟩ := exists_forall_isValue_sum_le h 0 (half_pos hε)
  refine ⟨S + 1, fun t ht => ?_⟩
  have ht₀ : (0 : ℝ) < t := Nat.cast_pos.2 (by omega)
  have h₁ : ⨆ i, (∑ s ∈ Finset.range t, A i (c s)) / t ≤ v + ε / 2 := ciSup_le fun i =>
    (div_le_iff₀ ht₀).2 ((hS r c (by simpa using hr) (by simpa using hc) t (by omega)).1 i)
  have h₂ : v ≤ ⨆ i, (∑ s ∈ Finset.range t, A i (c s)) / t := by
    obtain ⟨-, y, hy, hy₁, hyv⟩ := h
    calc v = (∑ s ∈ Finset.range t, v) / t := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_div_cancel_left₀ _ ht₀.ne']
      _ ≤ (∑ s ∈ Finset.range t, ∑ i, A i (c s) * y i) / t := by
          gcongr with s
          exact hyv (c s)
      _ = ∑ i, y i * ((∑ s ∈ Finset.range t, A i (c s)) / t) := by
          rw [Finset.sum_comm]
          simp only [← Finset.sum_mul]
          rw [Finset.sum_div]
          exact Finset.sum_congr rfl fun i _ => by ring
      _ ≤ ∑ i, y i * ⨆ i, (∑ s ∈ Finset.range t, A i (c s)) / t :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
            (le_ciSup (f := fun i => (∑ s ∈ Finset.range t, A i (c s)) / t)
              (Set.finite_range _).bddAbove i) (hy i)
      _ = _ := by rw [← Finset.sum_mul, hy₁, one_mul]
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- In fictitious play, the average payment for the best column against the past rows converges to
the value.

Reference: Raghavan, *Zero-sum two-person games*, Handbook of Game Theory with Economic
Applications, Volume 2 (1994), Section 3, without a proof. -/
theorem tendsto_iInf_fictitiousPlay (h : IsValue A.transpose v) {r : ℕ → ι} {c : ℕ → κ}
    (hr : ∀ t i, ∑ s ∈ Finset.range t, A i (c s) ≤ ∑ s ∈ Finset.range t, A (r t) (c s))
    (hc : ∀ t j, ∑ s ∈ Finset.range t, A (r s) (c t) ≤ ∑ s ∈ Finset.range t, A (r s) j) :
    Tendsto (fun t : ℕ => ⨅ j, (∑ s ∈ Finset.range t, A (r s) j) / t) atTop (𝓝 v) := by
  have : Nonempty κ := ⟨c 0⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨S, hS⟩ := exists_forall_isValue_sum_le h 0 (half_pos hε)
  refine ⟨S + 1, fun t ht => ?_⟩
  have ht₀ : (0 : ℝ) < t := Nat.cast_pos.2 (by omega)
  have h₁ : v - ε / 2 ≤ ⨅ j, (∑ s ∈ Finset.range t, A (r s) j) / t := le_ciInf fun j =>
    (le_div_iff₀ ht₀).2 ((hS r c (by simpa using hr) (by simpa using hc) t (by omega)).2 j)
  have h₂ : ⨅ j, (∑ s ∈ Finset.range t, A (r s) j) / t ≤ v := by
    obtain ⟨⟨x, hx, hx₁, hxv⟩, -⟩ := h
    calc ⨅ j, (∑ s ∈ Finset.range t, A (r s) j) / t
        = ∑ j, x j * ⨅ j, (∑ s ∈ Finset.range t, A (r s) j) / t := by
          rw [← Finset.sum_mul, hx₁, one_mul]
      _ ≤ ∑ j, x j * ((∑ s ∈ Finset.range t, A (r s) j) / t) :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
            (ciInf_le (f := fun j => (∑ s ∈ Finset.range t, A (r s) j) / t)
              (Set.finite_range _).bddBelow j) (hx j)
      _ = (∑ s ∈ Finset.range t, ∑ j, x j * A (r s) j) / t := by
          rw [Finset.sum_comm]
          simp only [← Finset.mul_sum]
          rw [Finset.sum_div]
          simp only [mul_div_assoc]
      _ ≤ (∑ s ∈ Finset.range t, v) / t := by
          gcongr with s
          exact hxv (r s)
      _ = v := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_div_cancel_left₀ _ ht₀.ne']
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end MatrixGame

namespace StrategicGame

open Convexity MathlibExtras NoRegret

variable {N : Type*} [Fintype N] [DecidableEq N] {G : StrategicGame N ℝ}
  [∀ i, Finite (G.strategy i)] {k : ℝ} {s : ℕ → G.Profile}

/-- **Fictitious play with opposite interests.** Let two players have payoffs with a constant sum.
For each `ε > 0`, the beliefs are an `ε`-equilibrium after enough rounds. The number of rounds does
not depend on the play. -/
theorem exists_forall_isApproxNashEquilibrium_beliefs (hN : Fintype.card N = 2)
    (hk : ∀ a, ∑ i, G.payoff a i = k) {ε : ℝ} (hε : 0 < ε) : ∃ S, ∀ s, G.IsFictitiousPlay s →
      ∀ t ≥ S, G.mixedExtension.IsApproxNashEquilibrium ε (G.beliefs s t) := by
  by_cases hne : Nonempty G.Profile
  swap
  · exact ⟨0, fun s => absurd ⟨s 0⟩ hne⟩
  obtain ⟨a₀⟩ := hne
  let x₀ : G.mixedExtension.Profile := fun i => .single (a₀ i)
  have : Nonempty N := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨i⟩ := this
  obtain ⟨j, hij⟩ : ∃ j, i ≠ j := by
    have : Nontrivial N := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
    obtain ⟨j, hj⟩ := exists_ne i
    exact ⟨j, hj.symm⟩
  have huniv : (Finset.univ : Finset N) = {i, j} := by
    refine (Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_).symm
    rw [Finset.card_pair hij, Finset.card_univ, hN]
  have hor (l : N) : l = i ∨ l = j := by
    have := huniv ▸ Finset.mem_univ l
    simpa using this
  -- The payoffs of the player `i` form a matrix.
  have hv (c : G.strategy i) : ∃ v : G.strategy j → ℝ, ∀ x : G.mixedExtension.Profile,
      G.expectedPayoff (deviate (G := G.mixedExtension) x i (StdSimplex.single c)) i =
        (x j).iConvexComb v := by
    obtain ⟨l, hl, v, hv⟩ := exists_payoff_eq_iConvexComb hN x₀ i c
    obtain rfl := (hor l).resolve_left hl.symm
    exact ⟨v, hv⟩
  choose A hA using hv
  have hsum (x : G.mixedExtension.Profile) :
      G.expectedPayoff x i + G.expectedPayoff x j = k := by
    rw [← sum_expectedPayoff hk x, huniv, Finset.sum_pair hij]
  have hi (x : G.mixedExtension.Profile) :
      G.expectedPayoff x i = (x i).iConvexComb fun c => (x j).iConvexComb (A c) := by
    have h := G.expectedPayoff_update x i (x i)
    change G.expectedPayoff (deviate (G := G.mixedExtension) x i (x i)) i = _ at h
    rw [deviate_eq_self] at h
    rw [h]
    exact iConvexComb_congr fun c _ => hA c x
  have hj (x : G.mixedExtension.Profile) (d : G.strategy j) :
      G.expectedPayoff (deviate (G := G.mixedExtension) x j (StdSimplex.single d)) j =
        k - (x i).iConvexComb fun c => A c d := by
    have h := hsum (deviate (G := G.mixedExtension) x j (StdSimplex.single d))
    rw [hi, deviate_of_ne _ _ hij, deviate_self] at h
    simp only [iConvexComb_single] at h
    linarith
  obtain ⟨S, hS⟩ := MatrixGame.exists_forall_sum_sub_sum_le A 0 hε
  refine ⟨S, fun s hs t ht => ?_⟩
  -- Against the beliefs, a payoff is an average over the past rounds.
  have hbel (t : ℕ) (l : N) (f : G.strategy l → ℝ) : (G.beliefs s t l).iConvexComb f =
      (∑ n ∈ Finset.range (t + 1), f (s n l)) / ((t + 1 : ℕ) : ℝ) := by
    simp only [beliefs, iConvexComb_empirical, iConvexComb_single]
  have hs' := isFictitiousPlay_iff.1 hs
  have hr (t : ℕ) (c : G.strategy i) : ∑ n ∈ Finset.range t, A c (s n j) ≤
      ∑ n ∈ Finset.range t, A (s t i) (s n j) + 0 := by
    rcases t with _ | t
    · simp
    have h := hs' t i c
    rw [hA, hA, hbel, hbel, div_le_div_iff_of_pos_right (Nat.cast_pos.2 t.succ_pos)] at h
    rwa [add_zero]
  have hc (t : ℕ) (d : G.strategy j) : ∑ n ∈ Finset.range t, A (s n i) (s t j) ≤
      ∑ n ∈ Finset.range t, A (s n i) d + 0 := by
    rcases t with _ | t
    · simp
    have h := hs' t j d
    rw [hj, hj, hbel, hbel, sub_le_sub_iff_left,
      div_le_div_iff_of_pos_right (Nat.cast_pos.2 t.succ_pos)] at h
    rwa [add_zero]
  let μ := G.beliefs s t
  have hgap (c : G.strategy i) (d : G.strategy j) :
      (μ j).iConvexComb (A c) ≤ (μ i).iConvexComb (fun c => A c d) + ε := by
    have h := hS (fun n => s n i) (fun n => s n j) hr hc (t + 1) (by omega) c d
    have ht₀ : (0 : ℝ) < ((t + 1 : ℕ) : ℝ) := Nat.cast_pos.2 t.succ_pos
    rw [hbel, hbel, div_add' _ _ _ ht₀.ne', div_le_div_iff_of_pos_right ht₀]
    exact h
  have hself (l : N) (q : MixedStrategy (G.strategy l)) :
      G.expectedPayoff (deviate (G := G.mixedExtension) μ l q) l =
        q.iConvexComb fun c =>
          G.expectedPayoff (deviate (G := G.mixedExtension) μ l (StdSimplex.single c)) l :=
    G.expectedPayoff_update μ l q
  -- Average the inequality over the deviation and over the own beliefs.
  have hmix (q : MixedStrategy (G.strategy i)) (p : MixedStrategy (G.strategy j)) :
      G.expectedPayoff (deviate (G := G.mixedExtension) μ i q) i +
        G.expectedPayoff (deviate (G := G.mixedExtension) μ j p) j ≤ k + ε := by
    rw [hself, hself]
    have h₁ (c : G.strategy i) : (μ j).iConvexComb (A c) ≤
        k + ε - p.iConvexComb fun d => k - (μ i).iConvexComb fun c => A c d := by
      have h := iConvexComb_mono (p := p) (f := fun d => k - (μ i).iConvexComb fun c => A c d)
        (g := fun _ => k + ε - (μ j).iConvexComb (A c)) fun d _ => by linarith [hgap c d]
      rw [iConvexComb_const] at h
      linarith
    have h₂ := iConvexComb_mono (p := q) fun c _ => h₁ c
    rw [iConvexComb_const] at h₂
    simp only [hA, hj]
    linarith
  intro l q
  change G.expectedPayoff (deviate (G := G.mixedExtension) μ l q) l ≤ G.expectedPayoff μ l + ε
  rcases hor l with rfl | rfl
  · have h := hmix q (μ j)
    rw [deviate_eq_self] at h
    linarith [hsum μ]
  · have h := hmix (μ i) q
    rw [deviate_eq_self] at h
    linarith [hsum μ]

/-- **Robinson's theorem for games.** Each finite game with two players and a constant sum of the
payoffs has the fictitious play property. -/
theorem hasFictitiousPlayProperty_of_sum_eq (hN : Fintype.card N = 2)
    (hk : ∀ a, ∑ i, G.payoff a i = k) : G.HasFictitiousPlayProperty := fun s hs ε hε => by
  obtain ⟨S, hS⟩ := exists_forall_isApproxNashEquilibrium_beliefs hN hk hε
  exact eventually_atTop.2 ⟨S, hS s hs⟩

/-- **One equilibrium.** Let two players have payoffs with a constant sum, and let there be only one
equilibrium in mixed strategies. Then the beliefs of each fictitious play converge to it. -/
theorem IsFictitiousPlay.tendsto_beliefs (hs : G.IsFictitiousPlay s) (hN : Fintype.card N = 2)
    (hk : ∀ a, ∑ i, G.payoff a i = k) {z : G.mixedExtension.Profile}
    (hz : ∀ p, G.mixedExtension.IsNashEquilibrium p → p = z) :
    Tendsto (G.beliefs s) atTop (𝓝 z) :=
  (hasFictitiousPlayProperty_of_sum_eq hN hk s hs).tendsto_of_unique hz

end StrategicGame

end

end GameTheoryLib
