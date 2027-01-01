module

public import GameTheoryLib.Repeated.Finite.Defs

import GameTheoryLib.MathlibExtras.AverageTracking
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Combination
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The folk theorem for finitely many rounds

For each player, let the stage game have an equilibrium that is better for this player than the
minmax value. Take a feasible payoff vector that gives everybody at least the minmax value. If the
stage game is repeated often enough, then the repeated game has an equilibrium with almost these
payoffs. The necessary number of rounds does not depend on the payoff vector.

Most of the time, the players follow a sequence of actions with the right average. In the last
rounds, they take turns with the equilibria of the stage game. Whoever deviates before loses these
rewards.
-/

namespace GameTheoryLib.FinitelyRepeated

public section

open StrategicGame

variable {N : Type*} {S : StrategicGame N ℝ}

/-- For each mixture of the payoff vectors of profiles in `A`, there is a path in `A` whose total
payoffs follow it. -/
theorem exists_path_of_mem_convexHull [Fintype N] {A : Set S.Profile} {v : N → ℝ}
    (hv : v ∈ convexHull ℝ (S.payoff '' A)) :
    ∃ y : ℕ → S.Profile, (∀ t, y t ∈ A) ∧ ∀ i (M : ℝ), (∀ a, |S.payoff a i| ≤ M) → ∀ n : ℕ,
      |∑ t ∈ Finset.range n, S.payoff (y t) i - n * v i| ≤ ((Fintype.card N : ℝ) + 1) ^ 2 * M := by
  obtain ⟨ι, _, z, w, hz, hind, hw, hw₁, rfl⟩ := eq_pos_convex_span_of_mem_convexHull hv
  have hcard : Fintype.card ι ≤ Fintype.card N + 1 := by
    conv_rhs => rw [← Module.finrank_fintype_fun_eq_card ℝ]
    exact hind.card_le_finrank_succ.trans (Nat.succ_le_succ (Submodule.finrank_le _))
  choose a haA ha using fun j => show ∃ b ∈ A, S.payoff b = z j from hz ⟨j, rfl⟩
  obtain ⟨k, hk⟩ := MathlibExtras.exists_tracking_sequence w (fun j => (hw j).le) hw₁
  refine ⟨fun t => a (k t), fun t => haA _, fun i M hM n => ?_⟩
  have h := hk (fun j => S.payoff (a j) i) M (fun j => hM (a j)) n
  have hM₀ : 0 ≤ M := (abs_nonneg _).trans (hM (a (k 0)))
  have hval : (∑ j, w j • z j) i = ∑ j, w j * S.payoff (a j) i := by
    simp [Finset.sum_apply, ha]
  rw [hval]
  refine h.trans (mul_le_mul_of_nonneg_right ?_ hM₀)
  have : (Fintype.card ι : ℝ) ≤ Fintype.card N + 1 := by exact_mod_cast hcard
  gcongr

/-- For each feasible payoff vector, there is a path of play whose total payoffs follow it. -/
theorem exists_path [Fintype N] {v : N → ℝ} (hv : v ∈ S.feasiblePayoffs) :
    ∃ y : ℕ → S.Profile, ∀ i (M : ℝ), (∀ a, |S.payoff a i| ≤ M) → ∀ n : ℕ,
      |∑ t ∈ Finset.range n, S.payoff (y t) i - n * v i| ≤ ((Fintype.card N : ℝ) + 1) ^ 2 * M :=
  let ⟨y, _, hy⟩ := exists_path_of_mem_convexHull (A := Set.univ) (by rwa [Set.image_univ])
  ⟨y, hy⟩

/-- All players in turn, again and again. -/
@[expose] noncomputable def turn [Fintype N] [Nonempty N] (s : ℕ) : N :=
  (Fintype.equivFin N).symm ⟨s % Fintype.card N, Nat.mod_lt _ Fintype.card_pos⟩

/-- After `c` turns of all players, each player had `c` turns. -/
theorem sum_turn [Fintype N] [Nonempty N] (f : N → ℝ) (c : ℕ) :
    ∑ s ∈ Finset.range (c * Fintype.card N), f (turn s) = c * ∑ j, f j := by
  have hone : ∑ s ∈ Finset.range (Fintype.card N), f (turn s) = ∑ j, f j := by
    rw [Finset.sum_range, ← Equiv.sum_comp (Fintype.equivFin N).symm]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [turn, Nat.mod_eq_of_lt k.2]
  induction c with
  | zero => simp
  | succ c ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih]
    have h (s : ℕ) : (turn (c * Fintype.card N + s) : N) = turn s := by
      simp only [turn, Nat.mul_add_mod']
    simp only [h, hone]
    push_cast
    ring

variable [DecidableEq N]

/-- A path for given numbers. It first follows a payoff vector `v` that is above the vector `d` of
punishments. After round `C`, the players take turns with their favorite equilibria of the stage
game, `c` times each. These rewards are so large that no deviation before round `C` pays off, if it
is punished with `d` in all later rounds. -/
theorem exists_rewarded_path [Fintype N] [Nonempty N] {M D g : ℝ} {c T : ℕ}
    (hM : ∀ i a, |S.payoff a i| ≤ M) {β : N → S.Profile} {d v : N → ℝ} {y : ℕ → S.Profile}
    (hβ : ∀ j, S.IsNashEquilibrium (β j)) (hdM : ∀ i, -M ≤ d i)
    (hd : ∀ i, d i ≤ v i) (hreward : ∀ i, Fintype.card N * d i + g ≤ ∑ j, S.payoff (β j) i)
    (hy : ∀ i (n : ℕ), |∑ t ∈ Finset.range n, S.payoff (y t) i - n * v i| ≤ D)
    (hv : ∀ i, |v i| ≤ M) (hc : 2 * M + 2 * D ≤ c * g) (hT : c * Fintype.card N ≤ T) :
    ∃ (x : ℕ → S.Profile) (C : ℕ), C ≤ T ∧ (∀ t, C ≤ t → S.IsNashEquilibrium (x t)) ∧
      (∀ i, ∀ t < C, ∀ b, S.payoff (deviate (x t) i b) i + ((T : ℝ) - t - 1) * d i ≤
        ∑ s ∈ Finset.Ico t T, S.payoff (x s) i) ∧
      ∀ i, |∑ t ∈ Finset.range T, S.payoff (x t) i - T * v i| ≤
        D + (c * Fintype.card N : ℕ) * (2 * M) := by
  set L := c * Fintype.card N with hL
  obtain ⟨C, rfl⟩ : ∃ C, T = C + L := ⟨T - L, by omega⟩
  let x (s : ℕ) : S.Profile := if s < C then y s else β (turn (s - C))
  have hx₁ {s : ℕ} (hs : s < C) : x s = y s := ite_eq_left hs
  have hx₂ (s : ℕ) : x (C + s) = β (turn s) := by
    simp only [x, not_lt.2 (Nat.le_add_right C s), ↓reduceIte, Nat.add_sub_cancel_left]
  have htail (i : N) : ∑ s ∈ Finset.range L, S.payoff (x (C + s)) i =
      c * ∑ j, S.payoff (β j) i := by
    simp only [hx₂]
    exact sum_turn (fun j => S.payoff (β j) i) c
  have hhead (i : N) {t : ℕ} (ht : t ≤ C) :
      ∑ s ∈ Finset.range t, S.payoff (x s) i = ∑ s ∈ Finset.range t, S.payoff (y s) i :=
    Finset.sum_congr rfl fun s hs => by rw [hx₁ ((Finset.mem_range.1 hs).trans_le ht)]
  refine ⟨x, C, Nat.le_add_right C L, fun t ht => ?_, fun i t ht b => ?_, fun i => ?_⟩
  · obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le ht
    rw [hx₂]
    exact hβ _
  · have h₁ := Finset.sum_range_add_sum_Ico (fun s => S.payoff (x s) i)
      (ht.le.trans (Nat.le_add_right C L))
    rw [Finset.sum_range_add, htail, hhead i le_rfl, hhead i ht.le] at h₁
    have h₂ := (abs_le.1 (hy i C)).1
    have h₃ := (abs_le.1 (hy i t)).2
    have h₄ : ((C : ℝ) - t) * d i ≤ (C - t) * v i :=
      mul_le_mul_of_nonneg_left (hd i) (sub_nonneg.2 (Nat.cast_le.2 ht.le))
    have h₅ : (c : ℝ) * (Fintype.card N * d i + g) ≤ c * ∑ j, S.payoff (β j) i :=
      mul_le_mul_of_nonneg_left (hreward i) (Nat.cast_nonneg c)
    have h₆ := (abs_le.1 (hM i (deviate (x t) i b))).2
    have h₇ := hdM i
    have hLc : (L : ℝ) = c * Fintype.card N := by rw [hL, Nat.cast_mul]
    push_cast
    rw [hLc]
    nlinarith
  · rw [Finset.sum_range_add, hhead i le_rfl]
    have h₁ : |∑ s ∈ Finset.range L, S.payoff (x (C + s)) i - L * v i| ≤ L * (2 * M) := by
      have : ∑ s ∈ Finset.range L, S.payoff (x (C + s)) i - L * v i =
          ∑ s ∈ Finset.range L, (S.payoff (x (C + s)) i - v i) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rw [this]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_card_nsmul _ _ (2 * M) fun s _ => ?_).trans_eq (by
        rw [Finset.card_range, nsmul_eq_mul])
      exact (abs_sub _ _).trans (by linarith [hM i (x (C + s)), hv i])
    have h₂ := abs_add_le (∑ s ∈ Finset.range C, S.payoff (y s) i - C * v i)
      (∑ s ∈ Finset.range L, S.payoff (x (C + s)) i - L * v i)
    push_cast
    refine le_trans (le_of_eq (congrArg abs ?_)) (h₂.trans (add_le_add (hy i C) h₁))
    ring

/-- The plan for given numbers, with punishments `p`. -/
private theorem exists_equilibrium_of_rewards [Fintype N] [Nonempty N] {M D g : ℝ} {c T : ℕ}
    (hM : ∀ i a, |S.payoff a i| ≤ M) {β p : N → S.Profile} {d v : N → ℝ} {y : ℕ → S.Profile}
    (hβ : ∀ j, S.IsNashEquilibrium (β j)) (hp : ∀ i b, S.payoff (deviate (p i) i b) i ≤ d i)
    (hd : ∀ i, d i ≤ v i) (hreward : ∀ i, Fintype.card N * d i + g ≤ ∑ j, S.payoff (β j) i)
    (hy : ∀ i (n : ℕ), |∑ t ∈ Finset.range n, S.payoff (y t) i - n * v i| ≤ D)
    (hv : ∀ i, |v i| ≤ M) (hc : 2 * M + 2 * D ≤ c * g) (hT : c * Fintype.card N ≤ T) :
    ∃ σ, (S.finitelyRepeated T).IsNashEquilibrium σ ∧ ∀ i,
      |∑ t ∈ Finset.range T, S.payoff (S.play σ t) i - T * v i| ≤
        D + (c * Fintype.card N : ℕ) * (2 * M) := by
  obtain ⟨x, C, hC, hlate, hearly, hsum⟩ := exists_rewarded_path hM hβ
    (fun i => (abs_le.1 (hM i (deviate (p i) i (p i i)))).1.trans (hp i (p i i)))
    hd hreward hy hv hc hT
  refine ⟨plan x C (fun j _ => p j) T, isNashEquilibrium_plan hC (fun t ht _ => hlate t ht)
    (fun i _ => hp i) hearly, fun i => ?_⟩
  simp only [play_plan]
  exact hsum i

/-- **The folk theorem for finitely many rounds**, for pure actions. For each player, let the stage
game have an equilibrium that is better than the minmax value of this player. If the game is
repeated often enough, then every feasible payoff vector that gives everybody at least the minmax
value is within `ε` of the payoffs of an equilibrium.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Theorem 13.9 and Remark 13.10. The book
has finitely many actions, and mixed actions that are not observed. -/
theorem folk [Finite N] (hb : ∀ i, S.BoundedPayoff i)
    (hS : ∀ i, ∃ a, S.IsNashEquilibrium a ∧ S.pureMinmax i < S.payoff a i) {ε : ℝ} (hε : 0 < ε) :
    ∃ T₀ : ℕ, ∀ T ≥ T₀, ∀ v ∈ S.feasiblePayoffs, (∀ i, S.pureMinmax i ≤ v i) →
      ∃ σ, (S.finitelyRepeated T).IsNashEquilibrium σ ∧
        ∀ i, |(S.finitelyRepeated T).payoff σ i - v i| < ε := by
  let := Fintype.ofFinite N
  rcases isEmpty_or_nonempty N with hN | hN
  · exact ⟨0, fun T _ v _ _ => ⟨fun i => isEmptyElim i, fun i => isEmptyElim i,
      fun i => isEmptyElim i⟩⟩
  obtain ⟨M, hM₀, hM⟩ : ∃ M > 0, ∀ i a, |S.payoff a i| ≤ M := by
    choose m hm using hb
    refine ⟨1 + ∑ i, |m i|, by positivity, fun i a => ?_⟩
    have := Finset.single_le_sum (f := fun i => |m i|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)
    linarith [hm i a, le_abs_self (m i)]
  choose β hβ hgt using hS
  have hS₀ : Nonempty S.Profile := ⟨β hN.some⟩
  set n := (Fintype.card N : ℝ) with hn
  have hn₀ : 0 < n := Nat.cast_pos.2 Fintype.card_pos
  -- A lower bound for all rewards.
  obtain ⟨g, hg₀, hg⟩ : ∃ g > 0, ∀ i, S.pureMinmax i + g ≤ S.payoff (β i) i := by
    obtain ⟨i, hi⟩ := Finite.exists_min fun i => S.payoff (β i) i - S.pureMinmax i
    exact ⟨_, sub_pos.2 (hgt i), fun j => by linarith [hi j]⟩
  have hsum (i : N) : n * S.pureMinmax i + g ≤ ∑ j, S.payoff (β j) i := by
    have h₁ (j : N) : S.pureMinmax i + (if j = i then g else 0) ≤ S.payoff (β j) i := by
      split_ifs with h
      · subst h
        exact hg j
      · rw [add_zero]
        exact pureMinmax_le (hb i) (β j) (hβ j i)
    have h₂ := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => h₁ j
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h₂
    simpa using h₂
  obtain ⟨θ, hθ₀, hθ₁, hθ₂⟩ : ∃ θ > 0, θ ≤ (1 / 2 : ℝ) ∧ θ * (2 * M) ≤ ε / 2 :=
    ⟨min (1 / 2) (ε / (4 * M)), lt_min (by norm_num) (by positivity), min_le_left _ _, by
      calc min (1 / 2) (ε / (4 * M)) * (2 * M) ≤ ε / (4 * M) * (2 * M) := by
            gcongr
            exact min_le_right _ _
        _ = ε / 2 := by field_simp; ring⟩
  choose p d hd hp using fun i => exists_punishment_of_pureMinmax_lt (S := S) (hb i)
    (show S.pureMinmax i < S.pureMinmax i + θ * g / n from lt_add_of_pos_right _ (by positivity))
  have hnd (i : N) : n * d i ≤ n * S.pureMinmax i + θ * g := by
    have := mul_le_mul_of_nonneg_left (hd i).le hn₀.le
    rwa [mul_add, mul_div_cancel₀ _ hn₀.ne'] at this
  set D := (n + 1) ^ 2 * M with hD
  obtain ⟨c, hc⟩ := exists_nat_ge ((2 * M + 2 * D) / (g / 2))
  rw [div_le_iff₀ (by positivity)] at hc
  set L := c * Fintype.card N
  obtain ⟨T₁, hT₁⟩ := exists_nat_gt ((D + L * (2 * M)) / (ε / 2))
  rw [div_lt_iff₀ (by positivity)] at hT₁
  refine ⟨max L (T₁ + 1), fun T hT v hv hvm => ?_⟩
  -- Move the payoffs a little towards the average of the rewards.
  let a : N → ℝ := ∑ j, n⁻¹ • S.payoff (β j)
  have ha (i : N) : a i = (∑ j, S.payoff (β j) i) / n := by
    simp only [a, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    ring
  have hav : a ∈ S.feasiblePayoffs := (convex_convexHull ℝ _).sum_mem
    (fun j _ => inv_nonneg.2 hn₀.le) (by simp [hn]) fun j _ => subset_convexHull ℝ _ ⟨β j, rfl⟩
  let v' : N → ℝ := (1 - θ) • v + θ • a
  have hv' : v' ∈ S.feasiblePayoffs := convex_convexHull ℝ _ hv hav (by linarith) hθ₀.le (by ring)
  have hbound {u : N → ℝ} (hu : u ∈ S.feasiblePayoffs) (i : N) : |u i| ≤ M := by
    have : S.feasiblePayoffs ⊆ {u | u i ∈ Set.Icc (-M) M} := by
      refine convexHull_min ?_
        ((convex_Icc (-M) M).linear_preimage (LinearMap.proj (R := ℝ) (φ := fun _ : N => ℝ) i))
      rintro _ ⟨b, rfl⟩
      exact abs_le.1 (hM i b)
    exact abs_le.2 (this hu)
  obtain ⟨y, hy⟩ := exists_path hv'
  have hdv (i : N) : d i ≤ v' i := by
    have h₁ : S.pureMinmax i + g / n ≤ a i := by
      rw [ha, le_div_iff₀ hn₀, add_mul, div_mul_cancel₀ _ hn₀.ne', mul_comm]
      exact hsum i
    have h₂ : (1 - θ) * S.pureMinmax i ≤ (1 - θ) * v i :=
      mul_le_mul_of_nonneg_left (hvm i) (by linarith)
    have h₃ := mul_le_mul_of_nonneg_left h₁ hθ₀.le
    have h₄ : θ * g / n = θ * (g / n) := mul_div_assoc _ _ _
    simp only [v', Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith [hd i]
  obtain ⟨σ, hσ, hpay⟩ := exists_equilibrium_of_rewards (T := T) hM hβ hp hdv (g := g / 2)
    (fun i => by nlinarith [hnd i, hsum i]) (fun i => hy i M (hM i)) (hbound hv') hc
    ((le_max_left _ _).trans hT)
  refine ⟨σ, hσ, fun i => ?_⟩
  have hT₀ : (T₁ : ℝ) + 1 ≤ T := by exact_mod_cast (le_max_right _ _).trans hT
  have hTpos : (0 : ℝ) < T := by linarith [Nat.cast_nonneg (α := ℝ) T₁]
  have h₁ : |(S.finitelyRepeated T).payoff σ i - v' i| < ε / 2 := by
    rw [payoff_eq, div_sub' hTpos.ne', abs_div, abs_of_pos hTpos, div_lt_iff₀ hTpos]
    refine (hpay i).trans_lt (hT₁.trans_le ?_)
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h₂ : |v' i - v i| ≤ ε / 2 := by
    have : v' i - v i = θ * (a i - v i) := by
      simp only [v', Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [this, abs_mul, abs_of_pos hθ₀]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hθ₀.le) hθ₂
    exact (abs_sub _ _).trans (by linarith [hbound hav i, hbound hv i])
  calc |(S.finitelyRepeated T).payoff σ i - v i|
      ≤ |(S.finitelyRepeated T).payoff σ i - v' i| + |v' i - v i| := abs_sub_le _ _ _
    _ < ε := by linarith

end

end GameTheoryLib.FinitelyRepeated
