module

public import GameTheoryLib.Repeated.Finite.SubgamePerfect

import GameTheoryLib.Repeated.Finite.FolkTheorem
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Lattice
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The folk theorem with credible threats

For each player, let the stage game have a good and a bad equilibrium. The players follow a path
that ends with good equilibria for all of them in turn. If somebody deviates alone, then the bad
equilibrium of this player is played in all remaining rounds. This threat is credible, because an
equilibrium of the stage game is played in every later round (`exists_isSubgamePerfectFor_path`).

So if the game is repeated often enough, then every feasible payoff vector that gives everybody at
least the payoff in the bad equilibrium is almost a payoff of a subgame-perfect plan
(`folk_subgamePerfect`).
-/

namespace GameTheoryLib.FinitelyRepeated

public section

open StrategicGame

variable {N : Type*} [DecidableEq N] {S : StrategicGame N ℝ} {T : ℕ}

section Path

variable (x : ℕ → S.Profile) (C : ℕ)

open Classical in
/-- The first player who left the path `x` alone before round `C`. -/
private noncomputable def culprit : ∀ t : ℕ, (Fin t → S.Profile) → Option N
  | 0, _ => none
  | t + 1, h => match culprit t fun k => h k.castSucc with
    | some j => some j
    | none => if H : ∃ j, t < C ∧ h (Fin.last t) ≠ x t ∧ ∃ b, h (Fin.last t) = deviate (x t) j b
      then some H.choose else none

variable {x C}

private theorem culprit_of_some {t : ℕ} {h : Fin (t + 1) → S.Profile} {j : N}
    (hj : culprit x C t (fun k => h k.castSucc) = some j) : culprit x C (t + 1) h = some j := by
  simp only [culprit, hj]

private theorem culprit_of_not {t : ℕ} {h : Fin (t + 1) → S.Profile}
    (hn : culprit x C t (fun k => h k.castSucc) = none) (ht : t < C → h (Fin.last t) = x t) :
    culprit x C (t + 1) h = none := by
  simp only [culprit, hn]
  exact dite_eq_right fun ⟨_, hlt, hne, _⟩ => hne (ht hlt)

private theorem culprit_of_deviate {t : ℕ} {h : Fin (t + 1) → S.Profile} {i : N}
    (hn : culprit x C t (fun k => h k.castSucc) = none) (ht : t < C) (hne : h (Fin.last t) ≠ x t)
    {b : S.strategy i} (hb : h (Fin.last t) = deviate (x t) i b) :
    culprit x C (t + 1) h = some i := by
  have H : ∃ j, t < C ∧ h (Fin.last t) ≠ x t ∧ ∃ b, h (Fin.last t) = deviate (x t) j b :=
    ⟨i, ht, hne, b, hb⟩
  simp only [culprit, hn, H, ↓reduceDIte]
  obtain ⟨-, -, b', hb'⟩ := H.choose_spec
  refine congrArg some ?_
  by_contra hij
  apply hne
  rw [hb]
  funext j
  by_cases hj : j = i
  · subst hj
    exact (congrFun hb j).symm.trans ((congrFun hb' j).trans (deviate_of_ne _ _ (Ne.symm hij)))
  · exact deviate_of_ne _ _ hj

private theorem culprit_path (t : ℕ) : culprit x C t (fun k => x k) = none := by
  induction t with
  | zero => rfl
  | succ t ih => exact culprit_of_not (h := fun k => x k) ih fun _ => rfl

/-- **Paths with credible threats.** From round `C` on, let the path `x` consist of equilibria of
the stage game. For each player `j`, let `w j` be an equilibrium of the stage game. Before round
`C`, let no player `i` gain by one deviation if `w i` is played in all later rounds. Then some
subgame-perfect plan leads to `x`. -/
theorem exists_isSubgamePerfectFor_path {w : N → S.Profile}
    (hlate : ∀ t, C ≤ t → S.IsNashEquilibrium (x t)) (hw : ∀ j, S.IsNashEquilibrium (w j))
    (hearly : ∀ i, ∀ t < C, ∀ b, S.payoff (deviate (x t) i b) i +
      ((T : ℝ) - t - 1) * S.payoff (w i) i ≤ ∑ s ∈ Finset.Ico t T, S.payoff (x s) i) :
    ∃ σ, S.IsSubgamePerfectFor T σ ∧ ∀ t, S.play σ t = x t := by
  let σ : (S.finitelyRepeated T).Profile := fun i t h =>
    (culprit x C t h).elim (x t i) fun j => w j i
  have hσ₁ {t : ℕ} {h : Fin t → S.Profile} (hn : culprit x C t h = none) :
      (fun i => σ i t h) = x t := by
    funext i
    simp only [σ, hn, Option.elim]
  have hσ₂ {t : ℕ} {h : Fin t → S.Profile} {j : N} (hj : culprit x C t h = some j) :
      (fun i => σ i t h) = w j := by
    funext i
    simp only [σ, hj, Option.elim]
  let W (t : ℕ) (h : Fin t → S.Profile) (i : N) : ℝ :=
    (culprit x C t h).elim (∑ s ∈ Finset.Ico t T, S.payoff (x s) i)
      fun j => ((T - t : ℕ) : ℝ) * S.payoff (w j) i
  have hW₁ {t : ℕ} {h : Fin t → S.Profile} (hn : culprit x C t h = none) (i : N) :
      W t h i = ∑ s ∈ Finset.Ico t T, S.payoff (x s) i := by
    simp only [W, hn, Option.elim]
  have hW₂ {t : ℕ} {h : Fin t → S.Profile} {j : N} (hj : culprit x C t h = some j) (i : N) :
      W t h i = ((T - t : ℕ) : ℝ) * S.payoff (w j) i := by
    simp only [W, hj, Option.elim]
  have hcast {t : ℕ} (ht : t < T) : ((T - t : ℕ) : ℝ) = 1 + (T - (t + 1) : ℕ) := by
    rw [show T - t = 1 + (T - (t + 1)) by omega]
    push_cast
    rfl
  refine ⟨σ, isSubgamePerfectFor_of_value W (fun t ht h i => ?_) (fun t ht h i hh => ?_)
    fun t ht h i b hh => ?_, fun t => ?_⟩
  · cases hc : culprit x C t h with
    | none => rw [hW₁ hc, Finset.Ico_eq_empty (by omega), Finset.sum_empty]
    | some j => rw [hW₂ hc, Nat.sub_eq_zero_of_le ht, Nat.cast_zero, zero_mul]
  · cases hc : culprit x C t fun k => h k.castSucc with
    | none =>
      rw [hσ₁ hc] at hh
      rw [hW₁ hc, hW₁ (culprit_of_not hc fun _ => hh), hh, Finset.sum_eq_sum_Ico_succ_bot ht]
    | some j =>
      rw [hσ₂ hc] at hh
      rw [hW₂ hc, hW₂ (culprit_of_some hc), hh, hcast ht]
      ring
  · cases hc : culprit x C t fun k => h k.castSucc with
    | none =>
      rw [hσ₁ hc] at hh
      rw [hW₁ hc]
      by_cases hx : t < C ∧ h (Fin.last t) ≠ x t
      · rw [hW₂ (culprit_of_deviate hc hx.1 hx.2 hh), hh]
        refine le_trans (le_of_eq ?_) (hearly i t hx.1 b)
        rw [Nat.cast_sub ht]
        push_cast
        ring
      · rw [hW₁ (culprit_of_not hc fun htC => by_contra fun hne => hx ⟨htC, hne⟩),
          Finset.sum_eq_sum_Ico_succ_bot ht]
        refine add_le_add_left ?_ _
        by_cases htC : t < C
        · rw [not_ne_iff.1 fun hne => hx ⟨htC, hne⟩]
        · rw [hh]
          exact hlate t (not_lt.1 htC) i b
    | some j =>
      rw [hσ₂ hc] at hh
      rw [hW₂ hc, hW₂ (culprit_of_some hc), hh, hcast ht, add_mul, one_mul]
      exact add_le_add_left (hw j i b) _
  · induction t using Nat.strong_induction_on with
    | _ t ih =>
      rw [play_eq]
      have : (fun k : Fin t => S.play σ k) = fun k : Fin t => x k := funext fun k => ih k k.2
      rw [this]
      exact hσ₁ (culprit_path t)

end Path

/-- **The folk theorem with credible threats**, for pure actions. For each player `i`, let `w i` be
an equilibrium of the stage game that is worse for `i` than another equilibrium. If the game is
repeated often enough, then every feasible payoff vector that gives each player `i` at least the
payoff in `w i` is within `ε` of the payoffs of a subgame-perfect plan. The necessary number of
rounds does not depend on the vector.

Compare Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), §3.2.3, for
the theorem of Benoît and Krishna, which has a different condition and the minmax values. -/
theorem folk_subgamePerfect [Finite N] (hb : ∀ i, S.BoundedPayoff i) {w : N → S.Profile}
    (hw : ∀ i, S.IsNashEquilibrium (w i))
    (hS : ∀ i, ∃ a, S.IsNashEquilibrium a ∧ S.payoff (w i) i < S.payoff a i) {ε : ℝ} (hε : 0 < ε) :
    ∃ T₀ : ℕ, ∀ T ≥ T₀, ∀ v ∈ S.feasiblePayoffs, (∀ i, S.payoff (w i) i ≤ v i) →
      ∃ σ, S.IsSubgamePerfectFor T σ ∧
        ∀ i, |(S.finitelyRepeated T).payoff σ i - v i| < ε := by
  let := Fintype.ofFinite N
  rcases isEmpty_or_nonempty N with hN | hN
  · exact ⟨0, fun T _ v _ _ => ⟨fun i => isEmptyElim i, fun _ _ _ i => isEmptyElim i,
      fun i => isEmptyElim i⟩⟩
  obtain ⟨M, hM₀, hM⟩ : ∃ M > 0, ∀ i a, |S.payoff a i| ≤ M := by
    choose m hm using hb
    refine ⟨1 + ∑ i, |m i|, by positivity, fun i a => ?_⟩
    have := Finset.single_le_sum (f := fun i => |m i|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)
    linarith [hm i a, le_abs_self (m i)]
  choose β hβ hgt using hS
  -- For each player, take the worst one of all these equilibria.
  obtain ⟨w', hw', hle, hmin⟩ : ∃ w' : N → S.Profile, (∀ i, S.IsNashEquilibrium (w' i)) ∧
      (∀ i, S.payoff (w' i) i ≤ S.payoff (w i) i) ∧
      ∀ i j, S.payoff (w' i) i ≤ S.payoff (β j) i := by
    let e : N ⊕ N → S.Profile := Sum.elim w β
    choose m hm using fun i => Finite.exists_min fun k : N ⊕ N => S.payoff (e k) i
    have he : ∀ k, S.IsNashEquilibrium (e k) := by
      rintro (j | j)
      exacts [hw j, hβ j]
    exact ⟨fun i => e (m i), fun i => he _, fun i => hm i (.inl i), fun i j => hm i (.inr j)⟩
  set n := (Fintype.card N : ℝ) with hn
  obtain ⟨g, hg₀, hg⟩ : ∃ g > 0, ∀ i, S.payoff (w' i) i + g ≤ S.payoff (β i) i := by
    obtain ⟨i, hi⟩ := Finite.exists_min fun i => S.payoff (β i) i - S.payoff (w' i) i
    exact ⟨_, sub_pos.2 ((hle i).trans_lt (hgt i)), fun j => by linarith [hi j]⟩
  have hsum (i : N) : n * S.payoff (w' i) i + g ≤ ∑ j, S.payoff (β j) i := by
    have h₁ (j : N) : S.payoff (w' i) i + (if j = i then g else 0) ≤ S.payoff (β j) i := by
      split_ifs with h
      · subst h
        exact hg j
      · rw [add_zero]
        exact hmin i j
    have h₂ := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => h₁ j
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h₂
    simpa using h₂
  set D := (n + 1) ^ 2 * M with hD
  obtain ⟨c, hc⟩ := exists_nat_ge ((2 * M + 2 * D) / g)
  rw [div_le_iff₀ hg₀] at hc
  set L := c * Fintype.card N
  obtain ⟨T₁, hT₁⟩ := exists_nat_gt ((D + L * (2 * M)) / ε)
  rw [div_lt_iff₀ hε] at hT₁
  refine ⟨max L (T₁ + 1), fun T hT v hv hwv => ?_⟩
  have hbound (i : N) : |v i| ≤ M := by
    have : S.feasiblePayoffs ⊆ {u | u i ∈ Set.Icc (-M) M} := by
      refine convexHull_min ?_
        ((convex_Icc (-M) M).linear_preimage (LinearMap.proj (R := ℝ) (φ := fun _ : N => ℝ) i))
      rintro _ ⟨b, rfl⟩
      exact abs_le.1 (hM i b)
    exact abs_le.2 (this hv)
  obtain ⟨y, hy⟩ := exists_path hv
  obtain ⟨x, C, -, hlate, hearly, hpay⟩ := exists_rewarded_path (T := T) hM hβ
    (d := fun i => S.payoff (w' i) i) (fun i => (abs_le.1 (hM i _)).1)
    (fun i => (hle i).trans (hwv i)) hsum (fun i => hy i M (hM i)) hbound hc
    ((le_max_left _ _).trans hT)
  obtain ⟨σ, hσ, hplay⟩ := exists_isSubgamePerfectFor_path hlate hw' hearly
  refine ⟨σ, hσ, fun i => ?_⟩
  have hT₀ : (T₁ : ℝ) + 1 ≤ T := by exact_mod_cast (le_max_right _ _).trans hT
  have hTpos : (0 : ℝ) < T := by linarith [Nat.cast_nonneg (α := ℝ) T₁]
  rw [payoff_eq, div_sub' hTpos.ne', abs_div, abs_of_pos hTpos, div_lt_iff₀ hTpos]
  simp only [hplay]
  refine (hpay i).trans_lt (hT₁.trans_le ?_)
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (by linarith) hε.le

end

end GameTheoryLib.FinitelyRepeated
