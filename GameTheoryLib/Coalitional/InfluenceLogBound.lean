module

public import GameTheoryLib.Coalitional.Influence
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import GameTheoryLib.Coalitional.InfluenceBound
import GameTheoryLib.MathlibExtras.CubeVariance
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Some player has an influence of the order `log n / n`

Let `p` be the probability that a random vote of `n` players gives the answer yes. The bound of
Hart shows for `p = 1 / 2` that some player has at least the influence `1 / n`. Kahn, Kalai and
Linial proved that there is always a player with more influence, namely at least
`c * log n / n`. So it is not possible to give each player only the influence `1 / n`.

- `sq_le_card_mul_sum_influence_sq`: a bound for the sum of the squares of all influences.
- `exists_log_div_le_influence`: some player has at least the influence
  `2 / 3 * (p * (1 - p)) * log n / n`.
- `exists_le_card_reachable`: a small group can make the answer yes almost certain. A group of `k`
  players can reduce the probability of no by the factor `exp (-(p * k * log n / (3 * n)))`.
- `exists_le_influence`: a small group can have an influence close to one. If `p` is fixed, then it
  is enough that the size of the group is large compared with `n / log n`.

Reference: Linial, *Game-Theoretic Aspects of Computing*, in *Handbook of Game Theory* 2 (1994),
ch. 38, §4.1, Theorems 4.1 and 4.2 and Corollary 4.1, pages 1375 and 1376 (Kahn, Kalai and Linial
1988). The source sketches a proof with Fourier analysis and does not give the constants. The proof
here uses a logarithmic Sobolev inequality instead; see `MathlibExtras.CubeVariance`.
-/

namespace GameTheoryLib.Coalitional

public section

open Finset MathlibExtras
open scoped symmDiff

variable {N : Type*} [Fintype N] [DecidableEq N]

/-- The answer of the rule as a number: one for yes and zero for no. -/
private def answer (W : Finset (Finset N)) (S : Finset N) : ℝ := if S ∈ W then 1 else 0

private theorem cubeMean_answer (W : Finset (Finset N)) :
    cubeMean (answer W) = #W / 2 ^ Fintype.card N := by
  simp [cubeMean, answer]

omit [Fintype N] in
private theorem mem_iff_symmDiff (W : Finset (Finset N)) (i : N) (S : Finset N) :
    (S.erase i ∈ W ↔ insert i S ∈ W) ↔ (S ∈ W ↔ S ∆ {i} ∈ W) := by
  by_cases hi : i ∈ S
  · have h : S ∆ {i} = S.erase i := by
      ext k
      by_cases hk : k = i <;> simp [hk, hi, mem_symmDiff]
    rw [h, insert_eq_of_mem hi]
    exact iff_comm
  · have h : S ∆ {i} = insert i S := by
      ext k
      by_cases hk : k = i <;> simp [hk, hi, mem_symmDiff]
    rw [h, erase_eq_of_notMem hi]

/-- The influence of a player is the mean size of the change that this player causes. -/
private theorem cubeMean_abs_diff (W : Finset (Finset N)) (i : N) :
    cubeMean (fun S => |cubeDiff i (answer W) S|) = influence W {i} := by
  rw [influence_singleton, cubeMean, card_filter, Nat.cast_sum]
  congr 1
  refine sum_congr rfl fun S _ => ?_
  simp only [mem_iff_symmDiff]
  by_cases h₁ : S ∈ W <;> by_cases h₂ : S ∆ {i} ∈ W <;> simp [cubeDiff, answer, h₁, h₂]

private theorem cubeMean_sq_diff (W : Finset (Finset N)) (i : N) :
    cubeMean (fun S => cubeDiff i (answer W) S ^ 2) = influence W {i} := by
  rw [← cubeMean_abs_diff]
  refine congrArg cubeMean (funext fun S => ?_)
  by_cases h₁ : S ∈ W <;> by_cases h₂ : S ∆ {i} ∈ W <;> simp [cubeDiff, answer, h₁, h₂]

private theorem cubeVariance_answer (W : Finset (Finset N)) {p : ℝ}
    (hp : p = #W / 2 ^ Fintype.card N) : cubeVariance (answer W) = p * (1 - p) := by
  have h : (fun S => answer W S ^ 2) = answer W := by
    funext S
    by_cases h : S ∈ W <;> simp [answer, h]
  rw [cubeVariance, h, cubeMean_answer, ← hp]
  ring

omit [DecidableEq N] in
private theorem prob_mem_Icc (W : Finset (Finset N)) {p : ℝ} (hp : p = #W / 2 ^ Fintype.card N) :
    0 ≤ p ∧ p ≤ 1 := by
  have h : (#W : ℝ) ≤ 2 ^ Fintype.card N := by
    have := card_le_univ W
    rw [Fintype.card_finset] at this
    exact_mod_cast this
  rw [hp]
  exact ⟨by positivity, (div_le_one (by positivity)).2 h⟩

/-- **The theorem of Kahn, Kalai and Linial for the sum of the squares.** Let `p` be the
probability that a random vote of `n` players gives the answer yes. Then the sum of the squares of
all influences is at least `(2 / 3 * (p * (1 - p)) * log n) ^ 2 / n`. Here both
sides are multiplied by `n`.

Reference: Linial, *Game-Theoretic Aspects of Computing* (1994), Theorem 4.2. -/
theorem sq_le_card_mul_sum_influence_sq (W : Finset (Finset N)) {p : ℝ}
    (hp : p = #W / 2 ^ Fintype.card N) :
    (2 / 3 * (p * (1 - p)) * Real.log (Fintype.card N)) ^ 2 ≤
      Fintype.card N * ∑ i, influence W {i} ^ 2 := by
  obtain ⟨hp₀, hp₁⟩ := prob_mem_Icc W hp
  set L := Real.log (Fintype.card N)
  set Q := ∑ i, influence W {i} ^ 2
  have hL : 0 ≤ L := Real.log_natCast_nonneg _
  have hQ : 0 ≤ Q := sum_nonneg fun i _ => sq_nonneg _
  by_contra! h
  have hv : 0 < p * (1 - p) := by
    refine (mul_nonneg hp₀ (sub_nonneg.2 hp₁)).lt_of_ne fun h₀ => ?_
    rw [← h₀, mul_zero, zero_mul, zero_pow two_ne_zero] at h
    exact absurd h (not_lt.2 (by positivity))
  have hp₀ : 0 < p := hp₀.lt_of_ne fun h₀ => by simp [← h₀] at hv
  have hp₁ : p < 1 := hp₁.lt_of_ne fun h₀ => by simp [h₀] at hv
  -- There is some influence, by the bound of Hart.
  have hsum : 0 < ∑ i, influence W {i} := (mul_pos (by positivity) (Real.logb_pos one_lt_two
    ((one_lt_div hp₀).2 hp₁))).trans_le (le_sum_influence W hp)
  have hcs : (∑ i, influence W {i}) ^ 2 ≤ Fintype.card N * Q := by
    simpa [card_univ] using sq_sum_le_card_mul_sum_sq (s := univ) (f := fun i => influence W {i})
  have hn : (0 : ℝ) < Fintype.card N := by
    refine (Nat.cast_nonneg _).lt_of_ne fun h₀ => ?_
    rw [← h₀, zero_mul] at hcs
    exact absurd hcs (not_le.2 (by positivity))
  have hQ : 0 < Q := by
    refine hQ.lt_of_ne fun h₀ => ?_
    rw [← h₀, mul_zero] at hcs
    exact absurd hcs (not_le.2 (by positivity))
  have hlt : ∑ i, influence W {i} < 2 / 3 * (p * (1 - p)) * L :=
    lt_of_pow_lt_pow_left₀ 2 (by positivity) (hcs.trans_lt h)
  have hmain := cubeVariance_mul_log_le (answer W)
  simp only [cubeMean_abs_diff, cubeMean_sq_diff, cubeVariance_answer W hp, div_pow, ← sum_div]
    at hmain
  -- Compare with the sixth root of `n`.
  set t := Real.exp (L / 6)
  have ht : 0 < t := Real.exp_pos _
  have hLt : L ≤ 6 * t := by linarith [Real.add_one_le_exp (L / 6)]
  have hnt : (Fintype.card N : ℝ) = t ^ 6 := by
    rw [← Real.exp_nat_mul, ← Real.exp_log hn]
    congr 1
    push_cast
    ring
  have h₁ : t ^ 4 ≤ p * (1 - p) / (Q / 2 ^ 2) := by
    rw [le_div_iff₀ (by positivity)]
    have h₂ : L ^ 2 ≤ (6 * t) ^ 2 := by gcongr
    have h₃ : t ^ 6 * Q ≤ 4 * (p * (1 - p)) * t ^ 2 := by
      rw [← hnt]
      have h₄ : p * (1 - p) ≤ 1 / 4 := by nlinarith [sq_nonneg (p - 1 / 2)]
      calc Fintype.card N * Q ≤ (2 / 3 * (p * (1 - p)) * L) ^ 2 := h.le
        _ = 4 / 9 * (p * (1 - p)) ^ 2 * L ^ 2 := by ring
        _ ≤ 4 / 9 * (p * (1 - p)) ^ 2 * (6 * t) ^ 2 := by gcongr
        _ = 16 * (p * (1 - p)) * t ^ 2 * (p * (1 - p)) := by ring
        _ ≤ 16 * (p * (1 - p)) * t ^ 2 * (1 / 4) := by gcongr
        _ = 4 * (p * (1 - p)) * t ^ 2 := by ring
    have h₄ : t ^ 4 * Q ≤ 4 * (p * (1 - p)) := by
      refine le_of_mul_le_mul_right ?_ (show 0 < t ^ 2 by positivity)
      linarith
    linarith
  have h₂ : 2 / 3 * L ≤ Real.log (p * (1 - p) / (Q / 2 ^ 2)) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    refine le_trans (le_of_eq ?_) h₁
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  linarith [mul_le_mul_of_nonneg_left h₂ hv.le]

/-- **The theorem of Kahn, Kalai and Linial.** Let `p` be the probability that a random vote of `n`
players gives the answer yes. Then some player has at least the influence
`2 / 3 * (p * (1 - p)) * log n / n`. For `p = 1 / 2`, this is `log n / (6 * n)`.

Reference: Linial, *Game-Theoretic Aspects of Computing* (1994), Theorem 4.1. -/
theorem exists_log_div_le_influence [Nonempty N] (W : Finset (Finset N)) {p : ℝ}
    (hp : p = #W / 2 ^ Fintype.card N) :
    ∃ i, 2 / 3 * (p * (1 - p)) * Real.log (Fintype.card N) / Fintype.card N ≤ influence W {i} := by
  by_contra! h
  have hn : (0 : ℝ) < Fintype.card N := by exact_mod_cast Fintype.card_pos
  have h₁ := sum_lt_sum_of_nonempty univ_nonempty fun i (_ : i ∈ (univ : Finset N)) =>
    pow_lt_pow_left₀ (h i) (influence_nonneg _ _) two_ne_zero
  rw [sum_const, card_univ, nsmul_eq_mul] at h₁
  have h₂ := (sq_le_card_mul_sum_influence_sq W hp).trans_lt (mul_lt_mul_of_pos_left h₁ hn)
  rw [div_pow] at h₂
  field_simp at h₂
  exact lt_irrefl _ h₂

/-! ### Small groups with a large influence -/

private theorem mem_reachable {W : Finset (Finset N)} {S T : Finset N} :
    S ∈ reachable W T ↔ ∃ R ∈ W, R \ T = S \ T := by
  simp [reachable]

private theorem subset_reachable (W : Finset (Finset N)) (T : Finset N) : W ⊆ reachable W T :=
  fun S hS => mem_reachable.2 ⟨S, hS, rfl⟩

private theorem reachable_mono (W : Finset (Finset N)) {T T' : Finset N} (h : T ⊆ T') :
    reachable W T ⊆ reachable W T' := fun S hS => by
  obtain ⟨R, hR, hRS⟩ := mem_reachable.1 hS
  refine mem_reachable.2 ⟨R, hR, ?_⟩
  rw [← union_eq_right.2 h, ← sdiff_sdiff_left, ← sdiff_sdiff_left, hRS]

private theorem reachable_reachable_subset (W : Finset (Finset N)) (T : Finset N) (i : N) :
    reachable (reachable W T) {i} ⊆ reachable W (insert i T) := fun S hS => by
  obtain ⟨R, hR, hRS⟩ := mem_reachable.1 hS
  obtain ⟨R', hR', hRR'⟩ := mem_reachable.1 hR
  refine mem_reachable.2 ⟨R', hR', ?_⟩
  rw [insert_eq, union_comm, ← sdiff_sdiff_left, hRR', sdiff_sdiff_comm, hRS, sdiff_sdiff_comm,
    sdiff_sdiff_left]

private theorem symmDiff_mem_reachable {W : Finset (Finset N)} {S : Finset N} {i : N}
    (h : S ∆ {i} ∈ W) : S ∈ reachable W {i} := by
  refine mem_reachable.2 ⟨_, h, ?_⟩
  ext k
  by_cases hk : k = i
  · simp [hk]
  · simp only [mem_sdiff, mem_symmDiff, mem_singleton, hk, not_false_eq_true, and_true, false_and,
      or_false]

/-- One player adds at least one half of the influence to the probability of yes. -/
private theorem add_influence_le (W : Finset (Finset N)) (i : N) :
    (#W : ℝ) / 2 ^ Fintype.card N + influence W {i} / 2 ≤
      #(reachable W {i}) / 2 ^ Fintype.card N := by
  have h₁ : ∑ S, (answer W S + answer W (S ∆ {i}) + |cubeDiff i (answer W) S|) ≤
      ∑ S, 2 * answer (reachable W {i}) S := by
    refine sum_le_sum fun S _ => ?_
    by_cases h₁ : S ∈ W
    · have h := subset_reachable W {i} h₁
      by_cases h₂ : S ∆ {i} ∈ W <;> norm_num [cubeDiff, answer, h₁, h₂, h]
    · by_cases h₂ : S ∆ {i} ∈ W
      · have h := symmDiff_mem_reachable h₂
        norm_num [cubeDiff, answer, h₁, h₂, h]
      · by_cases h : S ∈ reachable W {i} <;> norm_num [cubeDiff, answer, h₁, h₂, h]
  have h₂ := div_le_div_of_nonneg_right h₁ (show (0 : ℝ) ≤ 2 ^ Fintype.card N by positivity)
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, add_div, add_div, mul_div_assoc] at h₂
  have h₃ := cubeMean_symmDiff (answer W) i
  have h₄ := cubeMean_abs_diff W i
  have h₅ := cubeMean_answer (reachable W {i})
  have h₆ := cubeMean_answer W
  rw [cubeMean] at h₃ h₄ h₅ h₆
  rw [cubeMean] at h₃
  rw [h₃, h₆, h₄, h₅] at h₂
  linarith

/-- **A small group can make yes almost certain.** Let `p` be the probability that a random vote
of `n` players gives the answer yes. For each number `k`, there is a group with at most `k` players
such that the following holds. If the group votes last and wants yes, then the probability of no is
at most `(1 - p) * exp (-(p * k * log n / (3 * n)))`.

Reference: Linial, *Game-Theoretic Aspects of Computing* (1994), Corollary 4.1. -/
theorem exists_le_card_reachable (W : Finset (Finset N)) {p : ℝ}
    (hp : p = #W / 2 ^ Fintype.card N) (k : ℕ) : ∃ T : Finset N, #T ≤ k ∧
      1 - (1 - p) * Real.exp (-(p * k * Real.log (Fintype.card N) / (3 * Fintype.card N))) ≤
        #(reachable W T) / 2 ^ Fintype.card N := by
  obtain ⟨hp₀, hp₁⟩ := prob_mem_Icc W hp
  have hsub (T : Finset N) : p ≤ #(reachable W T) / 2 ^ Fintype.card N := by
    rw [hp]
    gcongr
    exact subset_reachable W T
  rcases isEmpty_or_nonempty N with hN | hN
  · refine ⟨∅, by simp, ?_⟩
    simpa using hsub ∅
  set c := Real.log (Fintype.card N) / (3 * Fintype.card N) with hc
  have hc₀ : 0 ≤ c := div_nonneg (Real.log_natCast_nonneg _) (by positivity)
  have hform (k : ℕ) : p * k * Real.log (Fintype.card N) / (3 * Fintype.card N) = p * k * c :=
    mul_div_assoc _ _ _
  simp only [hform]
  induction k with
  | zero => exact ⟨∅, le_rfl, by simpa using hsub ∅⟩
  | succ k ih =>
    obtain ⟨T, hT, hle⟩ := ih
    set q := (#(reachable W T) : ℝ) / 2 ^ Fintype.card N with hq
    obtain ⟨-, hq₁⟩ := prob_mem_Icc _ hq
    obtain ⟨i, hi⟩ := exists_log_div_le_influence (reachable W T) hq
    refine ⟨insert i T, (card_insert_le _ _).trans (by omega), ?_⟩
    have h₁ : (#(reachable (reachable W T) {i}) : ℝ) / 2 ^ Fintype.card N ≤
        #(reachable W (insert i T)) / 2 ^ Fintype.card N := by
      gcongr
      exact reachable_reachable_subset W T i
    refine le_trans ?_ ((add_influence_le (reachable W T) i).trans h₁)
    rw [← hq]
    have h₂ : 2 / 3 * (q * (1 - q)) * Real.log (Fintype.card N) / Fintype.card N =
        2 * (q * (1 - q) * c) := by
      rw [hc]
      field_simp
    rw [h₂] at hi
    have h₃ : p * (1 - q) * c ≤ q * (1 - q) * c := by
      have := sub_nonneg.2 hq₁
      gcongr
      exact hsub T
    have h₄ : (1 - q) * (1 - p * c) ≤ (1 - q) * Real.exp (-(p * c)) :=
      mul_le_mul_of_nonneg_left (Real.one_sub_le_exp_neg _) (sub_nonneg.2 hq₁)
    have h₅ : (1 - q) * Real.exp (-(p * c)) ≤
        (1 - p) * Real.exp (-(p * k * c)) * Real.exp (-(p * c)) :=
      mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
    rw [mul_assoc, ← Real.exp_add] at h₅
    have h₆ : -(p * k * c) + -(p * c) = -(p * (k + 1 : ℕ) * c) := by
      push_cast
      ring
    rw [h₆] at h₅
    linarith

/-- **A small group can have almost all influence.** Let `p` be the probability that a random vote
of `n` players gives the answer yes. For each number `k`, there is a group with at most `2 * k`
players whose influence is close to one if `k` is large compared with `n / log n`.

Reference: Linial, *Game-Theoretic Aspects of Computing* (1994), Corollary 4.1. -/
theorem exists_le_influence (W : Finset (Finset N)) {p : ℝ} (hp : p = #W / 2 ^ Fintype.card N)
    (k : ℕ) : ∃ T : Finset N, #T ≤ 2 * k ∧
      1 - (1 - p) * Real.exp (-(p * k * Real.log (Fintype.card N) / (3 * Fintype.card N))) -
        p * Real.exp (-((1 - p) * k * Real.log (Fintype.card N) / (3 * Fintype.card N))) ≤
          influence W T := by
  have hp' : 1 - p = #Wᶜ / 2 ^ Fintype.card N := by
    have h : (#W : ℝ) + #Wᶜ = 2 ^ Fintype.card N := by
      have := card_add_card_compl W
      rw [Fintype.card_finset] at this
      exact_mod_cast this
    rw [hp, eq_div_iff (by positivity), sub_mul, div_mul_cancel₀ _ (by positivity)]
    linarith
  obtain ⟨T₁, hT₁, h₁⟩ := exists_le_card_reachable W hp k
  obtain ⟨T₂, hT₂, h₂⟩ := exists_le_card_reachable Wᶜ hp' k
  refine ⟨T₁ ∪ T₂, (card_union_le _ _).trans (by omega), ?_⟩
  have h₃ : (#(reachable W T₁) : ℝ) / 2 ^ Fintype.card N ≤
      #(reachable W (T₁ ∪ T₂)) / 2 ^ Fintype.card N := by
    gcongr
    exact reachable_mono W subset_union_left
  have h₄ : (#(reachable Wᶜ T₂) : ℝ) / 2 ^ Fintype.card N ≤
      #(reachable Wᶜ (T₁ ∪ T₂)) / 2 ^ Fintype.card N := by
    gcongr
    exact reachable_mono Wᶜ subset_union_right
  rw [influence_eq_add, influenceToNo, influenceToYes, influenceToYes, sub_div, sub_div, ← hp,
    ← hp']
  rw [sub_sub_cancel] at h₂
  linarith

end

end GameTheoryLib.Coalitional
