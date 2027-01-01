module

public import GameTheoryLib.NormalForm.ExpectedUtility

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Social utility

A planner compares lotteries over social situations, and wants to respect the interests of all
players. By a theorem of Harsanyi, there is only one way to do this if the preferences of the
players and of the planner all satisfy the conditions of von Neumann and Morgenstern: the planner
maximizes the sum of the utilities of the players, in some units
(`respectsPreferences_iff_exists_sum`).

So it is not possible, for example, to prefer a fair coin to two bad outcomes that are equally good
for the planner, if the players do not gain from the coin.

Reference: Harsanyi, *Game and Decision Theoretic Models in Ethics*, in: *Handbook of Game Theory*
1 (1992), ch. 19, §4.
-/

namespace GameTheoryLib

public section

open Finset

variable {E N : Type*} [AddCommGroup E] [Module ℝ E] {C : Set E}

/-- The preference `S` of a planner respects the preferences `R i` of the players: if `p` is at
least as good as `q` for all of them, then it is at least as good for the planner. If it is also
better for some player, then it is better for the planner.

Reference: Harsanyi, *Game and Decision Theoretic Models in Ethics* (1992), Axiom 4. -/
@[expose] def RespectsPreferences (C : Set E) (R : N → E → E → Prop) (S : E → E → Prop) : Prop :=
  ∀ p ∈ C, ∀ q ∈ C, (∀ i, R i p q) → S p q ∧ ((∃ i, ¬ R i q p) → ¬ S q p)

variable [Fintype N] {U : N → E → ℝ} {W : E → ℝ}

private theorem isCompact_lotteries {O : Type*} [Fintype O] : IsCompact (lotteries O) := by
  refine (isCompact_univ_pi fun _ => isCompact_Icc (a := (0 : ℝ)) (b := 1)).of_isClosed_subset
    ?_ fun p hp o _ => ⟨hp.1 o, hp.2 ▸ single_le_sum (fun o _ => hp.1 o) (mem_univ o)⟩
  rw [lotteries, Set.ofPred_and, Set.ofPred_forall]
  exact (isClosed_iInter fun o => isClosed_le continuous_const (continuous_apply o)).inter
    (isClosed_eq (continuous_finsetSum _ fun o _ => continuous_apply o) continuous_const)

/-- The gains of the players and the loss of the planner, if `p` replaces `q`. -/
private def change (U : N → E → ℝ) (W : E → ℝ) (p q : E) : Option N → ℝ
  | none => W q - W p
  | some i => U i p - U i q

/-- Some weights give zero for all changes, and positive values on a compact convex set `K` that
contains no change, for all units. -/
private theorem exists_weights (hC : Convex ℝ C) (hU : ∀ i, IsLinearUtility C (U i))
    (hW : IsLinearUtility C W) {K : Set (Option N → ℝ)} (hK : Convex ℝ K) (hK' : IsCompact K)
    (hdisj : ∀ p ∈ C, ∀ q ∈ C, ∀ c : ℝ, 0 ≤ c → c • change U W p q ∉ K) (hne : C.Nonempty) :
    ∃ a : Option N → ℝ, (∀ p ∈ C, ∀ q ∈ C, ∑ o, a o * change U W p q o = 0) ∧
      ∀ k ∈ K, 0 < ∑ o, a o * k o := by
  classical
  obtain ⟨p₀, hp₀⟩ := hne
  -- The multiples of the changes are a linear space.
  let L : Submodule ℝ (Option N → ℝ) :=
    { carrier := {x | ∃ c : ℝ, 0 ≤ c ∧ ∃ p ∈ C, ∃ q ∈ C, x = c • change U W p q}
      zero_mem' := ⟨0, le_rfl, p₀, hp₀, p₀, hp₀, by simp⟩
      add_mem' := by
        rintro _ _ ⟨c, hc, p, hp, q, hq, rfl⟩ ⟨d, hd, p', hp', q', hq', rfl⟩
        rcases (add_nonneg hc hd).eq_or_lt with h₀ | hpos
        · have h₁ : c = 0 := by linarith
          have h₂ : d = 0 := by linarith
          exact ⟨0, le_rfl, p₀, hp₀, p₀, hp₀, by simp [h₁, h₂]⟩
        have ht₀ : 0 ≤ c / (c + d) := by positivity
        have ht₁ : c / (c + d) ≤ 1 := (div_le_one hpos).2 (by linarith)
        have hmem {x y : E} (hx : x ∈ C) (hy : y ∈ C) :
            (c / (c + d)) • x + (1 - c / (c + d)) • y ∈ C :=
          hC hx hy ht₀ (sub_nonneg.2 ht₁) (by ring)
        refine ⟨c + d, hpos.le, _, hmem hp hp', _, hmem hq hq', ?_⟩
        ext o
        cases o with
        | none =>
          simp only [change, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            hW p hp p' hp' _ ht₀ ht₁, hW q hq q' hq' _ ht₀ ht₁]
          field_simp
          ring
        | some i =>
          simp only [change, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            hU i p hp p' hp' _ ht₀ ht₁, hU i q hq q' hq' _ ht₀ ht₁]
          field_simp
          ring
      smul_mem' := by
        rintro r _ ⟨c, hc, p, hp, q, hq, rfl⟩
        rcases le_total 0 r with hr | hr
        · exact ⟨r * c, mul_nonneg hr hc, p, hp, q, hq, smul_smul r c _⟩
        · refine ⟨-r * c, mul_nonneg (neg_nonneg.2 hr) hc, q, hq, p, hp, ?_⟩
          ext o
          cases o <;> simp only [change, Pi.smul_apply, smul_eq_mul] <;> ring }
  have hLK : Disjoint K (L : Set (Option N → ℝ)) := by
    rw [Set.disjoint_left]
    rintro _ hx ⟨c, hc, p, hp, q, hq, rfl⟩
    exact hdisj p hp q hq c hc hx
  obtain ⟨f, r, s, hfK, hrs, hfL⟩ :=
    geometric_hahn_banach_compact_closed hK hK' L.convex L.isClosed_of_finiteDimensional hLK
  have hs : s < 0 := by simpa using hfL 0 L.zero_mem
  have hf₀ (x : Option N → ℝ) (hx : x ∈ L) : f x = 0 := by
    by_contra hne
    have h := hfL _ (L.smul_mem (s / f x) hx)
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hne] at h
    exact h.false
  have hf (x : Option N → ℝ) : ∑ o, -f (Pi.single o 1) * x o = -f x := by
    conv_rhs => rw [← Finset.univ_sum_single x, map_sum, ← Finset.sum_neg_distrib]
    refine sum_congr rfl fun o _ => ?_
    have h : (Pi.single o (x o) : Option N → ℝ) = x o • Pi.single o 1 := by
      rw [← Pi.single_smul, smul_eq_mul, mul_one]
    rw [h, map_smul, smul_eq_mul]
    ring
  refine ⟨fun o => -f (Pi.single o 1), fun p hp q hq => ?_, fun k hk => ?_⟩
  · rw [hf, hf₀ _ ⟨1, zero_le_one, p, hp, q, hq, (one_smul ℝ _).symm⟩, neg_zero]
  · rw [hf]
    linarith [hfK k hk]

omit [AddCommGroup E] [Module ℝ E] in
private theorem exists_eq_sum_of_weights {a : Option N → ℝ} (h₀ : 0 < a none)
    (ha : ∀ p ∈ C, ∀ q ∈ C, ∑ o, a o * change U W p q o = 0) :
    ∃ b : ℝ, ∀ p ∈ C, W p = ∑ i, a (some i) / a none * U i p + b := by
  rcases C.eq_empty_or_nonempty with rfl | ⟨q, hq⟩
  · exact ⟨0, fun p hp => absurd hp (Set.notMem_empty p)⟩
  refine ⟨W q - ∑ i, a (some i) / a none * U i q, fun p hp => ?_⟩
  have h := ha p hp q hq
  rw [Fintype.sum_option] at h
  simp only [change] at h
  have h₁ : ∑ i, a (some i) / a none * U i p - ∑ i, a (some i) / a none * U i q =
      (∑ i, a (some i) * (U i p - U i q)) / a none := by
    rw [← sum_sub_distrib, Finset.sum_div]
    exact sum_congr rfl fun i _ => by ring
  have h₂ : (∑ i, a (some i) * (U i p - U i q)) / a none = W p - W q := by
    rw [div_eq_iff h₀.ne']
    linarith
  linarith

/-- If the planner is indifferent whenever all players are, then the social utility is a weighted
sum of the utilities of the players. Some weights can be negative.

Reference: Harsanyi, *Game and Decision Theoretic Models in Ethics* (1992), §4, compare
Theorem 3. -/
theorem exists_eq_sum_of_indifferent (hC : Convex ℝ C) (hU : ∀ i, IsLinearUtility C (U i))
    (hW : IsLinearUtility C W)
    (h : ∀ p ∈ C, ∀ q ∈ C, (∀ i, U i p = U i q) → W p = W q) :
    ∃ (a : N → ℝ) (b : ℝ), ∀ p ∈ C, W p = ∑ i, a i * U i p + b := by
  classical
  rcases C.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, 0, fun p hp => absurd hp (Set.notMem_empty p)⟩
  have hdisj (p : E) (hp : p ∈ C) (q : E) (hq : q ∈ C) (c : ℝ) (_ : 0 ≤ c) :
      c • change U W p q ∉ ({Pi.single none 1} : Set (Option N → ℝ)) := by
    intro hc
    rw [Set.mem_singleton_iff] at hc
    have h₁ : c * (W q - W p) = 1 := by simpa [change] using congrFun hc none
    have hc₀ : c ≠ 0 := by
      rintro rfl
      simp at h₁
    have h₂ (i : N) : U i p = U i q := by
      have h₂ : c * (U i p - U i q) = 0 := by simpa [change] using congrFun hc (some i)
      exact sub_eq_zero.1 ((mul_eq_zero.1 h₂).resolve_left hc₀)
    rw [h p hp q hq h₂, sub_self, mul_zero] at h₁
    exact zero_ne_one h₁
  obtain ⟨a, ha, hpos⟩ := exists_weights hC hU hW (convex_singleton _) isCompact_singleton hdisj hne
  have h₀ : 0 < a none := by simpa [Pi.single_apply] using hpos _ rfl
  obtain ⟨b, hb⟩ := exists_eq_sum_of_weights h₀ ha
  exact ⟨_, b, hb⟩

/-- **Harsanyi's theorem** for utility functions. If the planner respects the interests of all
players, then the social utility is a weighted sum of their utilities with positive weights.

Reference: Harsanyi, *Game and Decision Theoretic Models in Ethics* (1992), Theorem 3. The source
also assumes that the utility functions are linearly independent. -/
theorem exists_eq_sum_of_respects (hC : Convex ℝ C) (hU : ∀ i, IsLinearUtility C (U i))
    (hW : IsLinearUtility C W)
    (h : ∀ p ∈ C, ∀ q ∈ C, (∀ i, U i q ≤ U i p) →
      W q ≤ W p ∧ ((∃ i, U i q < U i p) → W q < W p)) :
    ∃ (a : N → ℝ) (b : ℝ), (∀ i, 0 < a i) ∧ ∀ p ∈ C, W p = ∑ i, a i * U i p + b := by
  classical
  rcases C.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, 0, fun _ => one_pos, fun p hp => absurd hp (Set.notMem_empty p)⟩
  have hdisj (p : E) (hp : p ∈ C) (q : E) (hq : q ∈ C) (c : ℝ) (hc : 0 ≤ c) :
      c • change U W p q ∉ lotteries (Option N) := by
    intro hmem
    have hc₀ : 0 < c := hc.lt_of_ne fun h₀ => by
      have h₁ := hmem.2
      simp [← h₀] at h₁
    have hge (o : Option N) : 0 ≤ change U W p q o := by
      have h₁ := hmem.1 o
      rw [Pi.smul_apply, smul_eq_mul] at h₁
      exact nonneg_of_mul_nonneg_right h₁ hc₀
    obtain ⟨h₁, h₂⟩ := h p hp q hq fun i => sub_nonneg.1 (hge (some i))
    have h₃ : W p ≤ W q := sub_nonneg.1 (hge none)
    have h₄ (i : N) : U i p = U i q :=
      le_antisymm (not_lt.1 fun hlt => (h₂ ⟨i, hlt⟩).not_ge h₃) (sub_nonneg.1 (hge (some i)))
    have h₅ : change U W p q = 0 := by
      ext o
      cases o with
      | none => simp [change, h₁.antisymm h₃]
      | some i => simp [change, h₄ i]
    have h₆ := hmem.2
    simp [h₅] at h₆
  obtain ⟨a, ha, hpos⟩ :=
    exists_weights hC hU hW (convex_lotteries _) isCompact_lotteries hdisj hne
  have hpos (o : Option N) : 0 < a o := by
    simpa [Pi.single_apply] using hpos _ (single_mem_lotteries o)
  obtain ⟨b, hb⟩ := exists_eq_sum_of_weights (hpos none) ha
  exact ⟨_, b, fun i => div_pos (hpos _) (hpos none), hb⟩

/-- **Harsanyi's theorem.** Let the players and the planner have preferences that satisfy the
conditions of von Neumann and Morgenstern. The planner respects the preferences of the players if
and only if the sum of some utility functions of the players describes the preference of the
planner.

Reference: Harsanyi, *Game and Decision Theoretic Models in Ethics* (1992), Theorem 3. -/
theorem respectsPreferences_iff_exists_sum (hC : Convex ℝ C) {R : N → E → E → Prop}
    {S : E → E → Prop} (hR : ∀ i, IsLotteryPreference C (R i)) (hS : IsLotteryPreference C S) :
    RespectsPreferences C R S ↔ ∃ U : N → E → ℝ, (∀ i, IsLinearUtility C (U i)) ∧
      (∀ i, IsUtilityFor C (U i) (R i)) ∧ IsUtilityFor C (fun p => ∑ i, U i p) S := by
  constructor
  · intro h
    choose U hU hU' using fun i => (isLotteryPreference_iff hC).1 (hR i)
    obtain ⟨W, hW, hW'⟩ := (isLotteryPreference_iff hC).1 hS
    obtain ⟨a, b, ha, hab⟩ := exists_eq_sum_of_respects hC hU hW fun p hp q hq hle => by
      obtain ⟨h₁, h₂⟩ := h p hp q hq fun i => (hU' i p hp q hq).2 (hle i)
      refine ⟨(hW' p hp q hq).1 h₁, fun ⟨i, hi⟩ => ?_⟩
      rw [← not_le, ← hW' q hq p hp]
      exact h₂ ⟨i, by rw [hU' i q hq p hp, not_le]; exact hi⟩
    refine ⟨fun i p => a i * U i p, fun i => by simpa using (hU i).mul_add (a i) 0,
      fun i p hp q hq => ?_, fun p hp q hq => ?_⟩
    · rw [hU' i p hp q hq, mul_le_mul_iff_right₀ (ha i)]
    · rw [hW' p hp q hq, hab p hp, hab q hq, add_le_add_iff_right]
  · rintro ⟨U, -, hU, hsum⟩ p hp q hq h
    have hle (i : N) : U i q ≤ U i p := (hU i p hp q hq).1 (h i)
    refine ⟨(hsum p hp q hq).2 (sum_le_sum fun i _ => hle i), fun ⟨i, hi⟩ => ?_⟩
    rw [hU i q hq p hp, not_le] at hi
    rw [hsum q hq p hp, not_le]
    exact sum_lt_sum (fun i _ => hle i) ⟨i, mem_univ i, hi⟩

end

end GameTheoryLib
