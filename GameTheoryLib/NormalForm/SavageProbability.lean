module

public import GameTheoryLib.NormalForm.FineComparison
public import Mathlib.Analysis.SpecificLimits.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Savage's theorem: probabilities from comparisons

A person says which of two events is more likely. There are no numbers. When do the comparisons come
from probabilities? For finitely many states, this needs a condition on long lists of events. Savage
found simple conditions for the case in which the events can be split into small parts.

The comparisons are a weak order. Something is more likely than nothing, and nothing is never more
likely than an event. A common part of two events does not matter. And if `A` is more likely than
`B`, then there are finitely many events that cover all states, such that `A` is still more likely
than `B` together with any one of them (`IsFineComparison`).

Then there is exactly one probability that describes the comparisons (`existsUnique_probability`).
It is additive for two events, but maybe not for infinitely many events. Each event has parts of all
smaller probabilities. Conversely, comparisons from such a probability satisfy all conditions
(`isFineComparison_iff`).

For the proof, we use that each event has two halves that are equally likely
(`IsFineComparison.exists_half`). By repeated halving, there are `2 ^ n` parts of all states that
are equally likely. The probability of an event is measured with these parts.

Reference: Fishburn, *Utility and Subjective Probability*, in: *Handbook of Game Theory* 2 (1994),
ch. 39, §6, Theorem 6.1, after Savage (1954).
-/

namespace GameTheoryLib

public section

open Set

variable {S : Type*}

/-- A probability for all events that is additive for two events. It does not have to be additive
for infinitely many events. -/
structure IsAdditiveProbability (π : Set S → ℝ) : Prop where
  /-- Probabilities are not negative. -/
  nonneg : ∀ A, 0 ≤ π A
  /-- All states together have the probability one. -/
  univ : π univ = 1
  /-- The probability of two events that do not overlap is a sum. -/
  union : ∀ A B, Disjoint A B → π (A ∪ B) = π A + π B

namespace IsFineComparison

variable {P : Set S → Set S → Prop} {A B : Set S}

section Division

variable (h : IsFineComparison P)

include h

/-! ### Parts that are equally likely -/

/-- The first `k` parts. -/
def first (E : ℕ → Set S) (k : ℕ) : Set S := ⋃ i < k, E i

omit h in
private theorem first_succ (E : ℕ → Set S) (k : ℕ) : first E (k + 1) = first E k ∪ E k :=
  biUnion_lt_succ E k

omit h in
private theorem first_zero (E : ℕ → Set S) : first E 0 = ∅ := by simp [first]

omit h in
private theorem first_mono (E : ℕ → Set S) {k l : ℕ} (hkl : k ≤ l) : first E k ⊆ first E l :=
  iUnion₂_subset fun i hi => subset_iUnion₂_of_subset i (Nat.lt_of_lt_of_le hi hkl) Subset.rfl

omit h in
/-- In step `n`, the event `A` has the parts `E n i` with `i < 2 ^ n`. They are equally likely. In
the next step, each part is divided into two parts. -/
structure IsDivision (P : Set S → Set S → Prop) (A : Set S) (E : ℕ → ℕ → Set S) :
    Prop where
  /-- The parts do not overlap. -/
  disjoint : ∀ n, Pairwise (Function.onFun Disjoint (E n))
  /-- Two parts of the next step are one part of this step. -/
  double : ∀ n k, first (E (n + 1)) (2 * k) = first (E n) k
  /-- In step `0`, there is only one part. -/
  all : first (E 0) 1 = A
  /-- The parts are equally likely. -/
  le : ∀ n i j, i < 2 ^ n → j < 2 ^ n → ¬ P (E n i) (E n j)

/-- Halves of equally likely events are equally likely. -/
private theorem half_le {f : Set S → Set S} (hf : ∀ A, f A ⊆ A) (hle : ∀ A, ¬ P (f A) (A \ f A))
    (hge : ∀ A, ¬ P (A \ f A) (f A)) (hAB : ¬ P A B) : ¬ P (f A) (f B) := fun hlt => by
  have h₁ := h.union_lt hlt (h.le_trans (hge B) (h.le_trans (h.asymm hlt) (hle A)))
    disjoint_sdiff_right
  rw [union_sdiff_cancel (hf A), union_sdiff_cancel (hf B)] at h₁
  exact hAB h₁

private theorem exists_isDivision (A : Set S) : ∃ E, IsDivision P A E := by
  choose f hf hle hge using h.exists_half
  let E : ℕ → ℕ → Set S := fun n => Nat.rec (fun i => if i = 0 then A else ∅)
    (fun _ E i => if i % 2 = 0 then f (E (i / 2)) else E (i / 2) \ f (E (i / 2))) n
  have hE (n i) : E (n + 1) i =
    if i % 2 = 0 then f (E n (i / 2)) else E n (i / 2) \ f (E n (i / 2)) := rfl
  have hsub (n i) : E (n + 1) i ⊆ E n (i / 2) := by
    rw [hE]
    split_ifs
    exacts [hf _, sdiff_subset]
  refine ⟨E, fun n => ?_, fun n k => ?_, ?_, fun n => ?_⟩
  · induction n with
    | zero =>
      intro i j hij
      change Disjoint (if i = 0 then A else ∅) (if j = 0 then A else ∅)
      split_ifs with h₁ h₂
      · exact (hij (h₁.trans h₂.symm)).elim
      all_goals simp
    | succ n ih =>
      intro i j hij
      change Disjoint (E (n + 1) i) (E (n + 1) j)
      by_cases hd : i / 2 = j / 2
      · rw [hE, hE, hd]
        split_ifs with h₁ h₂ h₂
        · omega
        · exact disjoint_sdiff_right
        · exact disjoint_sdiff_left
        · omega
      · exact (ih hd).mono (hsub n i) (hsub n j)
  · induction k with
    | zero => rw [mul_zero, first_zero, first_zero]
    | succ k ih =>
      have e₁ : E (n + 1) (2 * k) = f (E n k) := by
        rw [hE, ite_eq_left (by omega), show 2 * k / 2 = k by omega]
      have e₂ : E (n + 1) (2 * k + 1) = E n k \ f (E n k) := by
        rw [hE, ite_eq_right (by omega), show (2 * k + 1) / 2 = k by omega]
      rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, first_succ, first_succ, ih, e₁, e₂, union_assoc,
        union_sdiff_cancel (hf _), first_succ]
  · rw [first_succ, first_zero, empty_union]
    exact ite_eq_left rfl
  · induction n with
    | zero =>
      intro i j hi hj
      rw [pow_zero, Nat.lt_one_iff] at hi hj
      rw [hi, hj]
      exact h.le_refl _
    | succ n ih =>
      intro i j hi hj
      rw [pow_succ'] at hi hj
      have h₁ := h.half_le hf hle hge (ih (i / 2) (j / 2) (by omega) (by omega))
      rw [hE, hE]
      split_ifs
      · exact h₁
      · exact h.le_trans h₁ (hle _)
      · exact h.le_trans (hge _) h₁
      · exact h.le_trans (hge _) (h.le_trans h₁ (hle _))

omit h in
private theorem IsDivision.first_eq {E : ℕ → ℕ → Set S} (hE : IsDivision P A E) (n m k : ℕ) :
    first (E (n + m)) (k * 2 ^ m) = first (E n) k := by
  induction m with
  | zero => rw [pow_zero, mul_one, add_zero]
  | succ m ih => rw [← ih, ← hE.double (n + m), ← add_assoc, pow_succ', mul_left_comm]

omit h in
private theorem IsDivision.first_all {E : ℕ → ℕ → Set S} (hE : IsDivision P A E) (n : ℕ) :
    first (E n) (2 ^ n) = A := by
  have := hE.first_eq 0 n 1
  rwa [zero_add, one_mul, hE.all] at this

omit h in
/-- If comparisons come from a probability, then the first `k` parts have the same share of the
probability. -/
private theorem IsDivision.prob_first {E : ℕ → ℕ → Set S} (hE : IsDivision P A E)
    {π : Set S → ℝ} (hπ : IsAdditiveProbability π) (hP : ∀ A B, ¬ P A B → π A ≤ π B) {n k : ℕ}
    (hk : k ≤ 2 ^ n) : π (first (E n) k) = k / 2 ^ n * π A := by
  have h₀ : π ∅ = 0 := by
    have := hπ.union ∅ ∅ (disjoint_empty _)
    rw [union_empty] at this
    linarith
  have hsum (k : ℕ) (hk : k ≤ 2 ^ n) : π (first (E n) k) = k * π (E n 0) := by
    induction k with
    | zero => rw [first_zero, h₀, Nat.cast_zero, zero_mul]
    | succ k ih =>
      have hd : Disjoint (first (E n) k) (E n k) :=
        disjoint_iUnion₂_left.2 fun i hi => hE.disjoint n hi.ne
      rw [first_succ, hπ.union _ _ hd,
        ih (by omega), le_antisymm (hP _ _ (hE.le n k 0 (by omega) (by positivity)))
          (hP _ _ (hE.le n 0 k (by positivity) (by omega)))]
      push_cast
      ring
  have h₁ := hsum _ le_rfl
  rw [hE.first_all] at h₁
  rw [hsum k hk, h₁]
  push_cast
  field_simp

end Division

/-! ### The probability -/

section Probability

variable (h : IsFineComparison P) {E : ℕ → ℕ → Set S} (hE : IsDivision P (Set.univ : Set S) E)

include h hE

private theorem part_pos {n i : ℕ} (hi : i < 2 ^ n) : P (E n i) ∅ := by
  by_contra hno
  have h₁ (k : ℕ) (hk : k ≤ 2 ^ n) : ¬ P (first (E n) k) ∅ := by
    induction k with
    | zero => rw [first_zero]; exact h.le_refl _
    | succ k ih =>
      rw [first_succ, ← union_empty ∅]
      exact h.union_le (ih (by omega)) (h.le_trans (hE.le n k i (by omega) hi) hno)
        (disjoint_empty _)
  have h₂ := h₁ _ le_rfl
  rw [hE.first_all] at h₂
  exact h₂ h.nontrivial

private theorem first_lt {n k l : ℕ} (hkl : k < l) (hl : l ≤ 2 ^ n) :
    P (first (E n) l) (first (E n) k) := by
  have h₁ : P (E n k ∪ first (E n) k) (∅ ∪ first (E n) k) :=
    h.union_lt (h.part_pos hE (by omega)) (h.le_refl _)
      (disjoint_iUnion₂_right.2 fun i hi => hE.disjoint n hi.ne')
  rw [empty_union, union_comm, ← first_succ] at h₁
  exact h.lt_of_le_of_lt (h.le_refl _) (h.lt_of_lt_of_le h₁ (h.mono (first_mono _ hkl)))

/-- All blocks of `l` parts are equally likely. -/
private theorem block_le {n k k' l : ℕ} (hk : k + l ≤ 2 ^ n) (hk' : k' + l ≤ 2 ^ n) :
    ¬ P (first (fun i => E n (k + i)) l) (first (fun i => E n (k' + i)) l) := by
  induction l with
  | zero => rw [first_zero, first_zero]; exact h.le_refl _
  | succ l ih =>
    rw [first_succ, first_succ]
    refine h.union_le (ih (by omega) (by omega)) (hE.le n _ _ (by omega) (by omega)) ?_
    exact disjoint_iUnion₂_left.2 fun i hi =>
      hE.disjoint n fun h' => (Nat.add_left_cancel h' ▸ hi).ne rfl

omit h hE in
private theorem first_add (F : ℕ → Set S) (k l : ℕ) :
    first F (k + l) = first F k ∪ first (fun i => F (k + i)) l := by
  induction l with
  | zero => rw [first_zero, union_empty, add_zero]
  | succ l ih => rw [← add_assoc, first_succ, ih, first_succ, union_assoc]

/-- Each event is between two neighbors in each step. -/
private theorem exists_level (A : Set S) (n : ℕ) :
    ∃ k < 2 ^ n, ¬ P (first (E n) k) A ∧ ¬ P A (first (E n) (k + 1)) := by
  classical
  have hex : ∃ k, ¬ P A (first (E n) (k + 1)) :=
    ⟨2 ^ n, h.mono ((subset_univ A).trans (by
      rw [← hE.first_all n]
      exact first_mono _ (Nat.le_succ _)))⟩
  have hlast : ¬ P A (first (E n) (2 ^ n - 1 + 1)) := by
    rw [Nat.sub_add_cancel Nat.one_le_two_pow, hE.first_all]
    exact h.mono (subset_univ A)
  have hpos : 0 < 2 ^ n := by positivity
  refine ⟨Nat.find hex, by have := Nat.find_min' hex hlast; omega, ?_, Nat.find_spec hex⟩
  obtain hk | hk := Nat.eq_zero_or_pos (Nat.find hex)
  · rw [hk, first_zero]
    exact h.nonneg A
  · have := Nat.find_min hex (Nat.sub_lt hk one_pos)
    rw [not_not, show Nat.find hex - 1 + 1 = Nat.find hex by omega] at this
    exact h.asymm this

/-- The probability of `A` is the limit of the share of the parts that are together not more likely
than `A`. -/
private noncomputable def measure (P : Set S → Set S → Prop) (E : ℕ → ℕ → Set S) (A : Set S) : ℝ :=
  sSup {x | ∃ n k : ℕ, k ≤ 2 ^ n ∧ ¬ P (first (E n) k) A ∧ x = k / 2 ^ n}

private theorem share_le {A : Set S} {n k m l : ℕ} (hk : k ≤ 2 ^ n) (hk' : ¬ P (first (E n) k) A)
    (hl : ¬ P A (first (E m) l)) : (k : ℝ) / 2 ^ n ≤ l / 2 ^ m := by
  have h₁ := h.le_trans hk' hl
  rw [← hE.first_eq n m k, ← hE.first_eq m n l, add_comm m n] at h₁
  have h₂ : k * 2 ^ m ≤ l * 2 ^ n := by
    by_contra! hlt
    refine h₁ (h.first_lt hE hlt ?_)
    rw [pow_add]
    exact Nat.mul_le_mul_right _ hk
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast h₂

private theorem measure_le {A : Set S} {m l : ℕ} (hl : ¬ P A (first (E m) l)) :
    measure P E A ≤ l / 2 ^ m := by
  refine csSup_le ⟨0, 0, 0, by simp, by rw [first_zero]; exact h.nonneg A, by simp⟩ ?_
  rintro _ ⟨n, k, hk, hk', rfl⟩
  exact h.share_le hE hk hk' hl

omit h hE in
private theorem le_measure {A : Set S} {n k : ℕ} (hk : k ≤ 2 ^ n) (hk' : ¬ P (first (E n) k) A) :
    (k : ℝ) / 2 ^ n ≤ measure P E A := by
  refine le_csSup ⟨1, ?_⟩ ⟨n, k, hk, hk', rfl⟩
  rintro _ ⟨n, k, hk, -, rfl⟩
  rw [div_le_one (by positivity)]
  exact_mod_cast hk

omit h hE in
private theorem le_of_forall_pow {x y c : ℝ} (hxy : ∀ n : ℕ, x ≤ y + c / 2 ^ n) : x ≤ y := by
  have hlim : Filter.Tendsto (fun n : ℕ => y + c * (1 / 2) ^ n) Filter.atTop (nhds (y + c * 0)) :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul c).const_add y
  rw [mul_zero, add_zero] at hlim
  refine ge_of_tendsto' hlim fun n => (hxy n).trans_eq ?_
  rw [one_div, inv_pow, div_eq_mul_inv]

private theorem measure_mono {A B : Set S} (hAB : ¬ P A B) : measure P E A ≤ measure P E B := by
  refine le_of_forall_pow (c := 1) fun n => ?_
  obtain ⟨k, hk, h₁, h₂⟩ := h.exists_level hE A n
  have h₃ := h.measure_le hE h₂
  have h₄ := le_measure hk.le (h.le_trans h₁ hAB)
  push_cast at h₃
  rw [add_div] at h₃
  linarith

private theorem measure_univ : measure P E univ = 1 := by
  have h₀ : ((2 ^ 0 : ℕ) : ℝ) / 2 ^ 0 = 1 := by simp
  refine le_antisymm ?_ ?_
  · rw [← h₀]
    exact h.measure_le hE (by rw [hE.first_all]; exact h.le_refl _)
  · rw [← h₀]
    exact le_measure le_rfl (by rw [hE.first_all]; exact h.le_refl _)

private theorem measure_union {A B : Set S} (hd : Disjoint A B) :
    measure P E (A ∪ B) = measure P E A + measure P E B := by
  have key (n : ℕ) : measure P E (A ∪ B) ≤ measure P E A + measure P E B + 2 / 2 ^ n ∧
      measure P E A + measure P E B ≤ measure P E (A ∪ B) + 2 / 2 ^ n := by
    obtain ⟨k, hk, h₁, h₂⟩ := h.exists_level hE A n
    obtain ⟨l, hl, h₃, h₄⟩ := h.exists_level hE B n
    have a₁ := h.measure_le hE h₂
    have a₂ := le_measure hk.le h₁
    have a₃ := h.measure_le hE h₄
    have a₄ := le_measure hl.le h₃
    have hblock (l' : ℕ) (h' : k + l' ≤ 2 ^ n) :
        ¬ P (first (fun i => E n (k + i)) l') (first (E n) l') := by
      simpa using h.block_le hE (k' := 0) h' (by omega)
    have hkl : k + l ≤ 2 ^ n := by
      by_contra! hlt
      have h₅ : P B (first (fun i => E n (k + i)) (2 ^ n - k)) :=
        h.lt_of_le_of_lt (hblock _ (by omega))
          (h.lt_of_lt_of_le (h.first_lt hE (l := l) (by omega) hl.le) h₃)
      have h₆ := h.union_lt h₅ h₁ hd.symm
      rw [union_comm _ (first _ k), ← first_add, Nat.add_sub_cancel' hk.le, hE.first_all] at h₆
      exact h.mono (subset_univ _) h₆
    have a₅ : ((k + l : ℕ) : ℝ) / 2 ^ n ≤ measure P E (A ∪ B) := by
      refine le_measure hkl ?_
      rw [first_add]
      exact h.union_le h₁ (h.le_trans (hblock l hkl) h₃) hd
    have a₆ : measure P E (A ∪ B) ≤ ((k + 1 + (l + 1) : ℕ) : ℝ) / 2 ^ n := by
      refine h.measure_le hE ?_
      by_cases hfit : k + 1 + (l + 1) ≤ 2 ^ n
      · rw [first_add]
        refine h.union_le h₂ (h.le_trans h₄ ?_) ?_
        · simpa using h.block_le hE (k := 0) (k' := k + 1) (l := l + 1) (by omega) hfit
        · refine disjoint_iUnion₂_left.2 fun i hi => disjoint_iUnion₂_right.2 fun j _ => ?_
          exact hE.disjoint n (by omega)
      · refine h.mono ((subset_univ _).trans ?_)
        rw [← hE.first_all n]
        exact first_mono _ (by omega)
    push_cast at a₁ a₃ a₅ a₆
    simp only [add_div] at a₁ a₃ a₅ a₆
    have : (2 : ℝ) / 2 ^ n = 1 / 2 ^ n + 1 / 2 ^ n := by ring
    constructor <;> linarith
  exact le_antisymm (le_of_forall_pow fun n => (key n).1) (le_of_forall_pow fun n => (key n).2)

private theorem measure_pos {A : Set S} (hA : P A ∅) : 0 < measure P E A := by
  obtain ⟨k, hk⟩ := h.exists_bound hA
  obtain ⟨i, hi, hlt⟩ := hk (E k) (hE.disjoint k)
  have hi' : i < 2 ^ k := hi.trans_lt Nat.lt_two_pow_self
  refine _root_.lt_of_lt_of_le ?_ (le_measure (n := k) (k := 1) Nat.one_le_two_pow ?_)
  · positivity
  · rw [first_succ, first_zero, empty_union]
    exact h.le_trans (hE.le k 0 i (by positivity) hi') (h.asymm hlt)

private theorem isAdditiveProbability_measure : IsAdditiveProbability (measure P E) where
  nonneg A := by
    have := le_measure (E := E) (n := 0) (k := 0) (A := A) (by simp)
      (by rw [first_zero]; exact h.nonneg A)
    simpa using this
  univ := h.measure_univ hE
  union _ _ := h.measure_union hE

private theorem measure_lt_iff {A B : Set S} : P A B ↔ measure P E B < measure P E A := by
  refine ⟨fun hlt => ?_, fun hlt => by_contra fun hno => (h.measure_mono hE hno).not_gt hlt⟩
  obtain ⟨H, hd, hH, h₁⟩ := h.exists_between hlt
  have h₂ := h.measure_mono hE (h.asymm h₁)
  rw [h.measure_union hE hd] at h₂
  linarith [h.measure_pos hE hH]

end Probability

/-- **Savage's theorem.** For a fine comparison, there is exactly one additive probability such
that an event is more likely if and only if it has the larger probability.

Reference: Fishburn, *Utility and Subjective Probability* (1994), Theorem 6.1. -/
theorem existsUnique_probability (h : IsFineComparison P) :
    ∃! π : Set S → ℝ, IsAdditiveProbability π ∧ ∀ A B, P A B ↔ π B < π A := by
  obtain ⟨E, hE⟩ := h.exists_isDivision univ
  refine ⟨measure P E, ⟨h.isAdditiveProbability_measure hE, fun A B => h.measure_lt_iff hE⟩, ?_⟩
  rintro π ⟨hπ, hP⟩
  have hle (A B) (hAB : ¬ P A B) : π A ≤ π B := not_lt.1 fun h' => hAB ((hP A B).2 h')
  ext A
  have key (n : ℕ) : π A ≤ measure P E A + 1 / 2 ^ n ∧ measure P E A ≤ π A + 1 / 2 ^ n := by
    obtain ⟨k, hk, h₁, h₂⟩ := h.exists_level hE A n
    have a₁ := h.measure_le hE h₂
    have a₂ := le_measure hk.le h₁
    have a₃ := hle _ _ h₁
    have a₄ := hle _ _ h₂
    rw [hE.prob_first hπ hle hk.le, hπ.univ, mul_one] at a₃
    rw [hE.prob_first hπ hle hk, hπ.univ, mul_one] at a₄
    push_cast at a₁ a₄
    rw [add_div] at a₁ a₄
    constructor <;> linarith
  exact le_antisymm (le_of_forall_pow fun n => (key n).1) (le_of_forall_pow fun n => (key n).2)

/-- **Parts with each smaller probability.** If a probability describes a fine comparison, then each
event `A` has a part with the probability `c * π A`, for all `c` from `0` to `1`.

Reference: Fishburn, *Utility and Subjective Probability* (1994), Theorem 6.1. -/
theorem exists_subset_eq_mul (h : IsFineComparison P) {π : Set S → ℝ}
    (hπ : IsAdditiveProbability π) (hP : ∀ A B, P A B ↔ π B < π A) (A : Set S) {c : ℝ}
    (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) : ∃ B ⊆ A, π B = c * π A := by
  obtain ⟨E, hE⟩ := h.exists_isDivision A
  have hle (A B) (hAB : ¬ P A B) : π A ≤ π B := not_lt.1 fun h' => hAB ((hP A B).2 h')
  have hk (n : ℕ) : ⌊c * 2 ^ n⌋₊ ≤ 2 ^ n := by
    refine Nat.floor_le_of_le ?_
    push_cast
    exact mul_le_of_le_one_left (by positivity) hc₁
  have hfloor (n : ℕ) : (⌊c * 2 ^ n⌋₊ : ℝ) / 2 ^ n ≤ c := by
    rw [div_le_iff₀ (by positivity)]
    exact Nat.floor_le (by positivity)
  have hfloor' (n : ℕ) : c ≤ (⌊c * 2 ^ n⌋₊ : ℝ) / 2 ^ n + 1 / 2 ^ n := by
    rw [← add_div, le_div_iff₀ (by positivity)]
    exact (Nat.lt_floor_add_one _).le
  have hsub (n : ℕ) : first (E n) ⌊c * 2 ^ n⌋₊ ⊆ A := by
    rw [← hE.first_all n]
    exact first_mono _ (hk n)
  have hA := hπ.nonneg A
  refine ⟨⋃ n, first (E n) ⌊c * 2 ^ n⌋₊, iUnion_subset hsub,
    le_antisymm (le_of_forall_pow (c := π A) fun n => ?_)
      (le_of_forall_pow (c := π A) fun n => ?_)⟩
  · -- The union is in the first parts of each step, with one more part.
    have hup : (⋃ m, first (E m) ⌊c * 2 ^ m⌋₊) ⊆ first (E n) (⌊c * 2 ^ n⌋₊ + 1) := by
      refine iUnion_subset fun m => ?_
      rw [← hE.first_eq m n, ← hE.first_eq n m, add_comm n m]
      refine first_mono _ ?_
      have h₁ := (hfloor m).trans (hfloor' n)
      rw [← add_div, div_le_div_iff₀ (by positivity) (by positivity)] at h₁
      exact_mod_cast h₁
    by_cases hfit : ⌊c * 2 ^ n⌋₊ + 1 ≤ 2 ^ n
    · have h₁ := hle _ _ (h.mono hup)
      rw [hE.prob_first hπ hle hfit] at h₁
      refine h₁.trans ?_
      push_cast
      rw [add_div, add_mul, one_div_mul_eq_div]
      gcongr
      exact hfloor n
    · have h₁ := hle _ _ (h.mono (iUnion_subset hsub))
      have h₂ : ((2 ^ n : ℕ) : ℝ) = ⌊c * 2 ^ n⌋₊ := by
        exact_mod_cast le_antisymm (by omega) (hk n)
      have h₃ := hfloor n
      rw [← h₂] at h₃
      push_cast at h₃
      rw [div_self (by positivity)] at h₃
      have h₄ : c = 1 := le_antisymm hc₁ h₃
      calc π (⋃ n, first (E n) ⌊c * 2 ^ n⌋₊) ≤ π A := h₁
        _ = c * π A := by rw [h₄, one_mul]
        _ ≤ _ := le_add_of_nonneg_right (by positivity)
  · have h₁ := hle _ _ (h.mono (subset_iUnion (fun n => first (E n) ⌊c * 2 ^ n⌋₊) n))
    rw [hE.prob_first hπ hle (hk n)] at h₁
    have h₂ := mul_le_mul_of_nonneg_right (hfloor' n) hA
    rw [add_mul, one_div_mul_eq_div] at h₂
    linarith

/-- A fine comparison is only possible for infinitely many states. -/
theorem infinite (h : IsFineComparison P) : Infinite S := by
  by_contra hfin
  rw [not_infinite_iff_finite] at hfin
  obtain ⟨π, ⟨hπ, hP⟩, -⟩ := h.existsUnique_probability
  have hc (n : ℕ) : 0 ≤ 1 / ((n : ℝ) + 1) ∧ 1 / ((n : ℝ) + 1) ≤ 1 :=
    ⟨by positivity, by rw [div_le_one (by positivity)]; linarith [n.cast_nonneg (α := ℝ)]⟩
  choose B _ hB using fun n : ℕ => h.exists_subset_eq_mul hπ hP univ (hc n).1 (hc n).2
  obtain ⟨m, n, hmn, heq⟩ := Finite.exists_ne_map_eq_of_infinite B
  have h₁ := hB m
  rw [heq, hB n, hπ.univ, mul_one, mul_one, one_div, one_div, inv_inj, add_left_inj,
    Nat.cast_inj] at h₁
  exact hmn h₁.symm

end IsFineComparison

/-! ### The converse -/

section Converse

variable {π : Set S → ℝ} (hπ : IsAdditiveProbability π)

include hπ

/-- The empty event has the probability zero. -/
theorem IsAdditiveProbability.empty : π ∅ = 0 := by
  have := hπ.union ∅ ∅ (disjoint_empty _)
  rw [union_empty] at this
  linarith

/-- A larger event has at least the same probability. -/
theorem IsAdditiveProbability.mono {A B : Set S} (hAB : A ⊆ B) : π A ≤ π B := by
  have := hπ.union A (B \ A) disjoint_sdiff_right
  rw [union_sdiff_cancel hAB] at this
  linarith [hπ.nonneg (B \ A)]

/-- The probability of two events together is at most the sum. -/
theorem IsAdditiveProbability.union_le (A B : Set S) : π (A ∪ B) ≤ π A + π B := by
  rw [← union_sdiff_self, hπ.union A (B \ A) disjoint_sdiff_right]
  linarith [hπ.mono (sdiff_subset (s := B) (t := A))]

/-- If each event has a half, then it can be divided into finitely many small parts. -/
theorem IsAdditiveProbability.exists_partition (hhalf : ∀ A, ∃ B ⊆ A, π B = 1 / 2 * π A)
    (n : ℕ) :
    ∀ A, ∃ T : Set (Set S), T.Finite ∧ T.PairwiseDisjoint id ∧ ⋃₀ T = A ∧
      ∀ C ∈ T, π C ≤ π A / 2 ^ n := by
  induction n with
  | zero => exact fun A => ⟨{A}, finite_singleton A, pairwiseDisjoint_singleton A id,
      sUnion_singleton A, by simp⟩
  | succ n ih =>
    intro A
    obtain ⟨B, hBA, hB⟩ := hhalf A
    have hB' : π (A \ B) = 1 / 2 * π A := by
      have := hπ.union B (A \ B) disjoint_sdiff_right
      rw [union_sdiff_cancel hBA] at this
      linarith
    obtain ⟨T, hT, hTd, hTB, hT'⟩ := ih B
    obtain ⟨R, hR, hRd, hRB, hR'⟩ := ih (A \ B)
    have hd : ∀ C ∈ T, ∀ D ∈ R, C ≠ D → Disjoint C D := fun C hC D hD _ =>
      disjoint_sdiff_right.mono (hTB ▸ subset_sUnion_of_mem hC) (hRB ▸ subset_sUnion_of_mem hD)
    refine ⟨T ∪ R, hT.union hR, hTd.union hRd hd,
      by rw [sUnion_union, hTB, hRB, union_sdiff_cancel hBA], ?_⟩
    have he : π A / 2 ^ (n + 1) = 1 / 2 * π A / 2 ^ n := by
      rw [pow_succ]
      field_simp
    rintro C (hC | hC)
    · rw [he, ← hB]
      exact hT' C hC
    · rw [he, ← hB']
      exact hR' C hC

/-- Comparisons that come from a probability satisfy Savage's conditions, if each event has a half
of its probability. -/
theorem IsAdditiveProbability.isFineComparison (hhalf : ∀ A, ∃ B ⊆ A, π B = 1 / 2 * π A) :
    IsFineComparison fun A B => π B < π A where
  asymm := fun hAB => hAB.not_gt
  negTrans B hAC := (lt_or_ge (π B) (π _)).imp_right hAC.trans_le
  nontrivial := by
    have := hπ.union ∅ ∅ (disjoint_empty _)
    rw [union_empty] at this
    rw [hπ.univ]
    linarith
  nonneg A := (hπ.mono (empty_subset A)).not_gt
  union_iff := by
    intro A B C hd
    rw [disjoint_union_left] at hd
    rw [hπ.union _ _ hd.1, hπ.union _ _ hd.2, add_lt_add_iff_right]
  small := by
    intro A B hAB
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (sub_pos.2 hAB) (show (1 / 2 : ℝ) < 1 by norm_num)
    obtain ⟨T, hT, -, hT', hTC⟩ := hπ.exists_partition hhalf n Set.univ
    refine ⟨T, hT, hT', fun C hC => ?_⟩
    have h₁ := hTC C hC
    rw [hπ.univ, ← one_div_pow] at h₁
    linarith [hπ.union_le B C]

end Converse

/-- **When comparisons of events come from probabilities.** The comparisons satisfy Savage's
conditions if and only if they come from an additive probability such that each event has parts of
all smaller probabilities.

Reference: Fishburn, *Utility and Subjective Probability* (1994), Theorem 6.1. -/
theorem isFineComparison_iff {P : Set S → Set S → Prop} :
    IsFineComparison P ↔ ∃ π : Set S → ℝ, IsAdditiveProbability π ∧ (∀ A B, P A B ↔ π B < π A) ∧
      ∀ A c, 0 ≤ c → c ≤ 1 → ∃ B ⊆ A, π B = c * π A := by
  refine ⟨fun h => ?_, fun ⟨π, hπ, hP, hdiv⟩ => ?_⟩
  · obtain ⟨π, ⟨hπ, hP⟩, -⟩ := h.existsUnique_probability
    exact ⟨π, hπ, hP, fun A c h₀ h₁ => h.exists_subset_eq_mul hπ hP A h₀ h₁⟩
  · rw [show P = fun A B => π B < π A from funext₂ fun A B => propext (hP A B)]
    exact hπ.isFineComparison fun A => hdiv A (1 / 2) (by norm_num) (by norm_num)

end

end GameTheoryLib
