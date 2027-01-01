module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.RCLike.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Three parties that share the ministries

Three parties have to form a government. An outcome has a number for each issue, and each party
wants it to be close to its own ideal outcome. Each issue has a ministry. A party that gets a
ministry chooses its own ideal number for this issue. So an allocation of the ministries gives an
outcome.

An allocation outcome is stable if no allocation is better for parties with more than half of the
seats (`IsStableAllocation`). A stable outcome always exists, for any number of issues
(`exists_isStableAllocation`). If one party has more than half of the seats, then the only stable
outcome is its ideal. If no party has half of the seats, then the only stable outcome gives each
ministry to the party in the middle (`isStableAllocation_iff_median`).

Reference: Banks, *Strategic Aspects of Political Systems*, in *Handbook of Game Theory* 3 (2002),
ch. 59, §4, Proposition 9 (Austen-Smith and Banks 1990).
-/

namespace GameTheoryLib.Ministries

public section

variable {K : Type*}

/-- The outcome if party `ω j` gets the ministry for issue `j`, and `θ i` is the ideal outcome of
party `i`. -/
@[expose]
def outcome (θ : Fin 3 → K → ℝ) (ω : K → Fin 3) : K → ℝ := fun j => θ (ω j) j

/-- The square of the distance between an outcome and an ideal outcome. -/
@[expose]
def loss [Fintype K] (z x : K → ℝ) : ℝ := ∑ j, (x j - z j) ^ 2

/-- Parties with more than half of the seats prefer `y` to `x`. -/
@[expose]
def Defeats [Fintype K] (θ : Fin 3 → K → ℝ) (seats : Fin 3 → ℝ) (y x : K → ℝ) : Prop :=
  open scoped Classical in
  (∑ i, seats i) / 2 < ∑ i with loss (θ i) y < loss (θ i) x, seats i

/-- An outcome of an allocation of the ministries is stable if no other allocation defeats it.

Reference: Banks, *Strategic Aspects of Political Systems* (2002), §4. -/
@[expose]
def IsStableAllocation [Fintype K] (θ : Fin 3 → K → ℝ) (seats : Fin 3 → ℝ) (x : K → ℝ) : Prop :=
  x ∈ Set.range (outcome θ) ∧ ∀ ω, ¬ Defeats θ seats (outcome θ ω) x

/-- The number in the middle, for each issue. -/
@[expose]
noncomputable def median (θ : Fin 3 → K → ℝ) : K → ℝ := fun j =>
  max (min (θ 0 j) (θ 1 j)) (min (max (θ 0 j) (θ 1 j)) (θ 2 j))

/-- The properties of the middle number of three numbers. -/
private theorem median_spec (θ : Fin 3 → K → ℝ) (j : K) : (∃ k, median θ j = θ k j) ∧
    (∀ a b k : Fin 3, a ≠ b → (median θ j - θ a j) ^ 2 + (median θ j - θ b j) ^ 2 ≤
      (θ k j - θ a j) ^ 2 + (θ k j - θ b j) ^ 2) ∧
    ∀ k b : Fin 3, θ k j ≠ median θ j → b ≠ k →
      (median θ j - θ b j) ^ 2 < (θ k j - θ b j) ^ 2 := by
  have hmid (k b : Fin 3) (h : k ≠ b) : θ k j ≤ median θ j ∧ median θ j ≤ θ b j ∨
      θ b j ≤ median θ j ∧ median θ j ≤ θ k j := by
    unfold median
    rcases le_total (θ 0 j) (θ 1 j) with h₁ | h₁ <;>
      rcases le_total (θ 1 j) (θ 2 j) with h₂ | h₂ <;>
      rcases le_total (θ 0 j) (θ 2 j) with h₃ | h₃ <;> fin_cases k <;> fin_cases b <;>
      simp_all
  refine ⟨?_, fun a b k hab => ?_, fun k b hk hb => ?_⟩
  · unfold median
    rcases le_total (θ 0 j) (θ 1 j) with h₁ | h₁ <;>
      rcases le_total (θ 1 j) (θ 2 j) with h₂ | h₂ <;>
      rcases le_total (θ 0 j) (θ 2 j) with h₃ | h₃ <;> simp [Fin.exists_fin_succ, *]
  · have h := hmid a b hab
    by_cases hka : k = a
    · subst hka
      rcases h with h | h <;>
        nlinarith [mul_nonneg (sub_nonneg.2 h.1) (sub_nonneg.2 h.2)]
    by_cases hkb : k = b
    · subst hkb
      rcases h with h | h <;>
        nlinarith [mul_nonneg (sub_nonneg.2 h.1) (sub_nonneg.2 h.2)]
    have h₁ := hmid k a hka
    have h₂ := hmid k b hkb
    have h₃ : θ k j = median θ j ∨ θ a j = median θ j ∨ θ b j = median θ j := by
      rcases h with h | h <;> rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
      all_goals first
        | exact .inl (le_antisymm (by linarith [h.1, h.2, h₁.1, h₂.1, h₁.2, h₂.2])
            (by linarith [h.1, h.2, h₁.1, h₂.1, h₁.2, h₂.2]))
        | exact .inr (.inl (le_antisymm (by linarith [h.1, h.2, h₁.1, h₂.1, h₁.2, h₂.2])
            (by linarith [h.1, h.2, h₁.1, h₂.1, h₁.2, h₂.2])))
        | exact .inr (.inr (le_antisymm (by linarith [h.1, h.2, h₁.1, h₂.1, h₁.2, h₂.2])
            (by linarith [h.1, h.2, h₁.1, h₂.1, h₁.2, h₂.2])))
    rcases h₃ with h₃ | h₃ | h₃
    · rw [h₃]
    · rw [h₃]
      rcases h₂ with h | h <;>
        nlinarith [mul_nonneg (sub_nonneg.2 h.1) (sub_nonneg.2 h.2)]
    · rw [h₃]
      rcases h₁ with h | h <;>
        nlinarith [mul_nonneg (sub_nonneg.2 h.1) (sub_nonneg.2 h.2)]
  · refine sq_lt_sq.2 ?_
    rcases hmid k b (Ne.symm hb) with h | h
    · rw [abs_sub_comm, abs_sub_comm (θ k j), abs_of_nonneg (by linarith [h.2]),
        abs_of_nonneg (by linarith [h.1, h.2])]
      linarith [lt_of_le_of_ne h.1 hk]
    · rw [abs_of_nonneg (by linarith [h.1]), abs_of_nonneg (by linarith [h.1, h.2])]
      linarith [lt_of_le_of_ne h.2 (Ne.symm hk)]

variable [Fintype K]

/-- No allocation is better than the median for two parties at the same time. -/
private theorem not_loss_lt (θ : Fin 3 → K → ℝ) (ω : K → Fin 3) {a b : Fin 3} (hab : a ≠ b)
    (ha : loss (θ a) (outcome θ ω) < loss (θ a) (median θ)) :
    ¬ loss (θ b) (outcome θ ω) < loss (θ b) (median θ) := by
  intro hb
  have h : loss (θ a) (median θ) + loss (θ b) (median θ) ≤
      loss (θ a) (outcome θ ω) + loss (θ b) (outcome θ ω) := by
    simp only [loss, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ => (median_spec θ j).2.1 a b (ω j) hab
  linarith

omit [Fintype K] in
/-- The median is the outcome of an allocation. -/
theorem median_mem_range (θ : Fin 3 → K → ℝ) : median θ ∈ Set.range (outcome θ) := by
  choose ω hω using fun j => (median_spec θ j).1
  exact ⟨ω, funext fun j => (hω j).symm⟩

/-- If no party has more than half of the seats, then the median is stable. -/
theorem isStableAllocation_median (θ : Fin 3 → K → ℝ) {seats : Fin 3 → ℝ}
    (hs : ∀ i, 0 ≤ seats i) (h : ∀ i, seats i ≤ (∑ k, seats k) / 2) :
    IsStableAllocation θ seats (median θ) := by
  refine ⟨median_mem_range θ, fun ω hω => ?_⟩
  unfold Defeats at hω
  classical
  have hcard : ({i | loss (θ i) (outcome θ ω) < loss (θ i) (median θ)} : Finset (Fin 3)).card ≤
      1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    by_contra hab
    exact not_loss_lt θ ω hab (Finset.mem_filter.1 ha).2 (Finset.mem_filter.1 hb).2
  obtain ⟨i, hi⟩ := Finset.card_le_one_iff_subset_singleton.1 hcard
  have h₁ := Finset.sum_le_sum_of_subset_of_nonneg hi fun k _ _ => hs k
  rw [Finset.sum_singleton] at h₁
  exact (hω.trans_le (by convert h₁)).not_ge (h i)

/-- If one party has more than half of the seats, then only its ideal outcome is stable. -/
theorem isStableAllocation_iff_of_lt (θ : Fin 3 → K → ℝ) {seats : Fin 3 → ℝ}
    (hs : ∀ i, 0 ≤ seats i) {i : Fin 3} (hi : (∑ k, seats k) / 2 < seats i) (x : K → ℝ) :
    IsStableAllocation θ seats x ↔ x = θ i := by
  classical
  have hzero : loss (θ i) (θ i) = 0 := by simp [loss]
  have hnn (x : K → ℝ) : 0 ≤ loss (θ i) x := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hmem : θ i = outcome θ fun _ => i := rfl
  constructor
  · rintro ⟨-, h⟩
    by_contra hne
    refine h (fun _ => i) ?_
    have hlt : loss (θ i) (θ i) < loss (θ i) x := by
      rw [hzero]
      refine (hnn x).lt_of_ne' fun h₀ => hne (funext fun j => ?_)
      have := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1 h₀ j (Finset.mem_univ j)
      exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)
    unfold Defeats
    refine hi.trans_le ?_
    exact Finset.single_le_sum (fun k _ => hs k) (by simpa [← hmem] using hlt)
  · rintro rfl
    refine ⟨⟨fun _ => i, rfl⟩, fun ω hω => ?_⟩
    unfold Defeats at hω
    have hsub : ({k | loss (θ k) (outcome θ ω) < loss (θ k) (θ i)} : Finset (Fin 3)) ⊆
        Finset.univ.erase i := fun k hk => by
      refine Finset.mem_erase.2 ⟨?_, Finset.mem_univ k⟩
      rintro rfl
      exact (Finset.mem_filter.1 hk).2.not_ge (hzero.trans_le (hnn _))
    have h₁ := Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => hs k
    have h₂ := Finset.add_sum_erase Finset.univ seats (Finset.mem_univ i)
    have h₃ := hω.trans_le (by convert h₁)
    linarith

/-- **A government always exists.** For any seats and any number of issues, some allocation of the
ministries is stable.

Reference: Banks, *Strategic Aspects of Political Systems* (2002), Proposition 9. -/
theorem exists_isStableAllocation (θ : Fin 3 → K → ℝ) {seats : Fin 3 → ℝ}
    (hs : ∀ i, 0 ≤ seats i) : ∃ x, IsStableAllocation θ seats x := by
  by_cases h : ∃ i, (∑ k, seats k) / 2 < seats i
  · obtain ⟨i, hi⟩ := h
    exact ⟨θ i, (isStableAllocation_iff_of_lt θ hs hi _).2 rfl⟩
  · push Not at h
    exact ⟨_, isStableAllocation_median θ hs h⟩

/-- **The party in the middle gets the ministry.** If each party has less than half of the seats,
then the median is the only stable outcome.

Reference: Banks, *Strategic Aspects of Political Systems* (2002), §4, after Proposition 9. -/
theorem isStableAllocation_iff_median (θ : Fin 3 → K → ℝ) {seats : Fin 3 → ℝ}
    (hs : ∀ i, 0 ≤ seats i) (h : ∀ i, seats i < (∑ k, seats k) / 2) (x : K → ℝ) :
    IsStableAllocation θ seats x ↔ x = median θ := by
  classical
  refine ⟨?_, fun hx => hx ▸ isStableAllocation_median θ hs fun i => (h i).le⟩
  rintro ⟨⟨ω, rfl⟩, hx⟩
  by_contra hne
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hne
  -- Give the ministry for issue `j` to the party in the middle.
  obtain ⟨m, hm⟩ := (median_spec θ j).1
  refine hx (Function.update ω j m) ?_
  have hlt : ∀ b ≠ ω j, loss (θ b) (outcome θ (Function.update ω j m)) <
      loss (θ b) (outcome θ ω) := fun b hb => by
    refine Finset.sum_lt_sum (fun k _ => ?_) ⟨j, Finset.mem_univ j, ?_⟩
    · by_cases hk : k = j
      · subst hk
        have := (median_spec θ k).2.2 (ω k) b hj hb
        simp only [outcome, Function.update_self, ← hm]
        exact this.le
      · simp [outcome, Function.update_of_ne hk]
    · have := (median_spec θ j).2.2 (ω j) b hj hb
      simpa only [outcome, Function.update_self, ← hm] using this
  unfold Defeats
  have h₂ := Finset.add_sum_erase Finset.univ seats (Finset.mem_univ (ω j))
  have h₃ : ∑ k ∈ Finset.univ.erase (ω j), seats k ≤
      ∑ i with loss (θ i) (outcome θ (Function.update ω j m)) < loss (θ i) (outcome θ ω),
        seats i :=
    Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => by
      simpa using hlt k (Finset.ne_of_mem_erase hk)) fun k _ _ => hs k
  have := h (ω j)
  linarith

end

end GameTheoryLib.Ministries
