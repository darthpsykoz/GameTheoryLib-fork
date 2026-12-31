module

public import GameTheoryLib.Dynamic.SequentialInspection
public import GameTheoryLib.NormalForm.Stackelberg

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Set

/-!
# Announced inspections

An inspectee can break the rules once in `n` stages, and the inspector can inspect `m` times. A
violation without an inspection costs the inspector one unit. If the inspector catches the
inspectee, then both lose something, because the inspector prefers legal behavior. So this is not a
zero-sum game.

In the only subgame-perfect equilibrium, both players use random choices at every stage. If the
inspector announces the strategy at the start, then the best announcement is the same strategy. But
now the inspectee behaves legally as long as inspections are left. The inspectee gets the same
payoff as before, and the inspector gets more.
-/

namespace GameTheoryLib.SequentialInspection

public section

open Finset

variable {b c c' : ℝ} {n m : ℕ}

/-- With a smaller penalty, the weights are smaller. -/
theorem weight_lt_weight (hc : -1 < c) (h : c < c') (hm : 0 < m) (hmn : m ≤ n) :
    weight c n m < weight c' n m := by
  have hle {n m : ℕ} (hmn : m ≤ n) : weight c n m ≤ weight c' n m := by
    induction n generalizing m with
    | zero => rw [Nat.le_zero.1 hmn, weight_zero_right, weight_zero_right]
    | succ n ih =>
      rcases m with _ | m
      · rw [weight_zero_right, weight_zero_right]
      rcases (Nat.succ_le_succ_iff.1 hmn).eq_or_lt with rfl | hmn
      · rw [weight_self, weight_self]
        exact pow_le_pow_left₀ (by linarith) (by linarith) _
      · rw [weight_succ_succ, weight_succ_succ]
        exact add_le_add (ih hmn.le) (ih hmn)
  induction n generalizing m with
  | zero => omega
  | succ n ih =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    rcases (Nat.succ_le_succ_iff.1 hmn).eq_or_lt with rfl | hmn
    · rw [weight_self, weight_self]
      exact pow_lt_pow_left₀ (by linarith) (by linarith) (Nat.succ_ne_zero _)
    · rw [weight_succ_succ, weight_succ_succ]
      exact add_lt_add_of_le_of_lt (hle hmn.le) (ih (Nat.succ_pos m) hmn)

private theorem value_one_pos (hc : -1 < c) (h : m < n) : 0 < value c n m 1 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  rw [value_one]
  exact div_pos (Nat.cast_pos.2 (Nat.choose_pos (Nat.lt_succ_iff.1 h)))
    (weight_pos_of_neg_one_lt hc h.le)

private theorem value_one_nonneg (hc : -1 < c) (n m : ℕ) : 0 ≤ value c n m 1 := by
  rcases lt_or_ge m n with h | h
  exacts [(value_one_pos hc h).le, (value_of_le h).ge]

/-- A smaller penalty is better for the inspectee. -/
theorem value_one_lt_value_one (hc : -1 < c) (h : c < c') (hm : 0 < m) (hmn : m < n) :
    value c' n m 1 < value c n m 1 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  rw [value_one, value_one]
  exact div_lt_div_of_pos_left (Nat.cast_pos.2 (Nat.choose_pos (Nat.lt_succ_iff.1 hmn)))
    (weight_pos_of_neg_one_lt hc hmn.le) (weight_lt_weight hc h hm hmn.le)

private theorem value_one_zero (c : ℝ) (n : ℕ) : value c (n + 1) 0 1 = 1 := by
  rw [value_no_inspection]
  simp

/-- The optimal probability of an inspection lies strictly between zero and one. -/
private theorem ratio_mem_Ioo (hc : -1 < c) (h : m + 1 ≤ n) :
    weight c n m / weight c (n + 1) (m + 1) ∈ Set.Ioo (0 : ℝ) 1 := by
  have h₀ := weight_pos_of_neg_one_lt hc (Nat.le_of_succ_le h)
  have h₁ := weight_pos_of_neg_one_lt hc h
  have h₂ := weight_pos_of_neg_one_lt hc (Nat.succ_le_succ (Nat.le_of_succ_le h))
  refine ⟨div_pos h₀ h₂, ?_⟩
  rw [div_lt_one h₂, weight_succ_succ]
  linarith

/-- One more inspection is worse for the inspectee, if the inspector cannot inspect always. -/
theorem value_one_succ_lt (hc : -1 < c) (h : m < n) : value c n (m + 1) 1 < value c n m 1 := by
  induction n generalizing m with
  | zero => omega
  | succ n ih =>
    rcases (Nat.succ_le_of_lt h).eq_or_lt with h' | h'
    · rw [value_of_le h'.ge]
      exact value_one_pos hc h
    have h' : m + 1 ≤ n := by omega
    -- The value is an average of the values for the next stage.
    have hupper : value c (n + 1) (m + 1) 1 < value c n m 1 := by
      obtain ⟨hp₀, hp₁⟩ := ratio_mem_Ioo hc h'
      have := mul_lt_mul_of_pos_left (ih h') (sub_pos.2 hp₁)
      rw [← value_legal hc h']
      linarith
    rcases m with _ | m
    · rw [value_one_zero]
      obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
      rwa [value_one_zero] at hupper
    · have hm : m + 1 ≤ n := by omega
      obtain ⟨hp₀, hp₁⟩ := ratio_mem_Ioo hc hm
      have := mul_lt_mul_of_pos_left (ih (show m < n by omega)) hp₀
      refine hupper.trans ?_
      rw [← value_legal hc hm]
      linarith

/-- A strategy gives a probability for each history of inspections, as long as there was no
violation. The last stage is the first entry of the list. -/
abbrev LegalStrategy := List Bool → unitInterval

/-- What a violation without an inspection brings on average, in `n` stages with `m` inspections,
after the inspections `h` and legal behavior. If the inspectee is caught, then this costs `c`.

Without inspections left, there is a violation. If there are enough inspections for all stages, then
there is none. -/
@[expose]
noncomputable def gain (c : ℝ) (σ τ : LegalStrategy) : ℕ → ℕ → List Bool → ℝ
  | 0, _, _ => 0
  | n + 1, m, h =>
    if m = 0 then 1 else if n + 1 ≤ m then 0 else
      σ h * (τ h * -c + (1 - τ h) * gain c σ τ n (m - 1) (true :: h)) +
        (1 - σ h) * (τ h + (1 - τ h) * gain c σ τ n m (false :: h))

/-- The game after the inspections `h` and legal behavior, with `n` stages and `m` inspections at
the start. If the inspectee is caught, then the inspector loses `a` and the inspectee loses `b`. A
violation without an inspection costs the inspector one unit and brings the inspectee one unit.

Reference: Avenhaus, von Stengel & Zamir, *Inspection Games*, in: *Handbook of Game Theory*, vol. 3
(2002), §4.1, Figure 3. -/
@[expose]
noncomputable def continuation (a b : ℝ) (n m : ℕ) (h : List Bool) :
    TwoPlayerGame LegalStrategy LegalStrategy ℝ where
  payoff₁ σ τ := -gain (-a) σ τ (n - h.length) (m - h.count true) h
  payoff₂ σ τ := gain b σ τ (n - h.length) (m - h.count true) h

/-- The strategies are a Nash equilibrium after every history. -/
@[expose]
def IsSubgamePerfect (a b : ℝ) (n m : ℕ) (σ τ : LegalStrategy) : Prop :=
  ∀ h, (continuation a b n m h).toStrategicGame.IsNashEquilibrium
    ((continuation a b n m h).profile σ τ)

variable {σ τ : LegalStrategy}

/-- If the inspectee makes the inspector indifferent, then the strategy of the inspector does not
matter. -/
private theorem gain_of_violateProb (hc : -1 < c) (σ : LegalStrategy) {N M : ℕ} (n m : ℕ)
    (h : List Bool) (hn : N - h.length = n) (hm : M - h.count true = m)
    (hτ : ∀ h', N - h'.length ≤ n → 0 < M - h'.count true →
      M - h'.count true < N - h'.length →
        (τ h' : ℝ) = violateProb c (N - h'.length) (M - h'.count true) 1) :
    gain c σ τ n m h = value c n m 1 := by
  induction n generalizing m h with
  | zero => rw [gain, value_of_le (Nat.zero_le _)]
  | succ n ih =>
    rw [gain]
    split_ifs with h₁ h₂
    · rw [h₁, value_one_zero]
    · rw [value_of_le h₂]
    obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have hmn : m + 1 ≤ n := by omega
    rw [Nat.add_sub_cancel, ih m (true :: h) (by simp; omega) (by simp; omega)
        fun h' h₁ h₂ h₃ => hτ h' (by omega) h₂ h₃,
      ih (m + 1) (false :: h) (by simp; omega) (by simpa using hm)
        fun h' h₁ h₂ h₃ => hτ h' (by omega) h₂ h₃,
      hτ h hn.le (by omega) (by omega), hn, hm,
      show value c (n + 1) (m + 1) 1 = _ from (value_violation hc hmn 0).symm, value_zero_right]
    have hleg := value_legal hc hmn 1
    have hvio := value_violation hc hmn 0
    rw [value_zero_right, ← hleg] at hvio
    have hlt := value_one_succ_lt hc (show m < n by omega)
    simp only [violateProb, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      Nat.add_sub_cancel, Nat.sub_self, value_zero_right, add_zero]
    set A := value c n m 1
    set B := value c n (m + 1) 1
    set p := weight c n m / weight c (n + 1) (m + 1)
    have hD : A - B + (1 + c) ≠ 0 := by linarith
    have hv : p * (A - B + (1 + c)) = 1 - B := by linarith
    field_simp
    linear_combination (1 + c) * hv

private theorem inspectProb_eq (hm : m + 1 ≤ n) (b : ℝ) : inspectProb b (n + 1) (m + 1) =
    weight b n m / weight b (n + 1) (m + 1) := by
  rw [inspectProb, ite_eq_right (by omega), ite_eq_right (Nat.succ_ne_zero m)]
  rfl

/-- If the inspector makes the inspectee indifferent, then the strategy of the inspectee does not
matter. -/
private theorem gain_of_inspectProb (hc : -1 < c) (τ : LegalStrategy) {N M : ℕ} (n m : ℕ)
    (h : List Bool) (hn : N - h.length = n) (hm : M - h.count true = m)
    (hσ : ∀ h', N - h'.length ≤ n → 0 < M - h'.count true →
      M - h'.count true < N - h'.length →
        (σ h' : ℝ) = inspectProb c (N - h'.length) (M - h'.count true)) :
    gain c σ τ n m h = value c n m 1 := by
  induction n generalizing m h with
  | zero => rw [gain, value_of_le (Nat.zero_le _)]
  | succ n ih =>
    rw [gain]
    split_ifs with h₁ h₂
    · rw [h₁, value_one_zero]
    · rw [value_of_le h₂]
    obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have hmn : m + 1 ≤ n := by omega
    rw [Nat.add_sub_cancel, ih m (true :: h) (by simp; omega) (by simp; omega)
        fun h' h₁ h₂ h₃ => hσ h' (by omega) h₂ h₃,
      ih (m + 1) (false :: h) (by simp; omega) (by simpa using hm)
        fun h' h₁ h₂ h₃ => hσ h' (by omega) h₂ h₃,
      hσ h hn.le (by omega) (by omega), hn, hm, inspectProb_eq hmn]
    have hleg := value_legal hc hmn 1
    have hvio := value_violation hc hmn 0
    rw [value_zero_right] at hvio
    linear_combination (1 - (τ h : ℝ)) * hleg + (τ h : ℝ) * hvio

/-- The game of one stage has only one equilibrium, and both players mix. -/
private theorem stage_unique {A B V₀ V₁ a b p q : ℝ} (ha : a < 1) (hAB : B < A) (hV₀ : V₀ < 1)
    (hV₁ : 0 ≤ V₁) (hb : 0 < b) (hp : p ∈ unitInterval) (hq : q ∈ unitInterval)
    (h₁ : ∀ p' ∈ unitInterval, p * (q * a + (1 - q) * A) + (1 - p) * (q + (1 - q) * B) ≤
      p' * (q * a + (1 - q) * A) + (1 - p') * (q + (1 - q) * B))
    (h₂ : ∀ q' ∈ unitInterval, p * (q' * -b + (1 - q') * V₁) + (1 - p) * (q' + (1 - q') * V₀) ≤
      p * (q * -b + (1 - q) * V₁) + (1 - p) * (q + (1 - q) * V₀)) :
    p * (V₁ + b + 1 - V₀) = 1 - V₀ ∧ q * (A - B + (1 - a)) = A - B := by
  obtain ⟨hp₀, hp₁⟩ := hp
  obtain ⟨hq₀, hq₁⟩ := hq
  have hzero : (0 : ℝ) ∈ unitInterval := ⟨le_rfl, zero_le_one⟩
  have hone : (1 : ℝ) ∈ unitInterval := ⟨zero_le_one, le_rfl⟩
  -- The advantages of no inspection and of a violation.
  set D := (A - B) - q * (A - B + (1 - a)) with hD
  set E := (1 - V₀) - p * (V₁ + b + 1 - V₀) with hE
  have h₁₀ : p * D ≤ 0 := by linarith [h₁ 0 hzero]
  have h₁₁ : 0 ≤ (1 - p) * D := by linarith [h₁ 1 hone]
  have h₂₀ : 0 ≤ q * E := by linarith [h₂ 0 hzero]
  have h₂₁ : (1 - q) * E ≤ 0 := by linarith [h₂ 1 hone]
  have hE₀ : E = 0 := by
    rcases lt_trichotomy E 0 with h | h | h
    · -- There is no violation, so there is no inspection.
      have hq : q = 0 := by nlinarith
      have hD' : 0 < D := by rw [hD, hq]; linarith
      have hp : p = 0 := by nlinarith
      rw [hp] at hE
      linarith
    · exact h
    · -- There is a violation, so there is an inspection.
      have hq : q = 1 := by nlinarith
      have hD' : D < 0 := by rw [hD, hq]; linarith
      have hp : p = 1 := by nlinarith
      rw [hp] at hE
      linarith
  have hp₀' : 0 < p := by
    refine lt_of_le_of_ne hp₀ fun h => ?_
    rw [← h] at hE
    linarith
  have hp₁' : p < 1 := by
    refine lt_of_le_of_ne hp₁ fun h => ?_
    rw [h] at hE
    linarith
  have hD₀ : D = 0 := by
    rcases lt_trichotomy D 0 with h | h | h
    · nlinarith
    · exact h
    · nlinarith
  exact ⟨by linarith, by linarith⟩

/-- **The equilibrium of the inspection game.** Strategies are subgame perfect if and only if both
players use the given probabilities at each stage with some, but not enough inspections left. The
inspector uses the penalty of the inspectee, and the inspectee uses the loss of the inspector.

Reference: Avenhaus, von Stengel & Zamir, *Inspection Games*, in: *Handbook of Game Theory*, vol. 3
(2002), Theorem 4.1. -/
theorem isSubgamePerfect_iff {a : ℝ} (ha : a < 1) (hb : 0 < b) {N M : ℕ} :
    IsSubgamePerfect a b N M σ τ ↔
      ∀ h : List Bool, 0 < M - h.count true → M - h.count true < N - h.length →
        (σ h : ℝ) = inspectProb b (N - h.length) (M - h.count true) ∧
          (τ h : ℝ) = violateProb (-a) (N - h.length) (M - h.count true) 1 := by
  have ha' : -1 < -a := by linarith
  have hb' : -1 < b := by linarith
  constructor
  · intro H
    suffices h : ∀ n, ∀ h : List Bool, N - h.length ≤ n → 0 < M - h.count true →
        M - h.count true < N - h.length →
          (σ h : ℝ) = inspectProb b (N - h.length) (M - h.count true) ∧
            (τ h : ℝ) = violateProb (-a) (N - h.length) (M - h.count true) 1 from
      fun h' => h _ h' le_rfl
    intro n
    induction n with
    | zero => intro h h₁ h₂ h₃; omega
    | succ n ih =>
      intro h hn hm hmn
      rcases Nat.lt_or_eq_of_le hn with hn | hn
      · exact ih h (by omega) hm hmn
      obtain ⟨m, hm'⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
      have hle : m + 1 ≤ n := by omega
      obtain ⟨h₁, h₂⟩ := (TwoPlayerGame.isNashEquilibrium_iff _ _ _).1 (H h)
      -- After this stage, the payoffs do not depend on the own strategy.
      have hI (σ' : LegalStrategy) : gain (-a) σ' τ (n + 1) (m + 1) h =
          σ' h * (τ h * a + (1 - τ h) * value (-a) n m 1) +
            (1 - σ' h) * (τ h + (1 - τ h) * value (-a) n (m + 1) 1) := by
        rw [gain, ite_eq_right (Nat.succ_ne_zero m), ite_eq_right (by omega),
          gain_of_violateProb ha' σ' (N := N) (M := M) n (m + 1 - 1) (true :: h) (by simp; omega)
            (by simp; omega) fun h' h₁ h₂ h₃ => (ih h' h₁ h₂ h₃).2,
          gain_of_violateProb ha' σ' (N := N) (M := M) n (m + 1) (false :: h) (by simp; omega)
            (by simpa using hm') fun h' h₁ h₂ h₃ => (ih h' h₁ h₂ h₃).2, neg_neg]
        rfl
      have hV (τ' : LegalStrategy) : gain b σ τ' (n + 1) (m + 1) h =
          σ h * (τ' h * -b + (1 - τ' h) * value b n m 1) +
            (1 - σ h) * (τ' h + (1 - τ' h) * value b n (m + 1) 1) := by
        rw [gain, ite_eq_right (Nat.succ_ne_zero m), ite_eq_right (by omega),
          gain_of_inspectProb hb' τ' (N := N) (M := M) n (m + 1 - 1) (true :: h) (by simp; omega)
            (by simp; omega) fun h' h₁ h₂ h₃ => (ih h' h₁ h₂ h₃).1,
          gain_of_inspectProb hb' τ' (N := N) (M := M) n (m + 1) (false :: h) (by simp; omega)
            (by simpa using hm') fun h' h₁ h₂ h₃ => (ih h' h₁ h₂ h₃).1]
        rfl
      simp only [continuation, hn, hm', Nat.succ_eq_add_one, neg_le_neg_iff, hI, hV] at h₁ h₂
      have hV₀ : value b n (m + 1) 1 < 1 := by
        obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
        rw [← value_one_zero b n]
        have hmono (k : ℕ) (hk : k + 1 ≤ n + 1) : value b (n + 1) (k + 1) 1 <
            value b (n + 1) 0 1 := by
          induction k with
          | zero => exact value_one_succ_lt hb' (by omega)
          | succ k ih => exact (value_one_succ_lt hb' (by omega)).trans (ih (by omega))
        exact hmono m (by omega)
      obtain ⟨hp, hq⟩ := stage_unique ha (value_one_succ_lt ha' (show m < n by omega)) hV₀
        (value_one_nonneg hb' n m) hb (σ h).2 (τ h).2 (fun p' hp' => h₁ fun _ => ⟨p', hp'⟩)
        fun q' hq' => h₂ fun _ => ⟨q', hq'⟩
      rw [hn, hm']
      constructor
      · rw [Nat.succ_eq_add_one, inspectProb_eq hle]
        have hleg := value_legal hb' hle 1
        have hvio := value_violation hb' hle 0
        rw [value_zero_right, ← hleg] at hvio
        have hpos : 0 < value b n m 1 + b + 1 - value b n (m + 1) 1 := by
          linarith [value_one_nonneg hb' n m]
        refine mul_right_cancel₀ hpos.ne' (hp.trans ?_)
        linarith
      · simp only [violateProb, Nat.succ_eq_add_one, Nat.add_eq_zero_iff, one_ne_zero, and_false,
          ↓reduceIte, Nat.add_sub_cancel, Nat.sub_self, value_zero_right, add_zero]
        have hlt := value_one_succ_lt ha' (show m < n by omega)
        rw [eq_div_iff (by linarith)]
        linarith
  · intro H h
    refine (TwoPlayerGame.isNashEquilibrium_iff _ _ _).2 ⟨fun σ' => ?_, fun τ' => ?_⟩
    · refine neg_le_neg (le_of_eq ?_)
      rw [gain_of_violateProb ha' σ _ _ h rfl rfl fun h' _ h₂ h₃ => (H h' h₂ h₃).2,
        gain_of_violateProb ha' σ' _ _ h rfl rfl fun h' _ h₂ h₃ => (H h' h₂ h₃).2]
    · refine le_of_eq ?_
      change gain b σ τ' _ _ h = gain b σ τ _ _ h
      rw [gain_of_inspectProb hb' τ _ _ h rfl rfl fun h' _ h₂ h₃ => (H h' h₂ h₃).1,
        gain_of_inspectProb hb' τ' _ _ h rfl rfl fun h' _ h₂ h₃ => (H h' h₂ h₃).1]

/-- The payoffs in the equilibrium.

Reference: Avenhaus, von Stengel & Zamir, *Inspection Games*, in: *Handbook of Game Theory*, vol. 3
(2002), equations (4.5) and (4.6). -/
theorem IsSubgamePerfect.payoff_eq {a : ℝ} (ha : a < 1) (hb : 0 < b)
    (h : IsSubgamePerfect a b n m σ τ) :
    (continuation a b n m []).payoff₁ σ τ = -value (-a) n m 1 ∧
      (continuation a b n m []).payoff₂ σ τ = value b n m 1 := by
  have H := (isSubgamePerfect_iff ha hb).1 h
  exact ⟨congrArg _ (gain_of_violateProb (by linarith) σ _ _ [] rfl rfl
    fun h' _ h₂ h₃ => (H h' h₂ h₃).2),
    gain_of_inspectProb (by linarith) τ _ _ [] rfl rfl fun h' _ h₂ h₃ => (H h' h₂ h₃).1⟩

/-- The strategy of the inspector in the equilibrium. -/
@[expose]
noncomputable def announcement (b : ℝ) (n m : ℕ) : LegalStrategy := fun h =>
  Set.projIcc 0 1 zero_le_one (inspectProb b (n - h.length) (m - h.count true))

/-- The strategy of the inspectee in the equilibrium. -/
@[expose]
noncomputable def temptation (a : ℝ) (n m : ℕ) : LegalStrategy := fun h =>
  Set.projIcc 0 1 zero_le_one (violateProb (-a) (n - h.length) (m - h.count true) 1)

/-- The strategy without violations, as long as inspections are left. -/
@[expose]
def legal : LegalStrategy := fun _ => 0

private theorem announcement_eq (hb : 0 ≤ b) (n m : ℕ) (h : List Bool) :
    (announcement b n m h : ℝ) = inspectProb b (n - h.length) (m - h.count true) := by
  rw [announcement, Set.projIcc_of_mem zero_le_one (inspectProb_mem hb _ _)]

private theorem temptation_eq {a : ℝ} (ha : a < 1) {n m : ℕ} {h : List Bool}
    (hm : 0 < m - h.count true) (hmn : m - h.count true < n - h.length) :
    (temptation a n m h : ℝ) = violateProb (-a) (n - h.length) (m - h.count true) 1 := by
  have hmem : violateProb (-a) (n - h.length) (m - h.count true) 1 ∈ Set.Icc (0 : ℝ) 1 := by
    obtain ⟨m', hm'⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    obtain ⟨n', hn'⟩ := Nat.exists_eq_succ_of_ne_zero (show n - h.length ≠ 0 by omega)
    have := value_one_succ_lt (c := -a) (by linarith) (show m' < n' by omega)
    rw [hm', hn']
    simp only [violateProb, Nat.succ_eq_add_one, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      ↓reduceIte, Nat.add_sub_cancel, Nat.sub_self, value_zero_right, add_zero]
    exact ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩
  rw [temptation, Set.projIcc_of_mem zero_le_one hmem]

/-- A subgame-perfect equilibrium exists. -/
theorem isSubgamePerfect_announcement {a : ℝ} (ha : a < 1) (hb : 0 < b) (n m : ℕ) :
    IsSubgamePerfect a b n m (announcement b n m) (temptation a n m) :=
  (isSubgamePerfect_iff ha hb).2 fun h h₁ h₂ =>
    ⟨announcement_eq hb.le n m h, temptation_eq ha h₁ h₂⟩

/-- A higher loss from being caught lowers the gain. -/
private theorem gain_le_gain (h : c ≤ c') (σ τ : LegalStrategy) (n m : ℕ) (l : List Bool) :
    gain c' σ τ n m l ≤ gain c σ τ n m l := by
  induction n generalizing m l with
  | zero => exact le_rfl
  | succ n ih =>
    rw [gain, gain]
    split_ifs
    · exact le_rfl
    · exact le_rfl
    have h₁ := ih (m - 1) (true :: l)
    have h₂ := ih m (false :: l)
    obtain ⟨hp₀, hp₁⟩ := (σ l).2
    obtain ⟨hq₀, hq₁⟩ := (τ l).2
    have hp₁' := sub_nonneg.2 hp₁
    have hq₁' := sub_nonneg.2 hq₁
    gcongr

/-- Without violations, nobody is caught. -/
private theorem gain_legal (c c' : ℝ) (σ : LegalStrategy) (n m : ℕ) (l : List Bool) :
    gain c σ legal n m l = gain c' σ legal n m l := by
  induction n generalizing m l with
  | zero => rfl
  | succ n ih => simp [gain, legal, ih]

private theorem gain_announcement (hb : 0 < b) (τ : LegalStrategy) (n m : ℕ) :
    gain b (announcement b n m) τ n m [] = value b n m 1 :=
  gain_of_inspectProb (by linarith) τ _ _ [] rfl rfl fun h _ _ _ => announcement_eq hb.le n m h

/-- Whatever the inspector announces, the inspectee can get the equilibrium payoff. -/
private theorem value_le_of_isFollowerBestResponse {a : ℝ} (hb : 0 < b)
    (h : (continuation a b n m []).IsFollowerBestResponse σ τ) :
    value b n m 1 ≤ gain b σ τ n m [] := by
  refine le_of_eq_of_le ?_ (h (temptation (-b) n m))
  refine (gain_of_violateProb (by linarith) σ _ _ [] rfl rfl fun h' _ h₂ h₃ => ?_).symm
  rw [temptation_eq (by linarith) h₂ h₃, neg_neg]

private theorem continuous_gain (c : ℝ) (σ : LegalStrategy) (n m : ℕ) (l : List Bool) :
    Continuous fun τ : LegalStrategy => gain c σ τ n m l := by
  induction n generalizing m l with
  | zero => exact continuous_const
  | succ n ih =>
    simp only [gain]
    split_ifs
    · exact continuous_const
    · exact continuous_const
    have h : Continuous fun τ : LegalStrategy => (τ l : ℝ) :=
      continuous_subtype_val.comp (continuous_apply l)
    exact (continuous_const.mul ((h.mul continuous_const).add
      ((continuous_const.sub h).mul (ih _ _)))).add
        (continuous_const.mul (h.add ((continuous_const.sub h).mul (ih _ _))))

/-- Some best reply is the best one for the inspector. -/
private theorem exists_isStackelbergResponse (a b : ℝ) (n m : ℕ) (σ : LegalStrategy) :
    ∃ τ, (continuation a b n m []).IsStackelbergResponse .optimistic σ τ := by
  have h₁ := continuous_gain (-a) σ n m []
  have h₂ := continuous_gain b σ n m []
  obtain ⟨τ₀, -, hτ₀⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty h₂.continuousOn
  have hcompact : IsCompact {τ : LegalStrategy | gain b σ τ₀ n m [] ≤ gain b σ τ n m []} :=
    (isClosed_le continuous_const h₂).isCompact
  obtain ⟨τ, hτ, hmin⟩ := hcompact.exists_isMinOn ⟨τ₀, le_refl (gain b σ τ₀ n m [])⟩ h₁.continuousOn
  refine ⟨τ, fun τ' => (hτ₀ (Set.mem_univ τ')).trans hτ, fun τ' hτ' => neg_le_neg ?_⟩
  exact hmin (hτ' τ₀)

/-- **The best announcement.** If the inspector announces a strategy at the start, then the
equilibrium strategy is optimal, and legal behavior is a best reply. Here the inspectee helps the
inspector in case of a tie.

Reference: Avenhaus, von Stengel & Zamir, *Inspection Games*, in: *Handbook of Game Theory*, vol. 3
(2002), §5.2. The source gives no proof. -/
theorem isStackelbergEquilibrium_announcement {a : ℝ} (ha : 0 < a) (hb : 0 < b) (n m : ℕ) :
    (continuation a b n m []).IsStackelbergEquilibrium .optimistic (announcement b n m) legal := by
  have hbest : (continuation a b n m []).IsFollowerBestResponse (announcement b n m) legal :=
    fun τ => ((gain_announcement hb τ n m).trans (gain_announcement hb legal n m).symm).le
  -- The inspector loses at least what the inspectee gains.
  have hle {σ τ : LegalStrategy} (h : (continuation a b n m []).IsFollowerBestResponse σ τ) :
      (continuation a b n m []).payoff₁ σ τ ≤
        (continuation a b n m []).payoff₁ (announcement b n m) legal := by
    refine neg_le_neg ?_
    refine ((gain_legal (-a) b _ _ _ _).trans (gain_announcement hb legal n m)).trans_le ?_
    exact (value_le_of_isFollowerBestResponse hb h).trans (gain_le_gain (by linarith) σ τ _ _ _)
  refine ⟨⟨hbest, fun τ hτ => hle hτ⟩, fun σ => ?_⟩
  obtain ⟨τ, hτ⟩ := exists_isStackelbergResponse a b n m σ
  exact ⟨τ, hτ, hle hτ.1⟩

/-- Both players' payoffs with the best announcement. The inspectee gets the same as in the
equilibrium. -/
theorem payoff_announcement (a : ℝ) (hb : 0 < b) (n m : ℕ) :
    (continuation a b n m []).payoff₁ (announcement b n m) legal = -value b n m 1 ∧
      (continuation a b n m []).payoff₂ (announcement b n m) legal = value b n m 1 :=
  ⟨congrArg _ ((gain_legal (-a) b _ _ _ _).trans (gain_announcement hb legal n m)),
    gain_announcement hb legal n m⟩

/-- **An announcement helps the inspector.** With some, but not enough inspections, the inspector
gets strictly more than in the equilibrium. -/
theorem IsSubgamePerfect.payoff_lt_announcement {a : ℝ} (ha₀ : 0 < a) (ha : a < 1) (hb : 0 < b)
    (h : IsSubgamePerfect a b n m σ τ) (hm : 0 < m) (hmn : m < n) :
    (continuation a b n m []).payoff₁ σ τ <
      (continuation a b n m []).payoff₁ (announcement b n m) legal := by
  rw [(h.payoff_eq ha hb).1, (payoff_announcement a hb n m).1]
  exact neg_lt_neg (value_one_lt_value_one (by linarith) (by linarith) hm hmn)

end

end GameTheoryLib.SequentialInspection
