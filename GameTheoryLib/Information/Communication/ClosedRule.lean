module

public import GameTheoryLib.Information.Communication.OpenRule

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Why a parliament gives power to a committee

Under the **closed rule**, the parliament cannot change the proposal of the committee. It can only
accept it, or reject it. If it rejects the proposal, then the old policy `s` stays. So the
parliament has less power than under the open rule.

But if both want similar outcomes, then the closed rule is better for the parliament. The committee
knows more, and now it can use this knowledge. In the equilibrium of Gilligan and Krehbiel, the
outcome is mostly the ideal outcome of the committee, and this is close to the one of the
parliament. Under the open rule, the messages of the committee are not precise. We compare the
equilibrium under the closed rule with all equilibria under the open rule.
-/

open MeasureTheory Set

namespace GameTheoryLib

namespace Parliament

public section

universe u

variable {c s : ℝ}

/-- The policy after the proposal `a`. If the proposal is not accepted, then the old policy `s`
stays. -/
@[expose] noncomputable def closedPolicy (s : ℝ) (accept : Set ℝ) (a : ℝ) : ℝ :=
  open Classical in if a ∈ accept then a else s

/-- **Equilibrium under the closed rule.** The committee proposes the policy `p t` in the state `t`,
and the parliament accepts the proposals in the set `accept`. In each state, no other proposal is
better for the committee. No other set has a smaller expected loss for the parliament. After each
proposal, also after an unexpected one, the decision is best for some belief about the state. Here
`T` is the mean of this belief.

Reference: Banks, *Strategic Aspects of Political Systems* (2002), §5. -/
structure IsClosedRuleEquilibrium (c s : ℝ) (p : ℝ → ℝ) (accept : Set ℝ) : Prop where
  committee : ∀ t ∈ Icc (0 : ℝ) 1, ∀ a,
    (closedPolicy s accept (p t) + t - c) ^ 2 ≤ (closedPolicy s accept a + t - c) ^ 2
  floor : ∀ accept' : Set ℝ,
    IntervalIntegrable (fun t => (closedPolicy s accept' (p t) + t) ^ 2) volume 0 1 →
      floorLoss (fun t => closedPolicy s accept (p t)) ≤
        floorLoss fun t => closedPolicy s accept' (p t)
  belief : ∀ a, ∃ T ∈ Icc (0 : ℝ) 1,
    (a ∈ accept → (a + T) ^ 2 ≤ (s + T) ^ 2) ∧ (a ∉ accept → (s + T) ^ 2 ≤ (a + T) ^ 2)

/-- The proposals of the committee. In most states, it proposes its ideal policy. In some states,
it proposes the compromise `s + 4 * c`, or a policy that is rejected.

Reference: Banks, *Strategic Aspects of Political Systems* (2002), §5. -/
@[expose] noncomputable def proposal (c s t : ℝ) : ℝ :=
  if t ≤ -s - 3 * c then c - t
  else if t ≤ -s - c then s + 4 * c
  else if t < c - s then s + 2 * c
  else c - t

/-- The proposals that the parliament accepts. -/
@[expose] def accepted (c s : ℝ) : Set ℝ := Icc (c - 1) s ∪ Icc (s + 4 * c) c

private theorem closedPolicy_mem {A : Set ℝ} {a : ℝ} (h : a ∈ A) : closedPolicy s A a = a := by
  simp [closedPolicy, h]

private theorem closedPolicy_notMem {A : Set ℝ} {a : ℝ} (h : a ∉ A) : closedPolicy s A a = s := by
  simp [closedPolicy, h]

private theorem closedPolicy_eq_or (A : Set ℝ) (a : ℝ) :
    closedPolicy s A a = a ∨ closedPolicy s A a = s := by
  by_cases h : a ∈ A
  · exact .inl (closedPolicy_mem h)
  · exact .inr (closedPolicy_notMem h)

/-- The final policies in the four parts of the state space. -/
private theorem policy_eq (hc : 0 < c) (hs : 3 * c ≤ -s) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    closedPolicy s (accepted c s) (proposal c s t) =
      if t ≤ -s - 3 * c then c - t else if t ≤ -s - c then s + 4 * c
        else if t < c - s then s else c - t := by
  obtain ⟨h₀, h₁⟩ := ht
  rw [proposal]
  split_ifs with h₂ h₃ h₄
  · exact closedPolicy_mem (.inr ⟨by linarith, by linarith⟩)
  · exact closedPolicy_mem (.inr ⟨le_rfl, by linarith⟩)
  · refine closedPolicy_notMem ?_
    rintro (h | h)
    · linarith [h.2]
    · linarith [h.1]
  · exact closedPolicy_mem (.inl ⟨by linarith, by linarith⟩)

private theorem closedPolicy_accepted (a : ℝ) :
    closedPolicy s (accepted c s) a ≤ s ∨ s + 4 * c ≤ closedPolicy s (accepted c s) a := by
  by_cases h : a ∈ accepted c s
  · rw [closedPolicy_mem h]
    exact h.imp And.right And.left
  · exact .inl (closedPolicy_notMem h).le

/-- The expected loss of the parliament in the equilibrium. In most states, the outcome is `c`, and
this gives `c ^ 2`.

Reference: Banks, *Strategic Aspects of Political Systems* (2002), §5. -/
theorem floorLoss_closedRule (hc : 0 < c) (hs : 3 * c ≤ -s) (hs₁ : c - s ≤ 1) :
    floorLoss (fun t => closedPolicy s (accepted c s) (proposal c s t)) =
      c ^ 2 + 16 * c ^ 3 / 3 := by
  set f : ℝ → ℝ := fun t => (closedPolicy s (accepted c s) (proposal c s t) + t) ^ 2 with hf
  have e₁ : EqOn (fun _ => c ^ 2) f (Ioo 0 (-s - 3 * c)) := by
    intro t ht
    simp only [hf]
    rw [policy_eq hc hs ⟨ht.1.le, by linarith [ht.2]⟩, ite_eq_left ht.2.le]
    ring
  have e₂ : EqOn (fun t => (s + 4 * c + t) ^ 2) f (Ioo (-s - 3 * c) (-s - c)) := by
    intro t ht
    simp only [hf]
    rw [policy_eq hc hs ⟨by linarith [ht.1], by linarith [ht.2]⟩, ite_eq_right ht.1.not_ge,
      ite_eq_left ht.2.le]
  have e₃ : EqOn (fun t => (s + t) ^ 2) f (Ioo (-s - c) (c - s)) := by
    intro t ht
    simp only [hf]
    rw [policy_eq hc hs ⟨by linarith [ht.1], by linarith [ht.2]⟩,
      ite_eq_right (by linarith [ht.1]), ite_eq_right ht.1.not_ge, ite_eq_left ht.2]
  have e₄ : EqOn (fun _ => c ^ 2) f (Ioo (c - s) 1) := by
    intro t ht
    simp only [hf]
    rw [policy_eq hc hs ⟨by linarith [ht.1], ht.2.le⟩, ite_eq_right (by linarith [ht.1]),
      ite_eq_right (by linarith [ht.1]), ite_eq_right ht.1.not_gt]
    ring
  have l₁ : 0 ≤ -s - 3 * c := by linarith
  have l₂ : -s - 3 * c ≤ -s - c := by linarith
  have l₃ : -s - c ≤ c - s := by linarith
  have key {g : ℝ → ℝ} (hg : Continuous g) {a b : ℝ} (hab : a ≤ b) (h : EqOn g f (Ioo a b)) :
      IntervalIntegrable f volume a b :=
    (hg.intervalIntegrable a b).congr_uIoo (by rwa [uIoo_of_le hab])
  have i₁ := key continuous_const l₁ e₁
  have i₂ := key (by fun_prop) l₂ e₂
  have i₃ := key (by fun_prop) l₃ e₃
  have i₄ := key continuous_const hs₁ e₄
  rw [floorLoss, ← intervalIntegral.integral_add_adjacent_intervals ((i₁.trans i₂).trans i₃) i₄,
    ← intervalIntegral.integral_add_adjacent_intervals (i₁.trans i₂) i₃,
    ← intervalIntegral.integral_add_adjacent_intervals i₁ i₂,
    ← intervalIntegral.integral_congr_Ioo_of_le l₁ e₁,
    ← intervalIntegral.integral_congr_Ioo_of_le l₂ e₂,
    ← intervalIntegral.integral_congr_Ioo_of_le l₃ e₃,
    ← intervalIntegral.integral_congr_Ioo_of_le hs₁ e₄, integral_outcome_sq, integral_outcome_sq,
    intervalIntegral.integral_const, intervalIntegral.integral_const, smul_eq_mul, smul_eq_mul]
  ring

/-- No other set of accepted proposals has a smaller loss. -/
private theorem le_floorLoss_closedRule (hc : 0 < c) (hs : 3 * c ≤ -s) (hs₁ : c - s ≤ 1)
    (A : Set ℝ)
    (hA : IntervalIntegrable (fun t => (closedPolicy s A (proposal c s t) + t) ^ 2) volume 0 1) :
    c ^ 2 + 16 * c ^ 3 / 3 ≤ floorLoss (fun t => closedPolicy s A (proposal c s t)) := by
  set f : ℝ → ℝ := fun t => (closedPolicy s A (proposal c s t) + t) ^ 2 with hf
  have l₁ : 0 ≤ -s - 3 * c := by linarith
  have l₂ : -s - 3 * c ≤ -s - c := by linarith
  have l₃ : -s - c ≤ c - s := by linarith
  have sub {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) : IntervalIntegrable f volume a b :=
    hA.mono_set (by
      rw [uIcc_of_le hab, uIcc_of_le zero_le_one]
      exact Icc_subset_Icc ha hb)
  have i₁ := sub le_rfl l₁ (by linarith)
  have i₂ := sub l₁ l₂ (by linarith)
  have i₃ := sub (l₁.trans l₂) l₃ hs₁
  have i₄ := sub ((l₁.trans l₂).trans l₃) hs₁ le_rfl
  have b₁ : (-s - 3 * c) * c ^ 2 ≤ ∫ t in (0 : ℝ)..(-s - 3 * c), f t := by
    have h := intervalIntegral.integral_mono_on l₁
      (intervalIntegrable_const (μ := volume) (c := c ^ 2)) i₁ fun t ht => by
        simp only [hf, proposal, ite_eq_left ht.2]
        rcases closedPolicy_eq_or (s := s) A (c - t) with h | h <;> rw [h]
        · exact le_of_eq (by ring)
        · nlinarith [ht.2]
    rw [intervalIntegral.integral_const, smul_eq_mul] at h
    linarith
  have b₄ : (1 - (c - s)) * c ^ 2 ≤ ∫ t in (c - s)..1, f t := by
    have h := intervalIntegral.integral_mono_on hs₁
      (intervalIntegrable_const (μ := volume) (c := c ^ 2)) i₄ fun t ht => by
        have h₁ : ¬t ≤ -s - 3 * c := by linarith [ht.1]
        have h₂ : ¬t ≤ -s - c := by linarith [ht.1]
        simp only [hf, proposal, ite_eq_right h₁, ite_eq_right h₂, ite_eq_right ht.1.not_gt]
        rcases closedPolicy_eq_or (s := s) A (c - t) with h | h <;> rw [h]
        · exact le_of_eq (by ring)
        · nlinarith [ht.1]
    rwa [intervalIntegral.integral_const, smul_eq_mul] at h
  have b₂ : 26 * c ^ 3 / 3 ≤ ∫ t in (-s - 3 * c)..(-s - c), f t := by
    have h : EqOn f (fun t => (closedPolicy s A (s + 4 * c) + t) ^ 2)
        (Ioo (-s - 3 * c) (-s - c)) := fun t ht => by
      simp only [hf, proposal, ite_eq_right ht.1.not_ge, ite_eq_left ht.2.le]
    rw [intervalIntegral.integral_congr_Ioo_of_le l₂ h, integral_outcome_sq]
    rcases closedPolicy_eq_or (s := s) A (s + 4 * c) with h | h <;> rw [h] <;>
      exact le_of_eq (by ring)
  have b₃ : 2 * c ^ 3 / 3 ≤ ∫ t in (-s - c)..(c - s), f t := by
    have h : EqOn f (fun t => (closedPolicy s A (s + 2 * c) + t) ^ 2)
        (Ioo (-s - c) (c - s)) := fun t ht => by
      have h₁ : ¬t ≤ -s - 3 * c := by linarith [ht.1]
      simp only [hf, proposal, ite_eq_right h₁, ite_eq_right ht.1.not_ge, ite_eq_left ht.2]
    rw [intervalIntegral.integral_congr_Ioo_of_le l₃ h, integral_outcome_sq]
    rcases closedPolicy_eq_or (s := s) A (s + 2 * c) with h | h <;> rw [h]
    · have := pow_pos hc 3
      linarith
    · exact le_of_eq (by ring)
  rw [floorLoss, ← intervalIntegral.integral_add_adjacent_intervals ((i₁.trans i₂).trans i₃) i₄,
    ← intervalIntegral.integral_add_adjacent_intervals (i₁.trans i₂) i₃,
    ← intervalIntegral.integral_add_adjacent_intervals i₁ i₂]
  linarith

/-- **The equilibrium of Gilligan and Krehbiel under the closed rule.** The old policy `s` must not
be too close to the best policies of the two extreme states.

Reference: Banks, *Strategic Aspects of Political Systems* (2002), §5, after Gilligan and Krehbiel
(1987). -/
theorem isClosedRuleEquilibrium (hc : 0 < c) (hs : 3 * c ≤ -s) (hs₁ : c - s ≤ 1) :
    IsClosedRuleEquilibrium c s (proposal c s) (accepted c s) where
  committee t ht a := by
    have h := closedPolicy_accepted (c := c) (s := s) a
    rw [policy_eq hc hs ht]
    set b := closedPolicy s (accepted c s) a
    split_ifs with h₁ h₂ h₃
    · exact (le_of_eq (by ring)).trans (sq_nonneg (b + t - c))
    · rw [sq_le_sq, abs_of_nonneg (by linarith), le_abs]
      rcases h with h | h
      · exact .inr (by linarith)
      · exact .inl (by linarith)
    · rw [sq_le_sq, abs_of_nonpos (by linarith), le_abs]
      rcases h with h | h
      · exact .inr (by linarith)
      · exact .inl (by linarith)
    · exact (le_of_eq (by ring)).trans (sq_nonneg (b + t - c))
  floor A hA := (floorLoss_closedRule hc hs hs₁).trans_le (le_floorLoss_closedRule hc hs hs₁ A hA)
  belief a := by
    by_cases ha : a ∈ accepted c s
    · refine ⟨c - a, ?_, fun _ => ?_, fun h => absurd ha h⟩
      · rcases ha with h | h
        · exact ⟨by linarith [h.2], by linarith [h.1]⟩
        · exact ⟨by linarith [h.2], by linarith [h.1]⟩
      · rcases ha with h | h
        · nlinarith [h.2]
        · nlinarith [h.1]
    · rcases lt_or_ge a (c - 1) with h₁ | h₁
      · exact ⟨0, ⟨le_rfl, zero_le_one⟩, fun h => absurd h ha, fun _ => by nlinarith⟩
      rcases lt_or_ge c a with h₂ | h₂
      · exact ⟨1, ⟨zero_le_one, le_rfl⟩, fun h => absurd h ha, fun _ => by nlinarith⟩
      · refine ⟨-s, ⟨by linarith, by linarith⟩, fun h => absurd h ha, fun _ => ?_⟩
        rw [add_neg_cancel, zero_pow two_ne_zero]
        exact sq_nonneg _

/-- **The closed rule is better for the parliament.** If the two ideal outcomes are close, then the
equilibrium under the closed rule has a smaller loss than every equilibrium under the open rule.

Reference: Banks, *Strategic Aspects of Political Systems* (2002), §5, after Gilligan and Krehbiel
(1987). -/
theorem IsOpenRuleEquilibrium.closedRule_lt {M : Type*} {m : ℝ → M} {r : M → ℝ}
    (h : IsOpenRuleEquilibrium c m r) (hc : 0 < c) (hc₁ : 16 * c ^ 2 + 4 * c < 1)
    (hs : 3 * c ≤ -s) (hs₁ : c - s ≤ 1) :
    floorLoss (fun t => closedPolicy s (accepted c s) (proposal c s t)) <
      floorLoss fun t => r (m t) := by
  rw [floorLoss_closedRule hc hs hs₁]
  refine lt_of_lt_of_le ?_ h.le_floorLoss
  nlinarith [mul_pos hc (sub_pos.2 hc₁)]

/-- **The theorem of Gilligan and Krehbiel.** For every old policy `s` between `-1` and `0`, the
closed rule is better for the parliament if the ideal outcome `c` of the committee is close enough
to zero.

Reference: Banks, *Strategic Aspects of Political Systems* (2002), §5, after Gilligan and Krehbiel
(1987). -/
theorem exists_closedRule_lt (hs₀ : s < 0) (hs₁ : -1 < s) : ∃ δ > 0, ∀ c, 0 < c → c < δ →
    IsClosedRuleEquilibrium c s (proposal c s) (accepted c s) ∧
      ∀ (M : Type u) (m : ℝ → M) (r : M → ℝ), IsOpenRuleEquilibrium c m r →
        floorLoss (fun t => closedPolicy s (accepted c s) (proposal c s t)) <
          floorLoss fun t => r (m t) := by
  refine ⟨min (-s / 3) (min (1 + s) (1 / 8)), by simp; constructor <;> linarith,
    fun c hc h => ?_⟩
  obtain ⟨h₁, h₂, h₃⟩ : c < -s / 3 ∧ c < 1 + s ∧ c < 1 / 8 := by simpa using h
  refine ⟨isClosedRuleEquilibrium hc (by linarith) (by linarith), fun M m r hr => ?_⟩
  exact hr.closedRule_lt hc (by nlinarith) (by linarith) (by linarith)

end

end Parliament

end GameTheoryLib
