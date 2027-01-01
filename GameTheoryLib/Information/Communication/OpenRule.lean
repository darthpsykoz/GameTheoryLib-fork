module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.LeftRightLim

/-!
# A parliament asks a committee

A parliament chooses a policy `p`, and the outcome is `p + t`. Only a committee knows the number
`t`, which is uniform on `[0, 1]`. The parliament wants the outcome `0`, and the committee wants the
outcome `c > 0`. The losses are the squares of the distances.

Under the **open rule**, the committee sends a message, and then the parliament chooses any policy.
So the message is cheap talk, as in the model of Crawford and Sobel. We show a formula for the loss
of the parliament in every equilibrium (`IsOpenRuleEquilibrium.floorLoss_eq`). The loss is at least
`(c - c ^ 2) / 3`, whatever the messages are (`IsOpenRuleEquilibrium.le_floorLoss`).

There are equilibria in which the committee only names one of `N` intervals, if
`2 * N * (N - 1) * c < 1` (`isOpenRuleEquilibrium_partition`). So the committee can say more if both
want similar outcomes.
-/

open Filter MeasureTheory Set Topology

namespace GameTheoryLib

namespace Parliament

public section

variable {M : Type*} {c : ℝ}

/-- The expected loss of the parliament if the policy is `y t` in the state `t`. -/
@[expose] noncomputable def floorLoss (y : ℝ → ℝ) : ℝ := ∫ t in (0 : ℝ)..1, (y t + t) ^ 2

/-- **Equilibrium under the open rule.** The committee sends the message `m t` in the state `t`, and
the parliament chooses the policy `r a` after the message `a`. In each state, no other message is
better for the committee. No other rule for the policies has a smaller expected loss for the
parliament.

Reference: Banks, *Strategic Aspects of Political Systems* (2002), §5. -/
structure IsOpenRuleEquilibrium (c : ℝ) (m : ℝ → M) (r : M → ℝ) : Prop where
  committee : ∀ t ∈ Icc (0 : ℝ) 1, ∀ a, (r (m t) + t - c) ^ 2 ≤ (r a + t - c) ^ 2
  floor : ∀ r' : M → ℝ,
    IntervalIntegrable (fun t => (r' (m t) + t) ^ 2) volume 0 1 →
      floorLoss (fun t => r (m t)) ≤ floorLoss fun t => r' (m t)

section Formula

variable {Y : ℝ → ℝ}

private theorem abs_sub_le (hY : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
    (Y t + t - c) ^ 2 ≤ (Y s + t - c) ^ 2) {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    |-(Y s + s - c) ^ 2 - -(Y t + t - c) ^ 2 - (s - t) * (-2 * (Y t + t - c))| ≤
      |s - t| * (2 * |Y s - Y t| + |s - t|) := by
  have h₁ := hY t ht s hs
  have h₂ := hY s hs t ht
  have h₃ : |s - t| * |s - t| = (s - t) * (s - t) := abs_mul_abs_self _
  have h₄ := neg_abs_le ((s - t) * (Y s - Y t))
  rw [abs_mul] at h₄
  have h₅ : 0 ≤ |s - t| * |Y s - Y t| := by positivity
  refine abs_le.2 ⟨?_, ?_⟩ <;> nlinarith

private theorem formula (hY : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
    (Y t + t - c) ^ 2 ≤ (Y s + t - c) ^ 2) (hanti : Antitone Y)
    (hb : ∀ t, Y 1 ≤ Y t ∧ Y t ≤ Y 0)
    (hfloor : ∀ a b : ℝ, IntervalIntegrable (fun t => (a * Y t + b + t) ^ 2) volume 0 1 →
      floorLoss Y ≤ floorLoss fun t => a * Y t + b) :
    floorLoss Y = (c - c ^ 2 + (Y 1 + 1 - c) ^ 2) / 3 := by
  have i₁ : IntervalIntegrable Y volume 0 1 := hanti.intervalIntegrable
  have i₂ : IntervalIntegrable (fun t => Y t ^ 2) volume 0 1 := by
    have h : Antitone fun t => (Y t - Y 1) ^ 2 := fun s t hst =>
      pow_le_pow_left₀ (sub_nonneg.2 (hb t).1) (sub_le_sub_right (hanti hst) _) 2
    refine ((h.intervalIntegrable.add (i₁.const_mul (2 * Y 1))).sub
      (intervalIntegrable_const (c := Y 1 ^ 2))).congr fun t _ => ?_
    ring
  have i₃ : IntervalIntegrable (fun t => t * Y t) volume 0 1 := i₁.continuousOn_mul (by fun_prop)
  set A := ∫ t in (0 : ℝ)..1, Y t with hA
  set B := ∫ t in (0 : ℝ)..1, Y t ^ 2 with hB
  set C := ∫ t in (0 : ℝ)..1, t * Y t with hC
  have e₁ : ∫ t in (0 : ℝ)..1, t = 1 / 2 := by rw [integral_id]; norm_num
  have e₂ : ∫ t in (0 : ℝ)..1, t ^ 2 = 1 / 3 := by rw [integral_pow]; norm_num
  have j₁ : IntervalIntegrable (fun t : ℝ => t) volume 0 1 :=
    continuous_id.intervalIntegrable _ _
  have j₂ : IntervalIntegrable (fun t : ℝ => t ^ 2) volume 0 1 :=
    (continuous_pow 2).intervalIntegrable _ _
  -- All integrals are combinations of `A`, `B` and `C`.
  have hcomb (u v w x y z : ℝ) :
      IntervalIntegrable (fun t => u * Y t ^ 2 + v * (t * Y t) + w * Y t + x * t ^ 2 + y * t + z)
        volume 0 1 ∧
      ∫ t in (0 : ℝ)..1, (u * Y t ^ 2 + v * (t * Y t) + w * Y t + x * t ^ 2 + y * t + z) =
        u * B + v * C + w * A + x / 3 + y / 2 + z := by
    have k₁ := (i₂.const_mul u).add (i₃.const_mul v)
    have k₂ := k₁.add (i₁.const_mul w)
    have k₃ := k₂.add (j₂.const_mul x)
    have k₄ := k₃.add (j₁.const_mul y)
    refine ⟨k₄.add intervalIntegrable_const, ?_⟩
    rw [intervalIntegral.integral_add k₄ intervalIntegrable_const,
      intervalIntegral.integral_add k₃ (j₁.const_mul y),
      intervalIntegral.integral_add k₂ (j₂.const_mul x),
      intervalIntegral.integral_add k₁ (i₁.const_mul w),
      intervalIntegral.integral_add (i₂.const_mul u) (i₃.const_mul v),
      intervalIntegral.integral_const_mul y (fun t => t), e₁]
    simp only [intervalIntegral.integral_const_mul, e₂, intervalIntegral.integral_const]
    simp only [smul_eq_mul]
    ring
  have hloss (a b : ℝ) : IntervalIntegrable (fun t => (a * Y t + b + t) ^ 2) volume 0 1 ∧
      floorLoss (fun t => a * Y t + b) =
        a ^ 2 * B + 2 * a * C + 2 * a * b * A + 1 / 3 + b + b ^ 2 := by
    have h := hcomb (a ^ 2) (2 * a) (2 * a * b) 1 (2 * b) (b ^ 2)
    have heq : (fun t => (a * Y t + b + t) ^ 2) = fun t => a ^ 2 * Y t ^ 2 + 2 * a * (t * Y t) +
        2 * a * b * Y t + 1 * t ^ 2 + 2 * b * t + b ^ 2 := by
      funext t
      ring
    rw [floorLoss, heq, h.2]
    exact ⟨h.1, by ring⟩
  have hL : floorLoss Y = B + 2 * C + 1 / 3 := by
    have h := (hloss 1 0).2
    simp only [one_mul, add_zero] at h
    rw [h]
    ring
  -- The parliament cannot gain by a shift or by a change of the scale.
  have hA' : A = -1 / 2 := by
    have h := discrim_le_zero (a := 1) (b := 2 * A + 1) (c := 0) fun b => by
      have := hfloor 1 b (hloss 1 b).1
      rw [hL, (hloss 1 b).2] at this
      linarith
    rw [discrim] at h
    nlinarith
  have hBC : B + C = 0 := by
    have h := discrim_le_zero (a := B) (b := 2 * (B + C)) (c := 0) fun b => by
      have := hfloor (1 + b) 0 (hloss (1 + b) 0).1
      rw [hL, (hloss (1 + b) 0).2] at this
      linarith
    rw [discrim] at h
    nlinarith
  -- The loss of the committee as a function of the state.
  let U (t : ℝ) : ℝ := -(Y t + t - c) ^ 2
  have hder : ∀ t ∈ Ioo (0 : ℝ) 1 \ {t | ¬ ContinuousAt Y t},
      HasDerivAt (fun t => t * U t) (1 * U t + t * (-2 * (Y t + t - c))) t := by
    rintro t ⟨ht, hct⟩
    have hct : ContinuousAt Y t := not_not.1 hct
    refine (hasDerivAt_id t).mul (hasDerivAt_iff_isLittleO.2 (Asymptotics.isLittleO_iff.2
      fun e he => ?_))
    have hlim : Tendsto (fun s => 2 * |Y s - Y t| + |s - t|) (𝓝 t) (𝓝 0) := by
      have h : ContinuousAt (fun s => 2 * |Y s - Y t| + |s - t|) t := by fun_prop
      have h' := h.tendsto
      simpa using h'
    filter_upwards [hlim.eventually_lt_const he, Ioo_mem_nhds ht.1 ht.2] with s hs hs'
    rw [Real.norm_eq_abs, Real.norm_eq_abs, smul_eq_mul]
    refine (abs_sub_le hY (Ioo_subset_Icc_self hs') (Ioo_subset_Icc_self ht)).trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right hs.le (abs_nonneg _)
  have hcont : ContinuousOn (fun t => t * U t) (Icc 0 1) := by
    refine continuousOn_id.mul fun t ht => ?_
    refine tendsto_iff_norm_sub_tendsto_zero.2 ?_
    have hlim : Tendsto (fun s => |s - t| * (2 * (Y 0 - Y 1) + |s - t| + 2 * |Y t + t - c|))
        (𝓝[Icc 0 1] t) (𝓝 0) := by
      have h : Continuous fun s => |s - t| * (2 * (Y 0 - Y 1) + |s - t| + 2 * |Y t + t - c|) := by
        fun_prop
      have h' := h.tendsto t
      simp only [sub_self, abs_zero, zero_mul] at h'
      exact h'.mono_left nhdsWithin_le_nhds
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
    filter_upwards [self_mem_nhdsWithin] with s hs
    have h := abs_sub_le hY hs ht
    have h₁ : |Y s - Y t| ≤ Y 0 - Y 1 := abs_le.2
      ⟨by linarith [(hb s).1, (hb t).2], by linarith [(hb s).2, (hb t).1]⟩
    have h₂ := abs_le.1 h
    have h₃ : |(s - t) * (-2 * (Y t + t - c))| = |s - t| * (2 * |Y t + t - c|) := by
      rw [abs_mul, abs_mul]
      norm_num
    have h₄ := abs_le.1 h₃.le
    have h₅ := mul_le_mul_of_nonneg_left h₁ (abs_nonneg (s - t))
    rw [Real.norm_eq_abs]
    refine abs_le.2 ⟨?_, ?_⟩ <;> simp only [U] <;> linarith [h₂.1, h₂.2, h₄.1, h₄.2]
  have hderiv (t : ℝ) : 1 * U t + t * (-2 * (Y t + t - c)) = -1 * Y t ^ 2 + -4 * (t * Y t) +
      2 * c * Y t + -3 * t ^ 2 + 4 * c * t + -c ^ 2 := by
    simp only [U]
    ring
  have hint := hcomb (-1) (-4) (2 * c) (-3) (4 * c) (-c ^ 2)
  have hftc := integral_eq_of_hasDerivAt_off_countable_of_le (fun t => t * U t)
    (fun t => 1 * U t + t * (-2 * (Y t + t - c))) zero_le_one hanti.countable_not_continuousAt
      hcont hder (by simp only [hderiv]; exact hint.1)
  simp only [hderiv] at hftc
  rw [hint.2, hA'] at hftc
  simp only [U] at hftc
  rw [hL]
  linarith

end Formula

namespace IsOpenRuleEquilibrium

variable {m : ℝ → M} {r : M → ℝ}

/-- **The loss of the parliament under the open rule.** In every equilibrium, it only depends on the
outcome in the state `1`.

Reference: Banks, *Strategic Aspects of Political Systems* (2002), §5, for the equilibria with
intervals. The formula is not in the source. -/
theorem floorLoss_eq (h : IsOpenRuleEquilibrium c m r) :
    floorLoss (fun t => r (m t)) = (c - c ^ 2 + (r (m 1) + 1 - c) ^ 2) / 3 := by
  let Y (t : ℝ) : ℝ := r (m (projIcc 0 1 zero_le_one t))
  have hYeq {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : Y t = r (m t) := by
    simp only [Y, projIcc_of_mem zero_le_one ht]
  have hY : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      (Y t + t - c) ^ 2 ≤ (Y s + t - c) ^ 2 := fun s hs t ht => by
    rw [hYeq hs, hYeq ht]
    exact h.committee t ht _
  have hanti' : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, s ≤ t → Y t ≤ Y s := by
    intro s hs t ht hst
    rcases hst.eq_or_lt with rfl | hst
    · exact le_rfl
    · have h₁ := hY s hs t ht
      have h₂ := hY t ht s hs
      have h₃ : (t - s) * (Y t - Y s) ≤ 0 := by nlinarith
      exact sub_nonpos.1 (nonpos_of_mul_nonpos_right h₃ (sub_pos.2 hst))
  have hproj (t : ℝ) : Y t = Y (projIcc 0 1 zero_le_one t) := by
    simp only [Y, projIcc_val]
  have hanti : Antitone Y := fun s t hst => by
    rw [hproj s, hproj t]
    exact hanti' _ (projIcc 0 1 zero_le_one s).2 _ (projIcc 0 1 zero_le_one t).2
      (monotone_projIcc zero_le_one hst)
  have hb (t : ℝ) : Y 1 ≤ Y t ∧ Y t ≤ Y 0 := by
    have hp := (projIcc 0 1 zero_le_one t).2
    rw [hproj t]
    exact ⟨hanti' _ hp 1 (right_mem_Icc.2 zero_le_one) hp.2,
      hanti' 0 (left_mem_Icc.2 zero_le_one) _ hp hp.1⟩
  have hcongr (g : ℝ → ℝ → ℝ) : ∀ t ∈ uIcc (0 : ℝ) 1, g (r (m t)) t = g (Y t) t := fun t ht => by
    rw [hYeq (by rwa [uIcc_of_le zero_le_one] at ht)]
  have hl (a b : ℝ) : floorLoss (fun t => a * r (m t) + b) = floorLoss fun t => a * Y t + b :=
    intervalIntegral.integral_congr (hcongr fun y t => (a * y + b + t) ^ 2)
  have hl₁ : floorLoss (fun t => r (m t)) = floorLoss Y := by simpa using hl 1 0
  rw [hl₁, ← hYeq (right_mem_Icc.2 zero_le_one)]
  refine formula hY hanti hb fun a b hab => ?_
  rw [← hl, ← hl₁]
  refine h.floor (fun x => a * r x + b) (hab.congr fun t ht => ?_)
  exact (hcongr (fun y t => (a * y + b + t) ^ 2) t (uIoc_subset_uIcc ht)).symm

/-- **A lower bound for the loss.** It holds for all equilibria under the open rule, with any kind
of messages. -/
theorem le_floorLoss (h : IsOpenRuleEquilibrium c m r) :
    (c - c ^ 2) / 3 ≤ floorLoss fun t => r (m t) := by
  rw [h.floorLoss_eq]
  have := sq_nonneg (r (m 1) + 1 - c)
  linarith

end IsOpenRuleEquilibrium

section Partition

variable {N : ℕ}

/-- The border `i` of the intervals that the committee can name. There are `N` intervals, and the
border `0` is zero, and the border `N` is one.

Reference: Banks, *Strategic Aspects of Political Systems* (2002), §5. -/
@[expose] noncomputable def border (c : ℝ) (N i : ℕ) : ℝ := i / N + 2 * i * (N - i) * c

/-- The policy of the parliament if the state is in the interval `j`. It leads to the outcome zero
on average. -/
@[expose] noncomputable def intervalPolicy (c : ℝ) (N : ℕ) (j : Fin N) : ℝ :=
  -(border c N j + border c N (j + 1)) / 2

/-- The committee always names an interval that contains the state. -/
@[expose] def NamesInterval (c : ℝ) (N : ℕ) (m : ℝ → Fin N) : Prop :=
  ∀ t ∈ Icc (0 : ℝ) 1, border c N (m t) ≤ t ∧ t ≤ border c N (m t + 1)

theorem border_zero (c : ℝ) (N : ℕ) : border c N 0 = 0 := by simp [border]

theorem border_self (c : ℝ) (hN : N ≠ 0) : border c N N = 1 := by simp [border, hN]

/-- The length of an interval. The intervals get shorter. -/
theorem border_succ_sub (c : ℝ) (N i : ℕ) :
    border c N (i + 1) - border c N i = 1 / N + 2 * (N - 2 * i - 1) * c := by
  simp only [border]
  push_cast
  ring

private theorem border_lt (hc : 0 < c) (hN : 2 * N * (N - 1) * c < 1) {i : ℕ} (hi : i < N) :
    border c N i < border c N (i + 1) := by
  have hN₀ : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  have hi' : (i : ℝ) + 1 ≤ N := by exact_mod_cast hi
  have h₁ : 2 * (N - 1) * c < 1 / N := by
    rw [lt_div_iff₀ hN₀]
    linarith
  have h₂ := border_succ_sub c N i
  nlinarith

private theorem border_mono (hc : 0 < c) (hN : 2 * N * (N - 1) * c < 1) {i j : ℕ} (hij : i ≤ j)
    (hj : j ≤ N) : border c N i ≤ border c N j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hij ih => exact (ih (by omega)).trans (border_lt hc hN (by omega)).le

/-- There is a rule for the messages that always names the right interval. -/
theorem exists_namesInterval (hN₀ : N ≠ 0) : ∃ m : ℝ → Fin N, NamesInterval c N m := by
  have key (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ∃ j : Fin N, border c N j ≤ t ∧ t ≤ border c N (j + 1) := by
    by_contra! h
    have hall : ∀ i ≤ N, border c N i ≤ t := by
      intro i hi
      induction i with
      | zero => exact (border_zero c N).trans_le ht.1
      | succ i ih => exact (h ⟨i, hi⟩ (ih (by omega))).le
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN₀
    have h₁ := h ⟨n, n.lt_succ_self⟩ (hall n n.le_succ)
    rw [border_self c hN₀] at h₁
    exact (h₁.trans_le ht.2).false
  have : Nonempty (Fin N) := ⟨⟨0, Nat.pos_of_ne_zero hN₀⟩⟩
  choose! m hm using key
  exact ⟨m, hm⟩

private theorem namesInterval_eq (hc : 0 < c) (hN : 2 * N * (N - 1) * c < 1) {m : ℝ → Fin N}
    (hm : NamesInterval c N m) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {j : Fin N}
    (h₁ : border c N j < t) (h₂ : t < border c N (j + 1)) : m t = j := by
  obtain ⟨h₃, h₄⟩ := hm t ht
  rcases lt_trichotomy (m t : ℕ) j with h | h | h
  · exact absurd ((h₄.trans (border_mono hc hN h j.2.le)).trans_lt h₁) (lt_irrefl _)
  · exact Fin.ext h
  · exact absurd ((h₂.trans_le (border_mono hc hN h (m t).2.le)).trans_le h₃) (lt_irrefl _)

/-- The loss on one interval for a constant policy. It is smallest if the outcome is zero on
average. -/
theorem integral_outcome_sq (a b p : ℝ) :
    ∫ t in a..b, (p + t) ^ 2 = (b - a) * (p + (a + b) / 2) ^ 2 + (b - a) ^ 3 / 12 := by
  have h := intervalIntegral.integral_comp_add_left (a := a) (b := b) (fun t : ℝ => t ^ 2) p
  rw [h, integral_pow]
  push_cast
  ring

/-- **Cheap talk with intervals.** Let `2 * N * (N - 1) * c < 1`. The committee names one of `N`
intervals, and the parliament chooses the policy that is best for this interval. This is an
equilibrium. So the number of intervals can be large if the two ideal outcomes are close.

Reference: Banks, *Strategic Aspects of Political Systems* (2002), §5, after Crawford and Sobel
(1982). -/
theorem isOpenRuleEquilibrium_partition (hc : 0 < c) (hN₀ : N ≠ 0) (hN : 2 * N * (N - 1) * c < 1)
    {m : ℝ → Fin N} (hm : NamesInterval c N m) :
    IsOpenRuleEquilibrium c m (intervalPolicy c N) where
  committee t ht i := by
    obtain ⟨h₁, h₂⟩ := hm t ht
    set j := m t
    have hpol {i j : ℕ} (hij : i ≤ j) (hj : j < N) :
        -(border c N j + border c N (j + 1)) / 2 ≤ -(border c N i + border c N (i + 1)) / 2 := by
      have := border_mono hc hN hij hj.le
      have := border_mono hc hN (Nat.succ_le_succ hij) hj
      simp only [Nat.succ_eq_add_one] at this
      linarith
    -- The committee is indifferent between two neighbours at the common border.
    have hmid (i : ℕ) : -(border c N i + border c N (i + 1)) / 2 +
        -(border c N (i + 1) + border c N (i + 1 + 1)) / 2 + 2 * border c N (i + 1) = 2 * c := by
      have h₃ := border_succ_sub c N i
      have h₄ := border_succ_sub c N (i + 1)
      push_cast at h₄
      linarith
    simp only [intervalPolicy]
    rcases lt_trichotomy (i : ℕ) j with h | h | h
    · obtain ⟨l, hl⟩ := Nat.exists_eq_add_of_lt h
      have h₃ := hpol (show (i : ℕ) ≤ i + l by omega) (by omega)
      have h₄ := hpol h.le j.2
      have h₅ := hmid (i + l)
      rw [← hl] at h₃ h₅
      have h₆ := mul_nonneg (sub_nonneg.2 h₄) (show 0 ≤ -(border c N i + border c N (i + 1)) / 2 +
        -(border c N j + border c N (j + 1)) / 2 + 2 * t - 2 * c by linarith)
      linarith
    · rw [h]
    · have h₃ := hpol (show (j : ℕ) + 1 ≤ i from h) i.2
      have h₄ := hpol h.le i.2
      have h₅ := hmid j
      have h₆ := mul_nonneg (sub_nonneg.2 h₄) (show 0 ≤ 2 * c - 2 * t -
        -(border c N i + border c N (i + 1)) / 2 - -(border c N j + border c N (j + 1)) / 2 by
          linarith)
      linarith
  floor r' _ := by
    have hsub {j : ℕ} (hj : j < N) : uIcc (border c N j) (border c N (j + 1)) ⊆ uIcc 0 1 := by
      rw [uIcc_of_le (border_lt hc hN hj).le, uIcc_of_le zero_le_one]
      refine Icc_subset_Icc ?_ ?_
      · rw [← border_zero c N]
        exact border_mono hc hN (Nat.zero_le _) hj.le
      · rw [← border_self c hN₀]
        exact border_mono hc hN hj le_rfl
    have hcell (r : Fin N → ℝ) (j : Fin N) :
        EqOn (fun t => (r (m t) + t) ^ 2) (fun t => (r j + t) ^ 2)
          (Ioo (border c N j) (border c N (j + 1))) := by
      intro t ht
      have ht' : t ∈ Icc (0 : ℝ) 1 := by
        have := hsub j.2 (by
          rw [uIcc_of_le (border_lt hc hN j.2).le]
          exact Ioo_subset_Icc_self ht)
        rwa [uIcc_of_le zero_le_one] at this
      simp only [namesInterval_eq hc hN hm ht' ht.1 ht.2]
    have hlen (j : Fin N) : 0 ≤ border c N (j + 1) - border c N j :=
      (sub_pos.2 (border_lt hc hN j.2)).le
    have hloss (r : Fin N → ℝ) : floorLoss (fun t => r (m t)) = ∑ j : Fin N,
        ((border c N (j + 1) - border c N j) * (r j + (border c N j + border c N (j + 1)) / 2) ^ 2 +
          (border c N (j + 1) - border c N j) ^ 3 / 12) := by
      have h := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
        (f := fun t => (r (m t) + t) ^ 2) (a := border c N) (n := N) fun k hk =>
          (Continuous.intervalIntegrable (u := fun t => (r ⟨k, hk⟩ + t) ^ 2) (by fun_prop)
            _ _).congr_uIoo (by
              rw [uIoo_of_le (border_lt hc hN hk).le]
              exact (hcell r ⟨k, hk⟩).symm)
      rw [border_zero, border_self c hN₀, Finset.sum_range] at h
      rw [floorLoss, ← h]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← integral_outcome_sq]
      exact intervalIntegral.integral_congr_Ioo_of_le (border_lt hc hN j.2).le (hcell r j)
    rw [hloss, hloss]
    refine Finset.sum_le_sum fun j _ => add_le_add_left (mul_le_mul_of_nonneg_left ?_ (hlen j)) _
    have : intervalPolicy c N j + (border c N j + border c N (j + 1)) / 2 = 0 := by
      rw [intervalPolicy]
      ring
    rw [this, zero_pow two_ne_zero]
    exact sq_nonneg _

/-- The loss of the parliament if the committee names one of `N` intervals.

Reference: Crawford and Sobel (1982), after Banks, *Strategic Aspects of Political Systems* (2002),
§5. -/
theorem floorLoss_partition (hc : 0 < c) (hN₀ : N ≠ 0) (hN : 2 * N * (N - 1) * c < 1)
    {m : ℝ → Fin N} (hm : NamesInterval c N m) :
    floorLoss (fun t => intervalPolicy c N (m t)) =
      1 / (12 * N ^ 2) + (N ^ 2 - 1) * c ^ 2 / 3 := by
  rw [(isOpenRuleEquilibrium_partition hc hN₀ hN hm).floorLoss_eq]
  have hlast : (m 1 : ℕ) + 1 = N := by
    by_contra! h
    have h₁ := (hm 1 (right_mem_Icc.2 zero_le_one)).2
    have h₂ := border_lt hc hN (show (m 1 : ℕ) + 1 < N by omega)
    have h₃ := border_mono hc hN (show (m 1 : ℕ) + 1 + 1 ≤ N by omega) le_rfl
    rw [border_self c hN₀] at h₃
    linarith
  have hlast' : ((m 1 : ℕ) : ℝ) = N - 1 := by
    rw [eq_sub_iff_add_eq]
    exact_mod_cast hlast
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN₀
  rw [intervalPolicy, hlast, border_self c hN₀, border, hlast']
  field_simp
  ring

end Partition

end

end Parliament

end GameTheoryLib
