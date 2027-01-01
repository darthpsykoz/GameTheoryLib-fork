module

public import GameTheoryLib.Information.Bayesian.Jury
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Juries that must agree

In many countries, all jurors must agree before a defendant is convicted. This should protect
innocent defendants. But a vote for conviction only matters if all others vote for it, too. This is
strong evidence that the defendant is guilty. So jurors also vote for conviction if their own signal
says that the defendant is innocent.

We look at equilibria in which all jurors have the same strategy and the votes depend on the
signals. There is exactly one. In a large jury, the probabilities of both errors do not vanish. This
is a theorem of Feddersen and Pesendorfer. With the majority rule, both errors vanish.
-/

open Finset Function Filter Topology

namespace GameTheoryLib

namespace Jury

public section

variable {N : Type*} [Fintype N] [DecidableEq N] {q : ℝ} {m : ℕ} {x : Bool → unitInterval}

/-- If the jury has `m + 1` members, then the other `m` votes for conviction are `evidenceRatio q m`
times more likely for each of them if the defendant is guilty. -/
@[expose] noncomputable def evidenceRatio (q : ℝ) (m : ℕ) : ℝ := (q / (1 - q)) ^ (m : ℝ)⁻¹

/-- The probability of a vote for conviction after a signal for innocence, in a jury with `m + 1`
members that must agree.

Reference: Banks, *Strategic Aspects of Political Systems* (2002), Proposition 12. -/
@[expose] noncomputable def unanimityVote (q : ℝ) (m : ℕ) : ℝ :=
  (q - evidenceRatio q m * (1 - q)) / (evidenceRatio q m * q - (1 - q))

private theorem one_lt_odds (hq : 1 / 2 < q) (hq₁ : q < 1) : 1 < q / (1 - q) :=
  (one_lt_div (sub_pos.2 hq₁)).2 (by linarith)

theorem evidenceRatio_pow (hq : 1 / 2 < q) (hq₁ : q < 1) (hm : m ≠ 0) :
    evidenceRatio q m ^ m = q / (1 - q) :=
  Real.rpow_inv_natCast_pow (one_pos.trans (one_lt_odds hq hq₁)).le hm

theorem one_lt_evidenceRatio (hq : 1 / 2 < q) (hq₁ : q < 1) (hm : m ≠ 0) :
    1 < evidenceRatio q m :=
  Real.one_lt_rpow (one_lt_odds hq hq₁) (inv_pos.2 (Nat.cast_pos.2 (Nat.pos_of_ne_zero hm)))

private theorem denominator_pos (hq : 1 / 2 < q) (hq₁ : q < 1) (hm : m ≠ 0) :
    0 < evidenceRatio q m * q - (1 - q) := by
  nlinarith [one_lt_evidenceRatio hq hq₁ hm]

theorem unanimityVote_nonneg (hq : 1 / 2 < q) (hq₁ : q < 1) (hm : m ≠ 0) :
    0 ≤ unanimityVote q m := by
  have h : evidenceRatio q m ≤ q / (1 - q) :=
    (le_self_pow₀ (one_lt_evidenceRatio hq hq₁ hm).le hm).trans_eq (evidenceRatio_pow hq hq₁ hm)
  exact div_nonneg (sub_nonneg.2 ((le_div_iff₀ (sub_pos.2 hq₁)).1 h))
    (denominator_pos hq hq₁ hm).le

/-- With at least three jurors, a juror sometimes votes for conviction against the own signal. -/
theorem unanimityVote_pos (hq : 1 / 2 < q) (hq₁ : q < 1) (hm : 1 < m) : 0 < unanimityVote q m := by
  have hm₀ : m ≠ 0 := by omega
  have h : evidenceRatio q m < q / (1 - q) :=
    (lt_self_pow₀ (one_lt_evidenceRatio hq hq₁ hm₀) hm).trans_eq (evidenceRatio_pow hq hq₁ hm₀)
  exact div_pos (sub_pos.2 ((lt_div_iff₀ (sub_pos.2 hq₁)).1 h)) (denominator_pos hq hq₁ hm₀)

theorem unanimityVote_lt_one (hq : 1 / 2 < q) (hq₁ : q < 1) (hm : m ≠ 0) :
    unanimityVote q m < 1 := by
  rw [unanimityVote, div_lt_one (denominator_pos hq hq₁ hm)]
  linarith [one_lt_evidenceRatio hq hq₁ hm]

private theorem convictionProb_symm (hN : Fintype.card N = m + 1) (x : Bool → unitInterval)
    (s : Bool) : convictionProb q (m + 1) (fun _ : N => x) s = voteProb q x s ^ (m + 1) := by
  rw [← hN, convictionProb_card, Finset.prod_const, Finset.card_univ]

private theorem convictionProb_deviate (hN : Fintype.card N = m + 1) (x z : Bool → unitInterval)
    (i : N) (s : Bool) : convictionProb q (m + 1) (update (fun _ : N => x) i z) s =
      voteProb q z s * voteProb q x s ^ m := by
  rw [← hN, convictionProb_card, ← Finset.mul_prod_erase _ _ (mem_univ i), update_self]
  congr 1
  rw [Finset.prod_congr rfl fun j hj => by rw [update_of_ne (Finset.ne_of_mem_erase hj)],
    Finset.prod_const, Finset.card_erase_of_mem (mem_univ i), Finset.card_univ, hN,
    Nat.add_sub_cancel]

/-- The condition for an equilibrium. The two factors are the advantages of a vote for conviction
after the two signals, up to one factor. -/
private theorem isNashEquilibrium_iff (hN : Fintype.card N = m + 1) :
    (game N q (m + 1)).IsNashEquilibrium (fun _ => x) ↔ ∀ a b : unitInterval,
      a * (q * voteProb q x true ^ m - (1 - q) * voteProb q x false ^ m) +
        b * ((1 - q) * voteProb q x true ^ m - q * voteProb q x false ^ m) ≤
      x true * (q * voteProb q x true ^ m - (1 - q) * voteProb q x false ^ m) +
        x false * ((1 - q) * voteProb q x true ^ m - q * voteProb q x false ^ m) := by
  have : Nonempty N := Fintype.card_pos_iff.1 (by omega)
  have key (z : Bool → unitInterval) (i : N) :
      (game N q (m + 1)).payoff (StrategicGame.deviate (fun _ => x) i z) i ≤
        (game N q (m + 1)).payoff (fun _ => x) i ↔
      z true * (q * voteProb q x true ^ m - (1 - q) * voteProb q x false ^ m) +
        z false * ((1 - q) * voteProb q x true ^ m - q * voteProb q x false ^ m) ≤
      x true * (q * voteProb q x true ^ m - (1 - q) * voteProb q x false ^ m) +
        x false * ((1 - q) * voteProb q x true ^ m - q * voteProb q x false ^ m) := by
    change (convictionProb q (m + 1) (update (fun _ : N => x) i z) true + (1 -
      convictionProb q (m + 1) (update (fun _ : N => x) i z) false)) / 2 ≤
        (convictionProb q (m + 1) (fun _ : N => x) true + (1 -
          convictionProb q (m + 1) (fun _ : N => x) false)) / 2 ↔ _
    rw [convictionProb_deviate hN, convictionProb_deviate hN, convictionProb_symm hN,
      convictionProb_symm hN, pow_succ', pow_succ']
    generalize voteProb q x true ^ m = A
    generalize voteProb q x false ^ m = B
    simp only [voteProb_eq, Bool.not_true, Bool.not_false]
    constructor <;> intro h <;> linarith
  constructor
  · intro h a b
    obtain ⟨i⟩ := this
    simpa using (key (fun t => if t then a else b) i).1 (h i _)
  · exact fun h i z => (key z i).2 (h _ _)

/-- **The equilibrium under unanimity.** The jury has `m + 1` members, with `m ≥ 1`, and all of them
must agree for a conviction. There is exactly one equilibrium in which all jurors have the same
strategy and the votes depend on the signals. A juror with a signal for guilt votes for conviction.
A juror with a signal for innocence does this with the probability `unanimityVote q m`.

Reference: Banks, *Strategic Aspects of Political Systems* (2002), Proposition 12(a), after
Feddersen and Pesendorfer (1998). -/
theorem isNashEquilibrium_unanimity_iff (hq : 1 / 2 < q) (hq₁ : q < 1) (hm : m ≠ 0)
    (hN : Fintype.card N = m + 1) :
    (game N q (m + 1)).IsNashEquilibrium (fun _ => x) ∧ x true ≠ x false ↔
      x true = 1 ∧ (x false : ℝ) = unanimityVote q m := by
  have hq₀ : 0 < q := by linarith
  have hq' : 0 < 1 - q := sub_pos.2 hq₁
  have hr := one_lt_evidenceRatio hq hq₁ hm
  have hrm := evidenceRatio_pow hq hq₁ hm
  have hD := denominator_pos hq hq₁ hm
  have hV := voteProb_eq q x true
  have hW := voteProb_eq q x false
  have hV₀ := (voteProb_mem hq₀.le hq₁.le x true).1
  have hW₀ := (voteProb_mem hq₀.le hq₁.le x false).1
  rw [isNashEquilibrium_iff hN]
  simp only [Bool.not_true, Bool.not_false] at hV hW
  set V := voteProb q x true
  set W := voteProb q x false
  have ht := (x true).2
  have hf := (x false).2
  -- After a signal for innocence, both votes are equally good if and only if `V = r * W`.
  have hzero : (1 - q) * V ^ m - q * W ^ m = 0 ↔ V = evidenceRatio q m * W := by
    rw [← pow_left_inj₀ hV₀ (mul_nonneg (one_pos.trans hr).le hW₀) hm, mul_pow, hrm,
      sub_eq_zero, div_mul_eq_mul_div, eq_div_iff hq'.ne', mul_comm (V ^ m)]
  have hsol (h₁ : x true = 1) : V = evidenceRatio q m * W ↔ (x false : ℝ) = unanimityVote q m := by
    rw [hV, hW, h₁, unanimityVote, eq_div_iff hD.ne', Set.Icc.coe_one]
    constructor <;> intro h <;> linarith
  constructor
  · rintro ⟨h, hne⟩
    have hne' : (x true : ℝ) ≠ x false := fun h => hne (Subtype.ext h)
    rcases hne'.lt_or_gt with hlt | hlt
    · have hVW : V < W := by rw [hV, hW]; nlinarith
      have hpow := pow_lt_pow_left₀ hVW hV₀ hm
      have h₁ := h (x true) 0
      simp only [Set.Icc.coe_zero, zero_mul, add_zero, le_add_iff_nonneg_right] at h₁
      have : (1 - q) * V ^ m - q * W ^ m < 0 := by nlinarith [pow_nonneg hV₀ m]
      nlinarith [ht.1]
    · have hVW : W < V := by rw [hV, hW]; nlinarith
      have hpow := pow_lt_pow_left₀ hVW hW₀ hm
      have h₁ := h 1 (x false)
      simp only [Set.Icc.coe_one, one_mul, add_le_add_iff_right] at h₁
      have hpos : 0 < q * V ^ m - (1 - q) * W ^ m := by nlinarith [pow_nonneg hW₀ m]
      have hxt : x true = 1 := Subtype.ext (ht.2.antisymm
        (le_of_mul_le_mul_right ((one_mul _).trans_le h₁) hpos))
      refine ⟨hxt, (hsol hxt).1 (hzero.1 ?_)⟩
      have h₂ := h (x true) 1
      simp only [Set.Icc.coe_one, one_mul, add_le_add_iff_left] at h₂
      rw [hxt, Set.Icc.coe_one] at hlt
      have hle : (1 - q) * V ^ m - q * W ^ m ≤ 0 := by nlinarith
      refine hle.antisymm ?_
      rcases hf.1.eq_or_lt with h₀ | h₀
      · -- If this juror never votes for conviction, then the evidence of the others is too strong.
        have hVq : V = q := by rw [hV, hxt, ← h₀]; simp
        have hWq : W = 1 - q := by rw [hW, hxt, ← h₀]; simp
        obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
        have := pow_le_pow_left₀ hq'.le (by linarith : 1 - q ≤ q) j
        rw [hVq, hWq, pow_succ, pow_succ]
        nlinarith [mul_nonneg (mul_nonneg hq₀.le hq'.le) (sub_nonneg.2 this)]
      · have h₃ := h (x true) 0
        simp only [Set.Icc.coe_zero, zero_mul, add_zero, le_add_iff_nonneg_right] at h₃
        exact (mul_nonneg_iff_of_pos_left h₀).1 h₃
  · rintro ⟨h₁, h₂⟩
    have h₀ := hzero.2 ((hsol h₁).2 h₂)
    refine ⟨fun a b => ?_, fun h => ?_⟩
    · rw [h₀, mul_zero, mul_zero, add_zero, add_zero, h₁, Set.Icc.coe_one]
      refine mul_le_mul_of_nonneg_right a.2.2 ?_
      have := pow_nonneg hW₀ m
      have := pow_nonneg hV₀ m
      have h₃ : q * W ^ m = (1 - q) * V ^ m := (sub_eq_zero.1 h₀).symm
      nlinarith
    · have := unanimityVote_lt_one hq hq₁ hm
      rw [← h₂, ← h, h₁, Set.Icc.coe_one] at this
      exact lt_irrefl _ this

/-- The equilibrium exists. -/
theorem existsUnique_isNashEquilibrium_unanimity (hq : 1 / 2 < q) (hq₁ : q < 1) (hm : m ≠ 0)
    (hN : Fintype.card N = m + 1) :
    ∃! x : Bool → unitInterval,
      (game N q (m + 1)).IsNashEquilibrium (fun _ => x) ∧ x true ≠ x false := by
  refine ⟨fun t => if t then 1 else ⟨unanimityVote q m, unanimityVote_nonneg hq hq₁ hm,
    (unanimityVote_lt_one hq hq₁ hm).le⟩,
      (isNashEquilibrium_unanimity_iff hq hq₁ hm hN).2 ⟨by simp, by simp⟩, fun y hy => ?_⟩
  obtain ⟨h₁, h₂⟩ := (isNashEquilibrium_unanimity_iff hq hq₁ hm hN).1 hy
  funext t
  cases t
  · exact Subtype.ext (by simpa using h₂)
  · simpa using h₁

/-- The probabilities of a vote for conviction in the equilibrium. -/
private theorem voteProb_unanimity (hq : 1 / 2 < q) (hq₁ : q < 1) (hm : m ≠ 0)
    (h₁ : x true = 1) (h₂ : (x false : ℝ) = unanimityVote q m) :
    voteProb q x false = (2 * q - 1) / (evidenceRatio q m * q - (1 - q)) ∧
      voteProb q x true = evidenceRatio q m * voteProb q x false := by
  have hD := (denominator_pos hq hq₁ hm).ne'
  constructor
  · rw [voteProb_eq, Bool.not_false, h₁, h₂, unanimityVote, Set.Icc.coe_one, eq_div_iff hD,
      add_mul, mul_assoc, div_mul_cancel₀ _ hD]
    ring
  · rw [voteProb_eq, voteProb_eq, Bool.not_false, Bool.not_true, h₁, h₂, unanimityVote,
      Set.Icc.coe_one]
    have h := div_mul_cancel₀ (q - evidenceRatio q m * (1 - q)) hD
    refine mul_right_cancel₀ hD ?_
    linear_combination ((1 - q) - evidenceRatio q m * q) * h

private theorem tendsto_mul_evidenceRatio (hq : 1 / 2 < q) (hq₁ : q < 1) :
    Tendsto (fun m : ℕ => (m : ℝ) * (evidenceRatio q m - 1)) atTop
      (𝓝 (Real.log (q / (1 - q)))) := by
  have hpos := one_pos.trans (one_lt_odds hq hq₁)
  have hder : HasDerivAt (fun t : ℝ => (q / (1 - q)) ^ t) (Real.log (q / (1 - q))) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_rpow hpos
  have h := hder.tendsto_slope_zero.comp (tendsto_nhdsWithin_iff.2
    ⟨tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ), (eventually_ne_atTop 0).mono fun m hm =>
      inv_ne_zero (Nat.cast_ne_zero.2 hm)⟩)
  refine h.congr fun m => ?_
  simp [evidenceRatio]

private theorem tendsto_evidenceRatio (hq : 1 / 2 < q) (hq₁ : q < 1) :
    Tendsto (evidenceRatio q) atTop (𝓝 1) := by
  have h := (Real.continuousAt_const_rpow (b := 0)
    (one_pos.trans (one_lt_odds hq hq₁)).ne').tendsto.comp
      (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ))
  rw [Real.rpow_zero] at h
  exact h

/-- **Unanimity protects nobody.** For each size `m + 1` of the jury, take the equilibrium under
unanimity in which all jurors have the same strategy and the votes depend on the signals. In a large
jury, all jurors almost always vote for conviction. The probabilities that an innocent defendant is
convicted and that a guilty one is acquitted have positive limits.

Reference: Banks, *Strategic Aspects of Political Systems* (2002), Proposition 12(a), after
Feddersen and Pesendorfer (1998). -/
theorem tendsto_errors_unanimity (hq : 1 / 2 < q) (hq₁ : q < 1) {x : ℕ → Bool → unitInterval}
    (h : ∀ m ≠ 0, (game (Fin (m + 1)) q (m + 1)).IsNashEquilibrium (fun _ => x m) ∧
      x m true ≠ x m false) :
    Tendsto (fun m => (x m false : ℝ)) atTop (𝓝 1) ∧
      Tendsto (fun m => convictionProb q (m + 1) (fun _ : Fin (m + 1) => x m) false) atTop
        (𝓝 (((1 - q) / q) ^ (q / (2 * q - 1)))) ∧
      Tendsto (fun m => 1 - convictionProb q (m + 1) (fun _ : Fin (m + 1) => x m) true) atTop
        (𝓝 (1 - ((1 - q) / q) ^ ((1 - q) / (2 * q - 1)))) := by
  have hq₀ : 0 < q := by linarith
  have hq' : 0 < 1 - q := sub_pos.2 hq₁
  have hqq : 0 < 2 * q - 1 := by linarith
  have hx (m : ℕ) (hm : m ≠ 0) :=
    (isNashEquilibrium_unanimity_iff hq hq₁ hm (Fintype.card_fin _)).1 (h m hm)
  have hr := tendsto_evidenceRatio hq hq₁
  have hL := tendsto_mul_evidenceRatio hq hq₁
  set L := Real.log (q / (1 - q))
  have hD : Tendsto (fun m => evidenceRatio q m * q - (1 - q)) atTop (𝓝 (2 * q - 1)) := by
    have := (hr.mul_const q).sub_const (1 - q)
    rwa [show 1 * q - (1 - q) = 2 * q - 1 by ring] at this
  have hlog : Real.log ((1 - q) / q) = -L := by rw [← Real.log_inv, inv_div]
  have hpow (y : ℝ) : ((1 - q) / q) ^ y = Real.exp (-L * y) := by
    rw [Real.rpow_def_of_pos (div_pos hq' hq₀), hlog]
  -- The probability of a vote for conviction of an innocent defendant.
  let g (m : ℕ) : ℝ := -(q * (evidenceRatio q m - 1)) / (evidenceRatio q m * q - (1 - q))
  have hg : Tendsto (fun m : ℕ => (m : ℝ) * g m) atTop (𝓝 (-L * (q / (2 * q - 1)))) := by
    have := ((hL.const_mul q).neg).div hD hqq.ne'
    refine (this.congr fun m => ?_).trans_eq (congrArg 𝓝 (by ring))
    simp only [Pi.div_apply, g]
    ring
  have hW : Tendsto (fun m => (1 + g m) ^ m) atTop (𝓝 (Real.exp (-L * (q / (2 * q - 1))))) :=
    Real.tendsto_one_add_pow_exp_of_tendsto hg
  have hg₀ : Tendsto (fun m => 1 + g m) atTop (𝓝 1) := by
    have := ((((hr.sub_const 1).const_mul q).neg).div hD hqq.ne').const_add 1
    simpa [g] using this
  have hWm (m : ℕ) (hm : m ≠ 0) : voteProb q (x m) false = 1 + g m := by
    rw [(voteProb_unanimity hq hq₁ hm (hx m hm).1 (hx m hm).2).1]
    have := (denominator_pos hq hq₁ hm).ne'
    simp only [g]
    rw [div_eq_iff this, add_mul, div_mul_cancel₀ _ this]
    ring
  refine ⟨?_, ?_, ?_⟩
  · have := ((hr.mul_const (1 - q)).const_sub q).div hD hqq.ne'
    rw [show q - 1 * (1 - q) = 2 * q - 1 by ring, div_self hqq.ne'] at this
    exact this.congr' ((eventually_ne_atTop 0).mono fun m hm => (hx m hm).2.symm)
  · rw [hpow, ← mul_one (Real.exp _)]
    refine (hW.mul hg₀).congr' ((eventually_ne_atTop 0).mono fun m hm => ?_)
    beta_reduce
    rw [convictionProb_symm (Fintype.card_fin _), hWm m hm, pow_succ]
  · refine Tendsto.const_sub 1 ?_
    have hexp : ((1 - q) / q) ^ ((1 - q) / (2 * q - 1)) =
        q / (1 - q) * 1 * (Real.exp (-L * (q / (2 * q - 1))) * 1) := by
      rw [hpow, mul_one, mul_one, show q / (1 - q) = Real.exp L from
        (Real.exp_log (div_pos hq₀ hq')).symm, ← Real.exp_add]
      congr 1
      have h := mul_inv_cancel₀ hqq.ne'
      rw [div_eq_mul_inv, div_eq_mul_inv]
      linear_combination L * h
    rw [hexp]
    refine (((hr.const_mul (q / (1 - q)))).mul (hW.mul hg₀)).congr'
      ((eventually_ne_atTop 0).mono fun m hm => ?_)
    beta_reduce
    rw [convictionProb_symm (Fintype.card_fin _),
      (voteProb_unanimity hq hq₁ hm (hx m hm).1 (hx m hm).2).2, hWm m hm, mul_pow, pow_succ,
      pow_succ, evidenceRatio_pow hq hq₁ hm]

private theorem exists_pos_le {f : ℕ → ℝ} {l : ℝ} (hl : 0 < l) (hf : Tendsto f atTop (𝓝 l))
    (hpos : ∀ m ≠ 0, 0 < f m) : ∃ c > 0, ∀ m ≠ 0, c ≤ f m := by
  obtain ⟨C, hC⟩ := ((hf.comp (tendsto_add_atTop_nat 1)).inv₀ hl.ne').bddAbove_range
  refine ⟨(max C 1)⁻¹, inv_pos.2 (one_pos.trans_le (le_max_right _ _)), fun m hm => ?_⟩
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
  exact inv_le_of_inv_le₀ (hpos _ hm) ((hC ⟨j, rfl⟩).trans (le_max_left _ _))

/-- Under unanimity, both errors stay away from zero, for all sizes of the jury.

Reference: Banks, *Strategic Aspects of Political Systems* (2002), Proposition 12(a). -/
theorem exists_le_errors_unanimity (hq : 1 / 2 < q) (hq₁ : q < 1) :
    ∃ c > 0, ∀ m ≠ 0, ∀ x : Bool → unitInterval,
      (game (Fin (m + 1)) q (m + 1)).IsNashEquilibrium (fun _ => x) → x true ≠ x false →
        c ≤ convictionProb q (m + 1) (fun _ : Fin (m + 1) => x) false ∧
          c ≤ 1 - convictionProb q (m + 1) (fun _ : Fin (m + 1) => x) true := by
  have hq₀ : 0 < q := by linarith
  have hq' : 0 < 1 - q := sub_pos.2 hq₁
  have hqq : 0 < 2 * q - 1 := by linarith
  have hex (m : ℕ) : ∃ x : Bool → unitInterval, m ≠ 0 →
      (game (Fin (m + 1)) q (m + 1)).IsNashEquilibrium (fun _ => x) ∧ x true ≠ x false := by
    by_cases hm : m = 0
    · exact ⟨fun _ => 0, fun h => absurd hm h⟩
    · obtain ⟨x, hx, -⟩ :=
        existsUnique_isNashEquilibrium_unanimity hq hq₁ hm (Fintype.card_fin (m + 1))
      exact ⟨x, fun _ => hx⟩
  choose x hx using hex
  obtain ⟨-, h₁, h₂⟩ := tendsto_errors_unanimity hq hq₁ hx
  have hbase : 0 < (1 - q) / q := div_pos hq' hq₀
  obtain ⟨c, hc, hc'⟩ := exists_pos_le (Real.rpow_pos_of_pos hbase _) h₁ fun m hm => by
    have hm' := (isNashEquilibrium_unanimity_iff hq hq₁ hm (Fintype.card_fin _)).1 (hx m hm)
    rw [convictionProb_symm (Fintype.card_fin _),
      (voteProb_unanimity hq hq₁ hm hm'.1 hm'.2).1]
    exact pow_pos (div_pos hqq (denominator_pos hq hq₁ hm)) _
  obtain ⟨d, hd, hd'⟩ := exists_pos_le (sub_pos.2 (Real.rpow_lt_one hbase.le
    ((div_lt_one hq₀).2 (by linarith)) (div_pos hq' hqq))) h₂ fun m hm => by
      have hm' := (isNashEquilibrium_unanimity_iff hq hq₁ hm (Fintype.card_fin _)).1 (hx m hm)
      rw [convictionProb_symm (Fintype.card_fin _), sub_pos]
      refine pow_lt_one₀ (voteProb_mem hq₀.le hq₁.le _ _).1 ?_ (Nat.succ_ne_zero m)
      rw [voteProb_eq, Bool.not_true, hm'.1, hm'.2, Set.Icc.coe_one]
      nlinarith [unanimityVote_lt_one hq hq₁ hm]
  refine ⟨min c d, lt_min hc hd, fun m hm y hy hy' => ?_⟩
  have hyx : y = x m := (existsUnique_isNashEquilibrium_unanimity hq hq₁ hm
    (Fintype.card_fin (m + 1))).unique ⟨hy, hy'⟩ (hx m hm)
  rw [hyx]
  exact ⟨(min_le_left _ _).trans (hc' m hm), (min_le_right _ _).trans (hd' m hm)⟩

end

end Jury

end GameTheoryLib
