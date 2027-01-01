module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Order.Interval.Set.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Order.Compact

/-!
# Can people bargain around a bad law?

An injurer can avoid a damage `d` of a victim with care that costs `c`. Care is efficient if
`c < d`. The law says that the injurer must pay `M` to the victim after a damage.
If `M` is too small, then the injurer takes no care, even if it is efficient. If `M` is too large,
then the injurer takes care, even if it costs more than the damage. Coase observed that both can
sign a contract before. The victim can pay for care, or sell the right to cause the damage.

**If both know all costs,** then this works. The victim makes an offer, and the injurer accepts or
refuses. In each equilibrium, care is taken if it costs less than the damage, and it is not taken
if it costs more. This holds for each `M`. The law only changes who pays
(`BargainOverCare.IsEquilibrium.outcome`).

**If the victim does not know the cost of care,** then this does not work. Let `F x` be the
probability that the cost is at most `x`.

* Without damages, the victim offers a payment for care. The best offer is smaller than the damage
  (`lt_of_isMinOn_bribeCost`). So there is sometimes no care, although it is efficient.
* With large damages, the victim sells the right to cause the damage. The best price is larger than
  the damage (`lt_of_isMaxOn_permitProfit`). So there is sometimes care that costs too much.

Reference: Benoît & Kornhauser, *Game-Theoretic Analysis of Legal Rules and Institutions*, in:
*Handbook of Game Theory* 3 (2002), ch. 60, §§3.1 and 3.2, after Coase (1960) and Kaplow and Shavell
(1996).
-/

namespace GameTheoryLib

public section

open Set

/-- Care costs the injurer `cost`. Without care, the victim has the loss `damage`, and the law says
that the injurer pays `liability` to the victim. -/
structure BargainOverCare where
  /-- The cost of care for the injurer. -/
  cost : ℝ
  /-- The loss of the victim without care. -/
  damage : ℝ
  /-- What the injurer pays to the victim if there is no care and no contract. -/
  liability : ℝ

namespace BargainOverCare

/-- A contract says if the injurer takes care, and how much the victim pays to the injurer. If this
is negative, then the injurer pays. -/
structure Contract where
  /-- Does the injurer take care? -/
  care : Bool
  /-- What the victim pays to the injurer. -/
  payment : ℝ

/-- The injurer accepts the contract, or refuses it and decides alone about care. -/
inductive Reply
  /-- Accept the contract. -/
  | accept
  /-- Refuse the contract, and take care or not. -/
  | refuse (care : Bool)

variable (B : BargainOverCare)

/-- Is there care after the reply `r` to the offer `o`? -/
@[expose] def careTaken (o : Contract) : Reply → Bool
  | .accept => o.care
  | .refuse b => b

/-- All costs of the injurer. -/
@[expose] def injurerCost (o : Contract) : Reply → ℝ
  | .accept => (if o.care then B.cost else 0) - o.payment
  | .refuse b => if b then B.cost else B.liability

/-- All costs of the victim. -/
@[expose] def victimCost (o : Contract) : Reply → ℝ
  | .accept => (if o.care then 0 else B.damage) + o.payment
  | .refuse b => if b then 0 else B.damage - B.liability

/-- An equilibrium of the game in which the victim makes an offer, and the injurer then replies with
`r`. The reply is a best reply to each offer, also to the offers that are not made. And no other
offer is better for the victim. -/
structure IsEquilibrium (o : Contract) (r : Contract → Reply) : Prop where
  /-- The injurer gives a best reply to each offer. -/
  reply : ∀ o' s, B.injurerCost o' (r o') ≤ B.injurerCost o' s
  /-- The victim makes a best offer. -/
  offer : ∀ o', B.victimCost o (r o) ≤ B.victimCost o' (r o')

/-- Payments do not change the sum of the costs. -/
theorem injurerCost_add_victimCost (o : Contract) (s : Reply) :
    B.injurerCost o s + B.victimCost o s = if careTaken o s then B.cost else B.damage := by
  rcases s with _ | b
  · cases h : o.care <;> simp [injurerCost, victimCost, careTaken, h]
  · cases b <;> simp [injurerCost, victimCost, careTaken]

variable {B} {o : Contract} {r : Contract → Reply}

/-- **Bargains correct the law.** In each equilibrium, the injurer has the same costs as without a
contract, and the victim has the rest of the smallest possible sum of costs. Care is taken if it
costs less than the damage, and it is not taken if it costs more. All this holds for each
`liability`.

Reference: Benoît & Kornhauser, *Game-Theoretic Analysis of Legal Rules and Institutions* (2002),
§3.1. -/
theorem IsEquilibrium.outcome (h : B.IsEquilibrium o r) :
    B.injurerCost o (r o) = min B.cost B.liability ∧
      B.victimCost o (r o) = min B.cost B.damage - min B.cost B.liability ∧
      (B.cost < B.damage → careTaken o (r o) = true) ∧
      (B.damage < B.cost → careTaken o (r o) = false) := by
  have hI (o' : Contract) : B.injurerCost o' (r o') ≤ min B.cost B.liability :=
    le_min (h.reply o' (.refuse true)) (by simpa [injurerCost] using h.reply o' (.refuse false))
  -- The victim can offer a little more than the injurer needs.
  have hV : B.victimCost o (r o) ≤ min B.cost B.damage - min B.cost B.liability := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    let b : Bool := decide (B.cost < B.damage)
    let o' : Contract := ⟨b, (if b then B.cost else 0) - min B.cost B.liability + ε⟩
    have hacc : B.injurerCost o' .accept = min B.cost B.liability - ε := by
      simp only [injurerCost, o']
      ring
    have hr : r o' = .accept := by
      have h₁ := h.reply o' .accept
      rw [hacc] at h₁
      rcases hro : r o' with _ | b'
      · rfl
      · rw [hro] at h₁
        cases b' <;> simp only [injurerCost, ite_true, Bool.false_eq_true, ite_false] at h₁
        · linarith [min_le_right B.cost B.liability]
        · linarith [min_le_left B.cost B.liability]
    refine (h.offer o').trans_eq ?_
    have hs := B.injurerCost_add_victimCost o' .accept
    have hmin : (if careTaken o' .accept then B.cost else B.damage) = min B.cost B.damage := by
      simp only [careTaken, o', b, decide_eq_true_eq]
      split_ifs with hlt
      · exact (min_eq_left hlt.le).symm
      · exact (min_eq_right (not_lt.1 hlt)).symm
    rw [hmin, hacc] at hs
    rw [hr]
    linarith
  have hsum := B.injurerCost_add_victimCost o (r o)
  have hle : min B.cost B.damage ≤ if careTaken o (r o) then B.cost else B.damage := by
    split_ifs
    exacts [min_le_left _ _, min_le_right _ _]
  have hI' := hI o
  have hs : (if careTaken o (r o) then B.cost else B.damage) = min B.cost B.damage := by linarith
  refine ⟨by linarith, by linarith, fun hlt => ?_, fun hlt => ?_⟩
  · rw [min_eq_left hlt.le] at hs
    by_contra hb
    rw [ite_eq_right hb] at hs
    exact hlt.ne' hs
  · rw [min_eq_right hlt.le] at hs
    by_contra hb
    rw [ite_eq_left (by simpa using hb)] at hs
    exact hlt.ne' hs

/-- There is always an equilibrium: the victim offers exactly what the injurer needs. -/
theorem exists_isEquilibrium (B : BargainOverCare) : ∃ o r, B.IsEquilibrium o r := by
  classical
  let m := min B.cost B.liability
  let b : Bool := decide (B.cost < B.damage)
  let o : Contract := ⟨b, (if b then B.cost else 0) - m⟩
  let r (o' : Contract) : Reply := if B.injurerCost o' .accept ≤ m then .accept else
    .refuse (decide (B.cost ≤ B.liability))
  have href : ∀ o', B.injurerCost o' (.refuse (decide (B.cost ≤ B.liability))) = m := by
    intro o'
    by_cases h : B.cost ≤ B.liability
    · simp [injurerCost, h, m]
    · simp [injurerCost, h, m, (not_le.1 h).le]
  have hle (o' : Contract) (b' : Bool) : m ≤ B.injurerCost o' (.refuse b') := by
    cases b' <;> simp [injurerCost, m]
  have hrm (o' : Contract) : B.injurerCost o' (r o') ≤ m := by
    simp only [r]
    split_ifs with h
    exacts [h, (href o').le]
  have hacc : B.injurerCost o .accept = m := by simp [injurerCost, o]
  have hro : r o = .accept := by simp only [r, hacc, le_refl, ite_true]
  refine ⟨o, r, fun o' s => ?_, fun o' => ?_⟩
  · rcases s with _ | b'
    · by_cases h : B.injurerCost o' .accept ≤ m
      · simp only [r, h, ite_true, le_refl]
      · exact (hrm o').trans (not_le.1 h).le
    · exact (hrm o').trans (hle o' b')
  · have h₁ := B.injurerCost_add_victimCost o .accept
    have h₂ := B.injurerCost_add_victimCost o' (r o')
    have h₃ : (if careTaken o .accept then B.cost else B.damage) ≤
        if careTaken o' (r o') then B.cost else B.damage := by
      generalize careTaken o' (r o') = t
      simp only [careTaken, o, b, decide_eq_true_eq]
      cases t <;> simp only [ite_true, Bool.false_eq_true, ite_false] <;> split_ifs <;> linarith
    rw [hro]
    linarith [hrm o']

end BargainOverCare

/-! ### The victim does not know the cost of care -/

section UnknownCost

variable {F : ℝ → ℝ} {d x f : ℝ}

/-- There is no liability, and the victim offers the payment `x` for care. The injurer accepts if
care costs at most `x`. This has the probability `F x`. Otherwise, the victim has the loss `d`. -/
@[expose] def bribeCost (F : ℝ → ℝ) (d x : ℝ) : ℝ := F x * x + (1 - F x) * d

/-- The liability is so large that the injurer would always take care. The victim sells the right to
cause the damage `d` at the price `x`. The injurer buys it if care costs more than `x`. -/
@[expose] def permitProfit (F : ℝ → ℝ) (d x : ℝ) : ℝ := (1 - F x) * (x - d)

/-- **Too little care.** The best payment for care is smaller than the damage. So there is no care
if the cost is between the two, although it is efficient.

Reference: Benoît & Kornhauser, *Game-Theoretic Analysis of Legal Rules and Institutions* (2002),
§3.2. They assume that `F` has a positive density. Here it only has to be strictly increasing. -/
theorem lt_of_isMinOn_bribeCost (hF : StrictMonoOn F (Icc 0 1)) (h₀ : F 0 = 0) (hd : d ∈ Ioc 0 1)
    (hx : x ∈ Icc (0 : ℝ) 1) (h : IsMinOn (bribeCost F d) (Icc 0 1) x) : 0 < x ∧ x < d := by
  have h2 : d / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hd.1], by linarith [hd.1, hd.2]⟩
  have hz : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hFd : 0 < F (d / 2) := h₀ ▸ hF hz h2 (by linarith [hd.1])
  have hle : bribeCost F d x ≤ bribeCost F d (d / 2) := h h2
  have hpos : 0 < F x * (d - x) := by
    have := mul_pos hFd (half_pos hd.1)
    simp only [bribeCost] at hle
    linarith
  have hFx : 0 ≤ F x := h₀ ▸ hF.monotoneOn hz hx hx.1
  have hFx' : 0 < F x := hFx.lt_of_ne fun he => by simp [← he] at hpos
  refine ⟨hx.1.lt_of_ne fun he => ?_, sub_pos.1 (pos_of_mul_pos_right hpos hFx)⟩
  rw [← he, h₀] at hFx'
  exact hFx'.false

/-- **Too much care.** The best price for the right to cause the damage is larger than the damage.
So there is care if the cost is between the two, although it costs too much.

Reference: Benoît & Kornhauser, *Game-Theoretic Analysis of Legal Rules and Institutions* (2002),
§3.2. They assume that `F` has a positive density. Here it only has to be strictly increasing. -/
theorem lt_of_isMaxOn_permitProfit (hF : StrictMonoOn F (Icc 0 1)) (h₁ : F 1 = 1)
    (hd : d ∈ Ico 0 1) (hx : x ∈ Icc (0 : ℝ) 1) (h : IsMaxOn (permitProfit F d) (Icc 0 1) x) :
    d < x ∧ x < 1 := by
  have h2 : (d + 1) / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hd.1], by linarith [hd.2]⟩
  have ho : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hFd : F ((d + 1) / 2) < 1 := (hF h2 ho (by linarith [hd.2])).trans_eq h₁
  have hle : permitProfit F d ((d + 1) / 2) ≤ permitProfit F d x := h h2
  have hpos : 0 < (1 - F x) * (x - d) := by
    refine lt_of_lt_of_le ?_ hle
    exact mul_pos (by linarith) (by linarith [hd.2])
  have hFx : 0 ≤ 1 - F x := sub_nonneg.2 ((hF.monotoneOn hx ho hx.2).trans_eq h₁)
  refine ⟨sub_pos.1 (pos_of_mul_pos_right hpos hFx), hx.2.lt_of_ne fun he => ?_⟩
  rw [he, h₁, sub_self, zero_mul] at hpos
  exact hpos.false

/-- If `F` is continuous, then there is a best payment for care. -/
theorem exists_isMinOn_bribeCost (hF : ContinuousOn F (Icc 0 1)) (d : ℝ) :
    ∃ x ∈ Icc (0 : ℝ) 1, IsMinOn (bribeCost F d) (Icc 0 1) x :=
  isCompact_Icc.exists_isMinOn ⟨0, le_rfl, zero_le_one⟩
    ((hF.mul continuousOn_id).add ((continuousOn_const.sub hF).mul continuousOn_const))

/-- If `F` is continuous, then there is a best price for the right to cause the damage. -/
theorem exists_isMaxOn_permitProfit (hF : ContinuousOn F (Icc 0 1)) (d : ℝ) :
    ∃ x ∈ Icc (0 : ℝ) 1, IsMaxOn (permitProfit F d) (Icc 0 1) x :=
  isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, zero_le_one⟩
    ((continuousOn_const.sub hF).mul (continuousOn_id.sub continuousOn_const))

/-- The best payment for care in terms of the density `f` at this payment.

Reference: Benoît & Kornhauser, *Game-Theoretic Analysis of Legal Rules and Institutions* (2002),
§3.2. -/
theorem eq_of_isMinOn_bribeCost (hx : x ∈ Ioo (0 : ℝ) 1) (hf : HasDerivAt F f x) (hf₀ : f ≠ 0)
    (h : IsMinOn (bribeCost F d) (Icc 0 1) x) : x = d - F x / f := by
  have h₁ : HasDerivAt (bribeCost F d) (f * x + F x * 1 + -f * d) x :=
    (hf.mul (hasDerivAt_id x)).add ((hf.const_sub 1).mul_const d)
  have h₂ := (h.isLocalMin (Icc_mem_nhds hx.1 hx.2)).hasDerivAt_eq_zero h₁
  field_simp
  linarith

/-- The best price for the right to cause the damage in terms of the density `f` at this price.

Reference: Benoît & Kornhauser, *Game-Theoretic Analysis of Legal Rules and Institutions* (2002),
§3.2. -/
theorem eq_of_isMaxOn_permitProfit (hx : x ∈ Ioo (0 : ℝ) 1) (hf : HasDerivAt F f x) (hf₀ : f ≠ 0)
    (h : IsMaxOn (permitProfit F d) (Icc 0 1) x) : x = d + (1 - F x) / f := by
  have h₁ : HasDerivAt (permitProfit F d) (-f * (x - d) + (1 - F x) * 1) x :=
    (hf.const_sub 1).mul ((hasDerivAt_id x).sub_const d)
  have h₂ := (h.isLocalMax (Icc_mem_nhds hx.1 hx.2)).hasDerivAt_eq_zero h₁
  field_simp
  linarith

end UnknownCost

end

end GameTheoryLib
