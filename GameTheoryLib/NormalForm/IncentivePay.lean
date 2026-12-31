module

public import GameTheoryLib.NormalForm.Contract
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Topology.Instances.Real.Lemmas

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Order.Interval.Finset.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue

/-!
# When does a higher output give a higher pay?

The principal is neutral to risk, the agent does not like risk, and the action of the agent is
hidden. The principal pays the agent for the output.

- With finitely many actions, a second-best contract exists as soon as some contract is possible.
- The pay follows the evidence. If the output `t` speaks more for the wanted action than the output
  `s`, against each other action, then `t` pays at least as much as `s`.
- So if the principal wants the highest effort, and higher outputs always speak more for higher
  efforts, then the pay increases with the output.
- For the other efforts, this also holds if more effort costs the agent more and has a decreasing
  effect.

The proofs do not use derivatives or multipliers. If two payments are in the wrong order, then the
principal can replace both by one payment between them. This is cheaper, and it does not make
another action better for the agent.
-/

namespace GameTheoryLib

public section

namespace ContractProblem

variable {A S : Type*} [Fintype S] {P : ContractProblem A S} {a : A} {pay : S → ℝ} {k d : ℝ}

private theorem principalPayoff_eq (hW : ∀ x, P.principalUtility x = k * x + d) (a : A)
    (pay : S → ℝ) : P.principalPayoff a pay =
      k * ∑ s, P.law a s * P.output s + d - k * ∑ s, P.law a s * pay s := by
  simp only [principalPayoff, hW, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, P.sum_law,
    one_mul, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, mul_left_comm]
  ring

/-- If the principal is neutral to risk, then a second-best contract has the lowest expected payment
among all contracts for the same action. -/
theorem IsSecondBest.sum_le (h : P.IsSecondBest a pay) (hk : 0 < k)
    (hW : ∀ x, P.principalUtility x = k * x + d) {pay' : S → ℝ}
    (hacc : P.outside ≤ P.agentPayoff a pay') (hic : P.IsIncentiveCompatible a pay') :
    ∑ s, P.law a s * pay s ≤ ∑ s, P.law a s * pay' s := by
  have := h.2 a pay' hacc hic
  rw [principalPayoff_eq hW, principalPayoff_eq hW] at this
  exact le_of_mul_le_mul_left (by linarith) hk

/-- A strictly concave and strictly increasing function is below a line, and the distance grows at
least linearly on both sides. -/
private theorem exists_le_sub_abs {V : ℝ → ℝ} (hV : StrictConcaveOn ℝ Set.univ V)
    (hmono : StrictMono V) :
    ∃ c ε K : ℝ, 0 < c ∧ 0 < ε ∧ ∀ x, V x ≤ c * x - ε * |x| + K := by
  have h1 : V 0 < V 1 := hmono one_pos
  have h2 : V (-1) < V 0 := hmono (by norm_num)
  have h3 := hV.2 (Set.mem_univ (-1)) (Set.mem_univ 1) (by norm_num) one_half_pos one_half_pos
    (by norm_num)
  norm_num at h3
  refine ⟨(V 1 - V (-1)) / 2, (2 * V 0 - V 1 - V (-1)) / 2, 2 * V 0 - V (-1), by linarith,
    by linarith, fun x => ?_⟩
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
    rcases le_total x 1 with hx1 | hx1
    · have := hmono.monotone hx1
      nlinarith
    · -- The point one is between zero and `x`.
      have h := hV.concaveOn.2 (Set.mem_univ 0) (Set.mem_univ x)
        (show 0 ≤ 1 - 1 / x by rw [sub_nonneg, div_le_one (by linarith)]; exact hx1)
        (show 0 ≤ 1 / x by positivity) (by ring)
      have hx0 : 0 < x := by linarith
      simp only [smul_eq_mul, mul_zero, zero_add, one_div_mul_cancel hx0.ne'] at h
      have h' := mul_le_mul_of_nonneg_left h hx
      have e : x * ((1 - 1 / x) * V 0 + 1 / x * V x) = (x - 1) * V 0 + V x := by field_simp
      rw [e] at h'
      nlinarith
  · rw [abs_of_nonpos hx]
    rcases le_total (-1) x with hx1 | hx1
    · have := hmono.monotone hx
      nlinarith
    · have hx0 : 0 < -x := by linarith
      have hx' : x ≠ 0 := by linarith
      have h := hV.concaveOn.2 (Set.mem_univ 0) (Set.mem_univ x)
        (show 0 ≤ 1 - 1 / -x by rw [sub_nonneg, div_le_one hx0]; linarith)
        (show 0 ≤ 1 / -x by positivity) (by ring)
      have e0 : 1 / -x * x = -1 := by field_simp
      simp only [smul_eq_mul, mul_zero, zero_add, e0] at h
      have h' := mul_le_mul_of_nonneg_left h hx0.le
      have e : -x * ((1 - 1 / -x) * V 0 + 1 / -x * V x) = (-x - 1) * V 0 + V x := by
        field_simp
        ring
      rw [e] at h'
      nlinarith

/-- **A cheapest contract exists.** Take the contracts that the agent accepts and in which the
action `a` is at least as good as each action in `T`. If there is one, then there is one with the
lowest expected payment. All outputs must be possible for `a`, and the agent must not like risk. -/
theorem exists_forall_sum_le (hcont : ∀ a', Continuous (P.agentUtility a'))
    (hU : StrictConcaveOn ℝ Set.univ (P.agentUtility a)) (hmono : StrictMono (P.agentUtility a))
    (hpos : ∀ s, 0 < P.law a s) (T : Set A) (hacc : P.outside ≤ P.agentPayoff a pay)
    (hT : ∀ a' ∈ T, P.agentPayoff a' pay ≤ P.agentPayoff a pay) :
    ∃ q : S → ℝ, (P.outside ≤ P.agentPayoff a q ∧
      ∀ a' ∈ T, P.agentPayoff a' q ≤ P.agentPayoff a q) ∧
      ∀ q' : S → ℝ, P.outside ≤ P.agentPayoff a q' →
        (∀ a' ∈ T, P.agentPayoff a' q' ≤ P.agentPayoff a q') →
        ∑ s, P.law a s * q s ≤ ∑ s, P.law a s * q' s := by
  have hpayoff (a' : A) : Continuous (P.agentPayoff a') :=
    continuous_finsetSum _ fun s _ => continuous_const.mul ((hcont a').comp (continuous_apply s))
  have hcost : Continuous fun q : S → ℝ => ∑ s, P.law a s * q s :=
    continuous_finsetSum _ fun s _ => continuous_const.mul (continuous_apply s)
  let F : Set (S → ℝ) := {q | P.outside ≤ P.agentPayoff a q} ∩
    ((⋂ a' ∈ T, {q | P.agentPayoff a' q ≤ P.agentPayoff a q}) ∩
      {q | ∑ s, P.law a s * q s ≤ ∑ s, P.law a s * pay s})
  have hmem (q : S → ℝ) : q ∈ F ↔ P.outside ≤ P.agentPayoff a q ∧
      (∀ a' ∈ T, P.agentPayoff a' q ≤ P.agentPayoff a q) ∧
      ∑ s, P.law a s * q s ≤ ∑ s, P.law a s * pay s := by
    simp [F]
  have hclosed : IsClosed F := (isClosed_le continuous_const (hpayoff a)).inter
    ((isClosed_biInter fun a' _ => isClosed_le (hpayoff a') (hpayoff a)).inter
      (isClosed_le hcost continuous_const))
  obtain ⟨c, ε, K, hc, hε, hle⟩ := exists_le_sub_abs hU hmono
  let B := c * ∑ s, P.law a s * pay s + K - P.outside
  have hbound (q : S → ℝ) (hq : q ∈ F) (s : S) : |q s| ≤ B / (ε * P.law a s) := by
    obtain ⟨h1, -, h2⟩ := (hmem q).1 hq
    have h3 : P.agentPayoff a q ≤
        c * ∑ s, P.law a s * q s - ε * ∑ s, P.law a s * |q s| + K := by
      calc P.agentPayoff a q ≤ ∑ s, P.law a s * (c * q s - ε * |q s| + K) :=
            Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hle _) (P.law_nonneg a s)
        _ = _ := by
          simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
            ← Finset.sum_mul, P.sum_law, one_mul, Finset.mul_sum, mul_left_comm]
    have h4 : P.law a s * |q s| ≤ ∑ s, P.law a s * |q s| :=
      Finset.single_le_sum (f := fun s => P.law a s * |q s|)
        (fun s _ => mul_nonneg (P.law_nonneg a s) (abs_nonneg _)) (Finset.mem_univ s)
    rw [le_div_iff₀ (mul_pos hε (hpos s))]
    have h5 := mul_le_mul_of_nonneg_left h2 hc.le
    have h6 := mul_le_mul_of_nonneg_left h4 hε.le
    simp only [B]
    linarith
  have hcompact : IsCompact F := by
    refine (isCompact_univ_pi fun s => isCompact_Icc (a := -(B / (ε * P.law a s)))
      (b := B / (ε * P.law a s))).of_isClosed_subset hclosed fun q hq s _ => ?_
    exact abs_le.1 (hbound q hq s)
  obtain ⟨q, hq, hmin⟩ := hcompact.exists_isMinOn ⟨pay, (hmem _).2 ⟨hacc, hT, le_rfl⟩⟩
    hcost.continuousOn
  obtain ⟨h1, h2, h3⟩ := (hmem q).1 hq
  refine ⟨q, ⟨h1, h2⟩, fun q' h1' h2' => ?_⟩
  rcases le_total (∑ s, P.law a s * q' s) (∑ s, P.law a s * pay s) with h | h
  · exact hmin ((hmem _).2 ⟨h1', h2', h⟩)
  · exact h3.trans h

/-- **A second-best contract exists.** Let there be finitely many actions, let all outputs be
possible for each action, let the agent not like risk, and let the principal be neutral to it. If
the agent accepts some contract, then there is a second-best contract. -/
theorem exists_isSecondBest [Finite A] (hU : ∀ a, StrictConcaveOn ℝ Set.univ (P.agentUtility a))
    (hmono : ∀ a, StrictMono (P.agentUtility a)) (hpos : ∀ a s, 0 < P.law a s) (hk : 0 < k)
    (hW : ∀ x, P.principalUtility x = k * x + d) (hacc : P.outside ≤ P.agentPayoff a pay) :
    ∃ a pay, P.IsSecondBest a pay := by
  have hcont (a : A) : Continuous (P.agentUtility a) :=
    continuousOn_univ.1 ((hU a).concaveOn.continuousOn isOpen_univ)
  let I : Set A := {a | ∃ q, P.outside ≤ P.agentPayoff a q ∧ P.IsIncentiveCompatible a q}
  have hbest (a : I) : ∃ q : S → ℝ, (P.outside ≤ P.agentPayoff a q ∧
      P.IsIncentiveCompatible a q) ∧ ∀ q', P.outside ≤ P.agentPayoff a q' →
        P.IsIncentiveCompatible a q' → ∑ s, P.law a s * q s ≤ ∑ s, P.law a s * q' s := by
    obtain ⟨a, q, h1, h2⟩ := a
    simpa [IsIncentiveCompatible] using
      exists_forall_sum_le hcont (hU a) (hmono a) (hpos a) Set.univ h1 fun a' _ => h2 a'
  choose q hq hmin using hbest
  have : Nonempty A := ⟨a⟩
  obtain ⟨b, hb⟩ := Finite.exists_max fun a => P.agentPayoff a pay
  have : Nonempty I := ⟨b, pay, hacc.trans (hb a), hb⟩
  obtain ⟨m, hm⟩ := Finite.exists_max fun a : I => P.principalPayoff a (q a)
  refine ⟨m, q m, hq m, fun a' q' h1 h2 => ?_⟩
  refine le_trans ?_ (hm ⟨a', q', h1, h2⟩)
  rw [principalPayoff_eq hW, principalPayoff_eq hW]
  have := mul_le_mul_of_nonneg_left (hmin ⟨a', q', h1, h2⟩ q' h1 h2) hk.le
  simp only at this ⊢
  linarith

private theorem strictConcaveOn_const_add {V : ℝ → ℝ} (hV : StrictConcaveOn ℝ Set.univ V) (c : ℝ) :
    StrictConcaveOn ℝ Set.univ fun x => c + V x := by
  refine ⟨convex_univ, fun x hx y hy hxy a b ha hb hab => ?_⟩
  have := hV.2 hx hy hxy ha hb hab
  have hc : a * c + b * c = c := by rw [← add_mul, hab, one_mul]
  simp only [smul_eq_mul, mul_add] at this ⊢
  linarith

section Separable

variable {H : A → ℝ} {V : ℝ → ℝ}

private theorem agentPayoff_eq (hU : ∀ a x, P.agentUtility a x = H a + V x) (a : A)
    (pay : S → ℝ) : P.agentPayoff a pay = H a + ∑ s, P.law a s * V (pay s) := by
  simp only [agentPayoff, hU, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, P.sum_law, one_mul]

/-- For the agent, a mixture of two payments is as good as some fixed payment. It is cheaper than
the average payment. -/
private theorem exists_mix (hV : StrictConcaveOn ℝ Set.univ V) (hmono : StrictMono V) (x y : ℝ)
    {t : ℝ} (h0 : 0 < t) (h1 : t < 1) :
    ∃ z, V z = (1 - t) * V x + t * V y ∧ z ≤ (1 - t) * x + t * y ∧
      (x ≠ y → z < (1 - t) * x + t * y) := by
  have hcont : Continuous V := continuousOn_univ.1 (hV.concaveOn.continuousOn isOpen_univ)
  obtain ⟨z, hz⟩ : (1 - t) * V x + t * V y ∈ Set.range V :=
    (isPreconnected_range hcont).ordConnected.convex (𝕜 := ℝ) ⟨x, rfl⟩ ⟨y, rfl⟩ (by linarith) h0.le
      (by ring)
  refine ⟨z, hz, hmono.le_iff_le.1 ?_, fun hxy => hmono.lt_iff_lt.1 ?_⟩
  · rw [hz]
    exact hV.concaveOn.2 (Set.mem_univ x) (Set.mem_univ y) (by linarith) h0.le (by ring)
  · rw [hz]
    exact hV.2 (Set.mem_univ x) (Set.mem_univ y) hxy (by linarith) h0 (by ring)

private theorem exists_mix_pay (hU : ∀ a x, P.agentUtility a x = H a + V x)
    (hV : StrictConcaveOn ℝ Set.univ V) (hmono : StrictMono V) (hpos : ∀ s, 0 < P.law a s)
    {p q : S → ℝ} (hpq : p ≠ q) {t : ℝ} (h0 : 0 < t) (h1 : t < 1) :
    ∃ r : S → ℝ, (∀ a',
        P.agentPayoff a' r = (1 - t) * P.agentPayoff a' p + t * P.agentPayoff a' q) ∧
      ∑ s, P.law a s * r s <
        (1 - t) * ∑ s, P.law a s * p s + t * ∑ s, P.law a s * q s := by
  choose r hr hle hlt using fun s => exists_mix hV hmono (p s) (q s) h0 h1
  refine ⟨r, fun a' => ?_, ?_⟩
  · simp only [agentPayoff_eq hU, hr, mul_add, Finset.sum_add_distrib, Finset.mul_sum,
      mul_left_comm]
    ring
  · obtain ⟨s, hs⟩ := Function.ne_iff.1 hpq
    have : ∑ s, P.law a s * r s < ∑ s, P.law a s * ((1 - t) * p s + t * q s) :=
      Finset.sum_lt_sum (fun s _ => mul_le_mul_of_nonneg_left (hle s) (P.law_nonneg a s))
        ⟨s, Finset.mem_univ s, mul_lt_mul_of_pos_left (hlt s hs) (hpos s)⟩
    simpa only [mul_add, Finset.sum_add_distrib, Finset.mul_sum, mul_left_comm] using this

/-- Let the output `s` pay more than `t`. Then one payment for both outputs is as good for the agent
in the action `a`, and it is cheaper. It is not better in an action for which `t` is relatively less
probable. -/
private theorem exists_pool (hU : ∀ a x, P.agentUtility a x = H a + V x)
    (hV : StrictConcaveOn ℝ Set.univ V) (hmono : StrictMono V) {s t : S} (hs : 0 < P.law a s)
    (ht : 0 < P.law a t) (hlt : pay t < pay s) :
    ∃ q : S → ℝ, P.agentPayoff a q = P.agentPayoff a pay ∧
      ∑ u, P.law a u * q u < ∑ u, P.law a u * pay u ∧
      ∀ a', P.law a' t * P.law a s ≤ P.law a' s * P.law a t →
        P.agentPayoff a' q ≤ P.agentPayoff a' pay := by
  classical
  have hst : s ≠ t := by
    rintro rfl
    exact hlt.false
  have hsum : 0 < P.law a s + P.law a t := add_pos hs ht
  obtain ⟨z, hz, -, hz'⟩ := exists_mix hV hmono (pay s) (pay t)
    (t := P.law a t / (P.law a s + P.law a t)) (div_pos ht hsum)
    ((div_lt_one hsum).2 (by linarith))
  replace hz' := hz' hlt.ne'
  have e (x y : ℝ) : (1 - P.law a t / (P.law a s + P.law a t)) * x +
      P.law a t / (P.law a s + P.law a t) * y =
      (P.law a s * x + P.law a t * y) / (P.law a s + P.law a t) := by
    field_simp
    ring
  rw [e, eq_div_iff hsum.ne'] at hz
  rw [e, lt_div_iff₀ hsum] at hz'
  let q : S → ℝ := fun u => if u = s ∨ u = t then z else pay u
  have hchange (w : S → ℝ) (g : ℝ → ℝ) : ∑ u, w u * g (q u) = ∑ u, w u * g (pay u) +
      (w s * (g z - g (pay s)) + w t * (g z - g (pay t))) := by
    rw [← sub_eq_iff_eq_add', ← Finset.sum_sub_distrib,
      ← Finset.sum_subset (Finset.subset_univ {s, t}), Finset.sum_pair hst]
    · simp [q, mul_sub]
    · intro u _ hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      simp [q, hu]
  refine ⟨q, ?_, ?_, fun a' ha' => ?_⟩
  · rw [agentPayoff_eq hU, agentPayoff_eq hU, hchange]
    linarith
  · have := hchange (P.law a) id
    simp only [id] at this
    rw [this]
    linarith
  · rw [agentPayoff_eq hU, agentPayoff_eq hU, hchange]
    have hVlt := hmono hlt
    have hx : 0 ≤ V z - V (pay t) := by
      have : 0 < (P.law a s + P.law a t) * (V z - V (pay t)) := by
        nlinarith [mul_pos hs (sub_pos.2 hVlt)]
      exact (pos_of_mul_pos_right this hsum.le).le
    have h1 : P.law a s * (P.law a' s * (V z - V (pay s)) + P.law a' t * (V z - V (pay t))) =
        (P.law a' t * P.law a s - P.law a' s * P.law a t) * (V z - V (pay t)) := by
      have : P.law a s * (V z - V (pay s)) = -(P.law a t * (V z - V (pay t))) := by linarith
      calc _ = P.law a' s * (P.law a s * (V z - V (pay s))) +
            P.law a' t * P.law a s * (V z - V (pay t)) := by ring
        _ = _ := by rw [this]; ring
    have h2 : P.law a s * (P.law a' s * (V z - V (pay s)) + P.law a' t * (V z - V (pay t))) ≤ 0 :=
      h1 ▸ mul_nonpos_of_nonpos_of_nonneg (by linarith) hx
    have := nonpos_of_mul_nonpos_right h2 hs
    linarith

/-- **The pay follows the evidence.** Let the principal be neutral to risk, and let the utility of
the agent be `H a + V x` for the payment `x`, where `V` is strictly concave and strictly increasing.
Let the outputs `s` and `t` be possible for the action `a` of a second-best contract. If for each
other action the probability of `t`, compared to the one under `a`, is at most that of `s`, then `t`
pays at least as much as `s`. -/
theorem IsSecondBest.pay_le (h : P.IsSecondBest a pay)
    (hU : ∀ a x, P.agentUtility a x = H a + V x) (hV : StrictConcaveOn ℝ Set.univ V)
    (hmono : StrictMono V) (hk : 0 < k) (hW : ∀ x, P.principalUtility x = k * x + d) {s t : S}
    (hs : 0 < P.law a s) (ht : 0 < P.law a t)
    (hratio : ∀ a', P.law a' t * P.law a s ≤ P.law a' s * P.law a t) : pay s ≤ pay t := by
  by_contra! hlt
  obtain ⟨q, h1, h2, h3⟩ := exists_pool hU hV hmono hs ht hlt
  exact h2.not_ge (h.sum_le hk hW (h1 ▸ h.1.1) fun a' =>
    (h3 a' (hratio a')).trans (h1 ▸ h.1.2 a'))

variable [LinearOrder A] [LinearOrder S]

/-- Higher outputs speak for higher actions: for `a < b`, the probability of an output under `b`
divided by the one under `a` increases with the output. The products avoid a division by zero.

Reference: Dutta & Radner, *Moral Hazard*, in *Handbook of Game Theory* 2 (1994), page 877. -/
@[expose]
def HasMonotoneLikelihoodRatio (P : ContractProblem A S) : Prop :=
  ∀ ⦃a b⦄, a < b → ∀ ⦃s t⦄, s ≤ t → P.law a t * P.law b s ≤ P.law a s * P.law b t

/-- **The highest effort.** Let the principal be neutral to risk, and let the agent not like risk.
If higher outputs speak for higher actions, and a second-best contract is for the highest action,
then its pay increases with the output.

Reference: Dutta & Radner, *Moral Hazard*, in *Handbook of Game Theory* 2 (1994), page 877. -/
theorem IsSecondBest.monotone_of_forall_le (h : P.IsSecondBest a pay)
    (hU : ∀ a x, P.agentUtility a x = H a + V x) (hV : StrictConcaveOn ℝ Set.univ V)
    (hmono : StrictMono V) (hk : 0 < k) (hW : ∀ x, P.principalUtility x = k * x + d)
    (hpos : ∀ s, 0 < P.law a s) (hratio : P.HasMonotoneLikelihoodRatio) (htop : ∀ b, b ≤ a) :
    Monotone pay := by
  intro s t hst
  refine h.pay_le hU hV hmono hk hW (hpos s) (hpos t) fun a' => ?_
  rcases (htop a').lt_or_eq with ha | rfl
  · exact hratio ha hst
  · rw [mul_comm]

variable [LocallyFiniteOrderBot S]

/-- The probability that the output is at most `s`. -/
@[expose]
def cdf (P : ContractProblem A S) (a : A) (s : S) : ℝ := ∑ t ∈ Finset.Iic s, P.law a t

/-- A function `f` of the actions is concave in the effort `e`. For three actions `a < b < c`, it is
at `b` at least the average of its values at `a` and `c`, with the weights that give the effort of
`b`. -/
@[expose]
def IsConcaveInEffort (e f : A → ℝ) : Prop :=
  ∀ ⦃a b c⦄, a < b → b < c → (e c - e b) * f a + (e b - e a) * f c ≤ (e c - e a) * f b

/-- More effort has a decreasing effect: for each output, the probability of at most this output is
convex in the effort.

Reference: Dutta & Radner, *Moral Hazard*, in *Handbook of Game Theory* 2 (1994), page 877. -/
@[expose]
def HasDecreasingEffect (P : ContractProblem A S) (e : A → ℝ) : Prop :=
  ∀ s, IsConcaveInEffort e fun a => -P.cdf a s

omit [Fintype S] [LocallyFiniteOrderBot S] in
/-- If the sum of the weights up to each point is nonnegative, then the weighted sum of `M - g` is
nonnegative, for an increasing function `g` with values up to `M`. -/
private theorem sum_mul_sub_nonneg {w g : S → ℝ} (hg : Monotone g) (F : Finset S) :
    ∀ M, (∀ s ∈ F, g s ≤ M) → (∀ s ∈ F, 0 ≤ ∑ t ∈ F with t ≤ s, w t) →
      0 ≤ ∑ s ∈ F, w s * (M - g s) := by
  induction F using Finset.induction_on_max with
  | empty => simp
  | insert m F hm ih =>
    intro M hM hw
    have hmF : m ∉ F := fun h => (hm m h).false
    have h1 := ih (g m) (fun s hs => hg (hm s hs).le) fun s hs => by
      have := hw s (Finset.mem_insert_of_mem hs)
      rwa [Finset.filter_insert, ite_eq_right (hm s hs).not_ge] at this
    have h2 := hw m (Finset.mem_insert_self m F)
    rw [Finset.filter_true_of_mem fun s hs => ?_] at h2
    · have h3 := mul_nonneg h2 (sub_nonneg.2 (hM m (Finset.mem_insert_self m F)))
      rw [Finset.sum_insert hmF] at h3 ⊢
      have h4 : ∑ s ∈ F, w s * (M - g s) =
          ∑ s ∈ F, w s * (g m - g s) + (∑ s ∈ F, w s) * (M - g m) := by
        rw [Finset.sum_mul, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun s _ => by ring
      rw [h4]
      linarith
    · rcases Finset.mem_insert.1 hs with rfl | hs
      · exact le_rfl
      · exact (hm s hs).le

/-- If more effort has a decreasing effect and a concave utility, then the expected utility of the
agent is concave in the effort, for each pay that increases with the output. -/
theorem isConcaveInEffort_agentPayoff {e : A → ℝ} (hU : ∀ a x, P.agentUtility a x = H a + V x)
    (hmono : Monotone V) (hH : IsConcaveInEffort e H) (heffect : P.HasDecreasingEffect e)
    (hpay : Monotone pay) : IsConcaveInEffort e fun a => P.agentPayoff a pay := by
  intro a b c hab hbc
  let w : S → ℝ := fun s =>
    (e c - e b) * P.law a s + (e b - e a) * P.law c s - (e c - e a) * P.law b s
  have hsum (F : Finset S) (g : S → ℝ) : ∑ s ∈ F, w s * g s =
      (e c - e b) * ∑ s ∈ F, P.law a s * g s + (e b - e a) * ∑ s ∈ F, P.law c s * g s -
        (e c - e a) * ∑ s ∈ F, P.law b s * g s := by
    simp only [w, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun s _ => by ring
  obtain ⟨M, hM⟩ := (Set.finite_range fun s => V (pay s)).bddAbove
  have h := sum_mul_sub_nonneg (w := w) (hmono.comp hpay) Finset.univ M
    (fun s _ => hM ⟨s, rfl⟩) fun s _ => by
      have h1 := heffect s hab hbc
      have h2 := hsum (Finset.Iic s) fun _ => 1
      have h3 : Finset.univ.filter (· ≤ s) = Finset.Iic s := by
        ext
        simp
      simp only [mul_one, cdf] at h1 h2
      rw [h3, h2]
      linarith
  have h0 := hsum Finset.univ fun _ => M
  have h1 := hsum Finset.univ fun s => V (pay s)
  simp only [← Finset.sum_mul, P.sum_law] at h0
  simp only [mul_sub, Finset.sum_sub_distrib, Function.comp_apply, h1, ← Finset.sum_mul] at h
  have h2 := hH hab hbc
  simp only [agentPayoff_eq hU]
  linarith

/-- **The pay increases with the output.** Let the principal be neutral to risk, and let the utility
of the agent be `H a + V x` for the payment `x`, where `V` is strictly concave and strictly
increasing. Let there be finitely many actions with an increasing effort `e`. More effort is worse
for the agent, and `H` is concave in the effort. Let higher outputs speak for higher actions, and
let more effort have a decreasing effect. If all outputs are possible for the action of a
second-best contract, then its pay increases with the output.

Reference: Dutta & Radner, *Moral Hazard*, in *Handbook of Game Theory* 2 (1994),
Proposition 3.2. -/
theorem IsSecondBest.monotone [Finite A] (h : P.IsSecondBest a pay) {e : A → ℝ} (he : StrictMono e)
    (hU : ∀ a x, P.agentUtility a x = H a + V x) (hV : StrictConcaveOn ℝ Set.univ V)
    (hmono : StrictMono V) (hk : 0 < k) (hW : ∀ x, P.principalUtility x = k * x + d)
    (hpos : ∀ s, 0 < P.law a s) (hH : Antitone H) (hHe : IsConcaveInEffort e H)
    (hratio : P.HasMonotoneLikelihoodRatio) (heffect : P.HasDecreasingEffect e) :
    Monotone pay := by
  have hUa (a : A) : P.agentUtility a = fun x => H a + V x := funext (hU a)
  have hcont : Continuous V := continuousOn_univ.1 (hV.concaveOn.continuousOn isOpen_univ)
  -- Take a cheapest contract that only has to be good against the lower actions.
  obtain ⟨q, ⟨hq1, hq2⟩, hq3⟩ := exists_forall_sum_le (P := P) (a := a) (pay := pay)
    (fun a' => by rw [hUa]; exact continuous_const.add hcont)
    (by rw [hUa]; exact strictConcaveOn_const_add hV _)
    (by rw [hUa]; exact hmono.const_add _) hpos (Set.Iio a) h.1.1 fun a' _ => h.1.2 a'
  -- Its pay increases with the output.
  have hqmono : Monotone q := by
    intro s t hst
    by_contra! hlt
    obtain ⟨r, h1, h2, h3⟩ := exists_pool hU hV hmono (hpos s) (hpos t) hlt
    exact h2.not_ge (hq3 r (h1 ▸ hq1) fun a' ha' =>
      (h3 a' (hratio ha' hst)).trans (h1 ▸ hq2 a' ha'))
  -- It is also good against the higher actions.
  have hqic : P.IsIncentiveCompatible a q := by
    intro b
    rcases lt_trichotomy b a with hb | rfl | hb
    · exact hq2 b hb
    · exact le_rfl
    by_cases htight : ∃ a' < a, P.agentPayoff a' q = P.agentPayoff a q
    · obtain ⟨a', ha', heq⟩ := htight
      have := isConcaveInEffort_agentPayoff hU hmono.monotone hHe heffect hqmono ha' hb
      simp only [heq] at this
      exact le_of_mul_le_mul_left (by linarith) (sub_pos.2 (he ha'))
    · -- No lower action is as good as `a`. Then the pay does not depend on the output.
      push Not at htight
      have hnonempty : Nonempty S := by
        by_contra hS
        rw [not_nonempty_iff] at hS
        simpa using P.sum_law a
      obtain ⟨c, hc⟩ : ∑ s, P.law a s * V (q s) ∈ Set.range V := by
        have := (isPreconnected_range hcont).ordConnected.convex (𝕜 := ℝ) |>.sum_mem
          (t := Finset.univ) (w := P.law a) (z := fun s => V (q s))
          (fun s _ => P.law_nonneg a s) (P.sum_law a) fun s _ => ⟨q s, rfl⟩
        simpa using this
      have hconst (a' : A) : P.agentPayoff a' (fun _ => c) = H a' + V c := by
        rw [agentPayoff_eq hU, ← Finset.sum_mul, P.sum_law, one_mul]
      have hca : P.agentPayoff a (fun _ => c) = P.agentPayoff a q := by
        rw [hconst, hc, agentPayoff_eq hU]
      have hcq : q = fun _ => c := by
        by_contra hne
        have hccost : ∑ s, P.law a s * c ≤ ∑ s, P.law a s * q s := by
          rw [← Finset.sum_mul, P.sum_law, one_mul]
          refine hmono.le_iff_le.1 (hc ▸ ?_)
          simpa using hV.concaveOn.le_map_sum (t := Finset.univ) (w := P.law a) (p := q)
            (fun s _ => P.law_nonneg a s) (P.sum_law a) fun _ _ => Set.mem_univ _
        have hslack : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ a' : A, a' < a →
            (1 - t) * P.agentPayoff a' q + t * P.agentPayoff a' (fun _ => c) <
              P.agentPayoff a q := by
          refine Filter.eventually_all.2 fun a' => ?_
          by_cases ha' : a' < a
          · have hlim : Continuous fun t : ℝ =>
                (1 - t) * P.agentPayoff a' q + t * P.agentPayoff a' (fun _ => c) := by fun_prop
            have := (hlim.tendsto 0).eventually_lt_const (u := P.agentPayoff a q)
              (by simpa using (hq2 a' ha').lt_of_ne (htight a' ha'))
            exact (this.filter_mono nhdsWithin_le_nhds).mono fun t ht _ => ht
          · exact Filter.Eventually.of_forall fun t h => absurd h ha'
        obtain ⟨t, ht, ht0, ht1⟩ := (hslack.and (Ioo_mem_nhdsGT (zero_lt_one' ℝ))).exists
        obtain ⟨r, hr1, hr2⟩ := exists_mix_pay hU hV hmono hpos hne ht0 ht1
        have hra : P.agentPayoff a r = P.agentPayoff a q := by
          rw [hr1, hca]
          ring
        have := hq3 r (hra ▸ hq1) fun a' ha' => by
          rw [hra, hr1]
          exact (ht a' ha').le
        have := mul_le_mul_of_nonneg_left hccost ht0.le
        linarith
      rw [hcq, hconst, hconst]
      linarith [hH hb.le]
  -- So it is as cheap as the second-best contract, and there is only one cheapest contract.
  have hcost := h.sum_le hk hW hq1 hqic
  suffices hpq : pay = q from hpq ▸ hqmono
  by_contra hne
  obtain ⟨r, hr1, hr2⟩ := exists_mix_pay hU hV hmono hpos hne one_half_pos one_half_lt_one
  have h1 := h.1.1
  have h2 := hq3 pay h.1.1 fun a' _ => h.1.2 a'
  have := h.sum_le hk hW (pay' := r) (by rw [hr1]; linarith) fun a' => by
    rw [hr1, hr1]
    linarith [h.1.2 a', hqic a']
  linarith

end Separable

end ContractProblem

end

end GameTheoryLib
