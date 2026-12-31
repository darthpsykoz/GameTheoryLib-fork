module

public import GameTheoryLib.Information.Communication.Signalling
public import Mathlib.Topology.Instances.NNReal.Lemmas

import GameTheoryLib.MathlibExtras.StdSimplex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Signals in a market

A seller knows if a good has the low or the high quality. The seller can send a signal, for example
a warranty. A longer warranty costs more, but it costs less for a good of high quality. Then the
buyers pay the expected quality.

There are many equilibria, but only one outcome passes the intuitive criterion. With low quality,
the seller sends no signal. With high quality, the seller sends the smallest signal that is not
worth imitating.
-/

namespace GameTheoryLib.SignallingGame

public section

open Convexity MathlibExtras Experiment Filter Topology
open scoped NNReal

/-- The type `true` has the high quality, and `false` has the low quality. The seller gets the price
minus the cost `c t s` of the signal. The buyer has a loss if the price is not equal to the quality
`θ t`, so the best price is the expected quality. -/
@[expose]
noncomputable def market (θ : Bool → ℝ) (c : Bool → ℝ≥0 → ℝ) : SignallingGame Bool ℝ≥0 ℝ where
  senderPayoff t s a := a - c t s
  receiverPayoff t _ a := -(a - θ t) ^ 2

variable {θ : Bool → ℝ} {c : Bool → ℝ≥0 → ℝ} {μ : StdSimplex ℝ Bool} {s : ℝ≥0}

/-- The only best reply is the expected quality. -/
theorem isBestReply_market_iff {β : StdSimplex ℝ Bool} {α : StdSimplex ℝ ℝ} :
    (market θ c).IsBestReply s β α ↔ α = .single (β.iConvexComb θ) := by
  have hval (a : ℝ) : (β.iConvexComb fun t => (market θ c).receiverPayoff t s a) =
      -(a - β.iConvexComb θ) ^ 2 + (β.iConvexComb θ ^ 2 - β.iConvexComb fun t => θ t ^ 2) := by
    have : (fun t => (market θ c).receiverPayoff t s a) =
        fun t => (2 * a * θ t - θ t ^ 2) + -a ^ 2 := by
      funext t
      simp only [market]
      ring
    rw [this, iConvexComb_add_const, iConvexComb_sub, iConvexComb_const_mul]
    ring
  simp only [IsBestReply, hval]
  constructor
  · intro h
    rw [← StdSimplex.support_weights_eq_singleton]
    refine (Finset.eq_singleton_iff_nonempty_unique_mem).2
      ⟨α.support_weights_nonempty, fun a ha => ?_⟩
    have := h a ha (β.iConvexComb θ)
    rw [sub_self] at this
    have h₀ : (a - β.iConvexComb θ) ^ 2 ≤ 0 := by linarith
    exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h₀ (sq_nonneg _)))
  · rintro rfl a ha b
    rw [StdSimplex.support_weights_eq_singleton.2 rfl, Finset.mem_singleton] at ha
    rw [ha, sub_self]
    linarith [sq_nonneg (b - β.iConvexComb θ)]

/-- The payoff for a certain price. -/
private theorem iConvexComb_single_market (t : Bool) (a : ℝ) :
    (StdSimplex.single (R := ℝ) a).iConvexComb ((market θ c).senderPayoff t s) = a - c t s := by
  rw [iConvexComb_single]
  rfl

private theorem weights_add (β : StdSimplex ℝ Bool) : β.weights true + β.weights false = 1 := by
  have := iConvexComb_eq_univ_sum β fun _ => (1 : ℝ)
  rw [iConvexComb_const, Fintype.sum_bool, mul_one, mul_one] at this
  exact this.symm

private theorem price_eq (β : StdSimplex ℝ Bool) :
    β.iConvexComb θ = θ true - β.weights false * (θ true - θ false) := by
  rw [iConvexComb_eq_univ_sum, Fintype.sum_bool]
  linear_combination θ true * weights_add β

/-- The assumptions on the market. The cost of a signal is continuous and increases with the signal.
A higher signal costs less for the high quality. The signal `s₁` is so costly for the low quality
that it is not worth to imitate the high quality with it, and it is the smallest such signal. -/
structure IsRegularMarket (θ : Bool → ℝ) (c : Bool → ℝ≥0 → ℝ) (s₁ : ℝ≥0) : Prop where
  /-- The high quality is better. -/
  quality_lt : θ false < θ true
  /-- The costs are continuous. -/
  continuous_cost : ∀ t, Continuous (c t)
  /-- The costs increase with the signal. -/
  strictMono_cost : ∀ t, StrictMono (c t)
  /-- The low quality has to pay any amount for a high signal. -/
  tendsto_cost : Tendsto (c false) atTop atTop
  /-- More signals cost less for the high quality. -/
  strictMono_sub : StrictMono fun s => c false s - c true s
  /-- The low quality is indifferent between no signal and imitation. -/
  cost_eq : c false s₁ = c false 0 + (θ true - θ false)

/-- The smallest signal that is not worth imitating exists. -/
theorem exists_cost_eq (hc : Continuous (c false)) (hlim : Tendsto (c false) atTop atTop) {s : ℝ≥0}
    {x : ℝ} (hx : c false s ≤ x) : ∃ s', s ≤ s' ∧ c false s' = x := by
  obtain ⟨b, hb, hsb⟩ := ((hlim.eventually_ge_atTop x).and (eventually_ge_atTop s)).exists
  obtain ⟨s', hs', h⟩ := intermediate_value_Icc hsb hc.continuousOn ⟨hx, hb⟩
  exact ⟨s', hs'.1, h⟩

/-- The low quality sends no signal, and the high quality sends `s₁`. -/
@[expose]
noncomputable def separatingRule (s₁ : ℝ≥0) : Experiment Bool ℝ≥0 :=
  deterministic fun t => if t then s₁ else 0

/-- The belief is the high quality for signals from `s₁` on, and otherwise the low quality. -/
@[expose]
noncomputable def separatingBelief (s₁ s : ℝ≥0) : StdSimplex ℝ Bool := .single (decide (s₁ ≤ s))

/-- The price is the quality of the belief. -/
@[expose]
noncomputable def separatingPrice (θ : Bool → ℝ) (s₁ : ℝ≥0) : Experiment ℝ≥0 ℝ :=
  deterministic fun s => θ (decide (s₁ ≤ s))

variable {s₁ : ℝ≥0}

private theorem IsRegularMarket.pos (h : IsRegularMarket θ c s₁) : 0 < s₁ := by
  refine (h.strictMono_cost false).lt_iff_lt.1 ?_
  rw [h.cost_eq]
  linarith [h.quality_lt]

/-- The high quality gains from the signal `s₁`. -/
private theorem IsRegularMarket.gain (h : IsRegularMarket θ c s₁) :
    θ false - c true 0 < θ true - c true s₁ := by
  have h₁ := h.strictMono_sub h.pos
  have h₂ := h.cost_eq
  simp only at h₁
  linarith

/-- **An equilibrium that shows the quality.** The separating rules are a sequential equilibrium for
each prior. -/
theorem IsRegularMarket.isSequentialEquilibrium (h : IsRegularMarket θ c s₁)
    (μ : StdSimplex ℝ Bool) :
    (market θ c).IsSequentialEquilibrium μ (separatingRule s₁) (separatingPrice θ s₁)
      (separatingBelief s₁) := by
  have hpos := h.pos
  refine ⟨fun t s hs s' => ?_, fun s => ?_, fun s f => ?_⟩
  · have hs : s = if t then s₁ else 0 := by
      simpa [separatingRule, deterministic, StdSimplex.support_weights_eq_singleton.2 rfl] using hs
    simp only [separatingPrice, deterministic, iConvexComb_single_market]
    have hmono := (h.strictMono_cost t).monotone
    by_cases hs' : s₁ ≤ s'
    · have := hmono hs'
      cases t
      · subst hs
        simp only [hs', hpos.not_ge, decide_true, decide_false, Bool.false_eq_true, ite_false]
        linarith [h.cost_eq]
      · subst hs
        simp only [hs', le_refl, decide_true]
        linarith
    · have := hmono (zero_le : 0 ≤ s')
      cases t
      · subst hs
        simp only [hs', hpos.not_ge, decide_false, Bool.false_eq_true, ite_false]
        linarith
      · subst hs
        simp only [hs', le_refl, decide_true, decide_false]
        linarith [h.gain]
  · rw [isBestReply_market_iff, separatingBelief, iConvexComb_single]
    rfl
  · classical
    rw [weights_iConvexComb_apply, separatingBelief, iConvexComb_single, mul_comm,
      ← iConvexComb_const_mul]
    refine iConvexComb_congr fun t _ => ?_
    simp only [separatingRule, deterministic, StdSimplex.weights_single]
    cases t
    · by_cases hs : s = 0
      · subst hs
        simp [hpos.not_ge]
      · simp [Ne.symm hs]
    · by_cases hs : s = s₁
      · subst hs
        simp
      · simp [Ne.symm hs]

private theorem single_mem_replies {B : Set Bool} {t : Bool} (ht : t ∈ B) :
    .single (θ t) ∈ (market θ c).replies s B :=
  ⟨.single t, by
    rw [StdSimplex.support_weights_eq_singleton.2 rfl]
    simpa using ht, isBestReply_market_iff.2 (by rw [iConvexComb_single])⟩

/-- **The equilibrium passes the intuitive criterion.** -/
theorem IsRegularMarket.not_failsIntuitiveCriterion (h : IsRegularMarket θ c s₁)
    (μ : StdSimplex ℝ Bool) :
    ¬ (market θ c).FailsIntuitiveCriterion (separatingRule s₁) (separatingPrice θ s₁) := by
  have heq := h.isSequentialEquilibrium μ
  have hpos := h.pos
  have hL : (market θ c).typePayoff (separatingRule s₁) (separatingPrice θ s₁) false =
      θ false - c false 0 := by
    simp [typePayoff, separatingRule, separatingPrice, deterministic, market, hpos.not_ge]
  have hH : (market θ c).typePayoff (separatingRule s₁) (separatingPrice θ s₁) true =
      θ true - c true s₁ := by
    simp [typePayoff, separatingRule, separatingPrice, deterministic, market]
  rintro ⟨s, t, ht, hfail⟩
  have h₁ := hfail _ (single_mem_replies ht)
  rw [iConvexComb_single_market] at h₁
  cases t
  · rw [hL] at h₁
    linarith [(h.strictMono_cost false).monotone (zero_le : 0 ≤ s)]
  · rw [hH] at h₁
    have hs : s < s₁ := (h.strictMono_cost true).lt_iff_lt.1 (by linarith)
    -- Below `s₁`, the low quality can also gain, so the price can be low.
    have hlow : false ∉ (market θ c).losers (separatingRule s₁) (separatingPrice θ s₁) s := by
      intro hf
      have := hf _ (single_mem_replies (t := true) (Set.mem_univ _))
      rw [iConvexComb_single_market, hL] at this
      linarith [h.strictMono_cost false hs, h.cost_eq]
    have h₂ := hfail _ (single_mem_replies hlow)
    rw [iConvexComb_single_market, hH] at h₂
    linarith [h.gain, (h.strictMono_cost true).monotone (zero_le : 0 ≤ s)]

/-- **Only one outcome passes the intuitive criterion.** Let both qualities have a positive
probability. In each sequential equilibrium that passes the intuitive criterion, the low quality
sends no signal and gets the price `θ false`, and the high quality sends the signal `s₁` and gets
the price `θ true`. This does not depend on the prior.

Reference: Kreps & Sobel, *Signalling*, in *Handbook of Game Theory* 2 (1994), Propositions 5 and 6.
There, the sender also proposes the price, and there can be more than two types. -/
theorem IsRegularMarket.eq_of_not_failsIntuitiveCriterion (h : IsRegularMarket θ c s₁)
    (hμ : ∀ t, μ.weights t ≠ 0) {σ : Experiment Bool ℝ≥0} {ρ : Experiment ℝ≥0 ℝ}
    {β : ℝ≥0 → StdSimplex ℝ Bool} (heq : (market θ c).IsSequentialEquilibrium μ σ ρ β)
    (hint : ¬ (market θ c).FailsIntuitiveCriterion σ ρ) :
    σ = separatingRule s₁ ∧ ρ 0 = .single (θ false) ∧ ρ s₁ = .single (θ true) := by
  classical
  obtain ⟨hsender, hreply, hpost⟩ := heq
  let U := (market θ c).typePayoff σ ρ
  have hρ (s : ℝ≥0) : ρ s = .single ((β s).iConvexComb θ) := isBestReply_market_iff.1 (hreply s)
  have hU {t : Bool} {s : ℝ≥0} (hs : s ∈ (σ t).weights.support) :
      U t = (β s).iConvexComb θ - c t s := by
    rw [← iConvexComb_single_market, ← hρ]
    exact hsender.typePayoff_eq hs
  have hle (t : Bool) (s : ℝ≥0) : (β s).iConvexComb θ - c t s ≤ U t := by
    rw [← iConvexComb_single_market, ← hρ]
    exact hsender.le_typePayoff t s
  have hD : 0 < θ true - θ false := sub_pos.2 h.quality_lt
  have hprice_le (β : StdSimplex ℝ Bool) : β.iConvexComb θ ≤ θ true := by
    rw [price_eq]
    linarith [mul_nonneg (β.weights_nonneg false) hD.le]
  have hprice_ge (β : StdSimplex ℝ Bool) : θ false ≤ β.iConvexComb θ := by
    rw [price_eq]
    have h₁ : β.weights false ≤ 1 := by linarith [weights_add β, β.weights_nonneg true]
    linarith [mul_le_mul_of_nonneg_right h₁ hD.le]
  -- Bayes' rule for a used signal.
  have hbayes (s : ℝ≥0) (t : Bool) :
      (μ.iConvexComb σ).weights s * (β s).weights t = μ.weights t * (σ t).weights s := by
    have := hpost s fun t' => if t' = t then 1 else 0
    rw [iConvexComb_ite, mul_one] at this
    rw [this, ← iConvexComb_ite]
    refine iConvexComb_congr fun t' _ => ?_
    split_ifs with h
    · rw [h, mul_one]
    · rw [mul_zero]
  -- If a signal is too costly for the low quality, then the high quality can use it.
  have hdev (s : ℝ≥0) (hs : θ true - c false s < U false) : θ true - c true s ≤ U true := by
    by_contra! hlt
    have hloser : false ∈ (market θ c).losers σ ρ s := by
      rintro α ⟨β', -, hα⟩
      rw [isBestReply_market_iff.1 hα, iConvexComb_single_market]
      exact (sub_le_sub_right (hprice_le β') _).trans_lt hs
    refine hint ⟨s, true, fun hf => ?_, ?_⟩
    · have := hf _ (single_mem_replies (t := true) (Set.mem_univ _))
      rw [iConvexComb_single_market] at this
      exact this.not_gt hlt
    · rintro α ⟨β', hβ', hα⟩
      have hzero : β'.weights false = 0 := by
        by_contra hne
        exact hβ' false (Finsupp.mem_support_iff.2 hne) hloser
      rw [isBestReply_market_iff.1 hα, iConvexComb_single_market, price_eq, hzero, zero_mul,
        sub_zero]
      exact hlt
  -- The same holds at the smallest such signal.
  have hdev' (s : ℝ≥0) (hs : θ true - c false s ≤ U false) : θ true - c true s ≤ U true := by
    refine le_of_tendsto (x := 𝓝[>] s) (f := fun s' => θ true - c true s')
      ((continuous_const.sub (h.continuous_cost true)).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds) ?_
    filter_upwards [self_mem_nhdsWithin] with s' hs'
    exact hdev s' ((sub_lt_sub_left (h.strictMono_cost false hs') _).trans_le hs)
  -- The two qualities do not send the same signal.
  have hsep {s : ℝ≥0} (hs : s ∈ (σ false).weights.support) (hs' : s ∈ (σ true).weights.support) :
      False := by
    obtain ⟨s', hss', hs'c⟩ := exists_cost_eq (h.continuous_cost false) h.tendsto_cost
      (s := s) (x := c false s + (θ true - (β s).iConvexComb θ)) (by linarith [hprice_le (β s)])
    have hlow : 0 < (β s).weights false := by
      refine ((β s).weights_nonneg false).lt_of_ne' fun h₀ => ?_
      have := hbayes s false
      rw [h₀, mul_zero] at this
      exact mul_ne_zero (hμ false) (Finsupp.mem_support_iff.1 hs) this.symm
    have hlt : s < s' := by
      refine (h.strictMono_cost false).lt_iff_lt.1 ?_
      rw [hs'c, price_eq]
      linarith [mul_pos hlow hD]
    have h₁ := hdev' s' (by rw [hU hs, hs'c]; linarith)
    rw [hU hs'] at h₁
    have h₂ := h.strictMono_sub hlt
    simp only at h₂
    linarith
  have hprice {t : Bool} {s : ℝ≥0} (hs : s ∈ (σ t).weights.support)
      (hs' : s ∉ (σ !t).weights.support) : (β s).iConvexComb θ = θ t := by
    have h₀ : (β s).weights (!t) = 0 := by
      have := hbayes s !t
      rw [Finsupp.notMem_support_iff.1 hs', mul_zero] at this
      exact (mul_eq_zero.1 this).resolve_left
        (Finsupp.mem_support_iff.1 (mem_support_iConvexComb hμ hs))
    have h₁ := weights_add (β s)
    rw [price_eq]
    cases t
    · rw [Bool.not_false] at h₀
      rw [h₀, zero_add] at h₁
      rw [h₁]
      ring
    · rw [Bool.not_true] at h₀
      rw [h₀]
      ring
  have hlowsig {s : ℝ≥0} (hs : s ∈ (σ false).weights.support) : s = 0 := by
    have h₁ := hle false 0
    rw [hU hs, hprice hs fun h' => hsep hs h'] at h₁
    refine le_antisymm ((h.strictMono_cost false).le_iff_le.1 ?_) (zero_le : 0 ≤ s)
    linarith [hprice_ge (β 0)]
  have hσ₀ : σ false = .single 0 := by
    rw [← StdSimplex.support_weights_eq_singleton]
    exact Finset.eq_singleton_iff_nonempty_unique_mem.2
      ⟨(σ false).support_weights_nonempty, fun s hs => hlowsig hs⟩
  have h0 : (0 : ℝ≥0) ∈ (σ false).weights.support := by
    rw [StdSimplex.support_weights_eq_singleton.2 hσ₀]
    exact Finset.mem_singleton_self _
  have hp0 := hprice h0 fun h' => hsep h0 h'
  have hUlow : U false = θ false - c false 0 := by rw [hU h0, hp0]
  have hhighsig {s : ℝ≥0} (hs : s ∈ (σ true).weights.support) : s = s₁ := by
    have hp := hprice hs fun h' => hsep h' hs
    refine le_antisymm ((h.strictMono_cost true).le_iff_le.1 ?_)
      ((h.strictMono_cost false).le_iff_le.1 ?_)
    · have := hdev' s₁ (by rw [hUlow, h.cost_eq]; linarith)
      rw [hU hs, hp] at this
      linarith
    · have := hle false s
      rw [hp, hUlow] at this
      rw [h.cost_eq]
      linarith
  have hσ₁ : σ true = .single s₁ := by
    rw [← StdSimplex.support_weights_eq_singleton]
    exact Finset.eq_singleton_iff_nonempty_unique_mem.2
      ⟨(σ true).support_weights_nonempty, fun s hs => hhighsig hs⟩
  have h1 : s₁ ∈ (σ true).weights.support := by
    rw [StdSimplex.support_weights_eq_singleton.2 hσ₁]
    exact Finset.mem_singleton_self _
  refine ⟨funext fun t => ?_, by rw [hρ, hp0], by rw [hρ, hprice h1 fun h' => hsep h' h1]⟩
  cases t
  · simpa [separatingRule, deterministic] using hσ₀
  · simpa [separatingRule, deterministic] using hσ₁

/-- **An equilibrium that hides the quality.** Both qualities send no signal, and the price is the
expected quality. After all other signals, the buyers believe in the low quality. -/
theorem IsRegularMarket.isSequentialEquilibrium_pooling (h : IsRegularMarket θ c s₁)
    (μ : StdSimplex ℝ Bool) :
    (market θ c).IsSequentialEquilibrium μ (fun _ => .single 0)
      (fun s => .single (if s = 0 then μ.iConvexComb θ else θ false))
      (fun s => if s = 0 then μ else .single false) := by
  have hge : θ false ≤ μ.iConvexComb θ := by
    rw [← iConvexComb_const μ (θ false)]
    refine iConvexComb_mono fun t _ => ?_
    cases t
    · exact le_rfl
    · exact h.quality_lt.le
  refine ⟨fun t s hs s' => ?_, fun s => ?_, fun s f => ?_⟩
  · have hs : s = 0 := by
      simpa [StdSimplex.support_weights_eq_singleton.2 rfl] using hs
    subst hs
    rw [iConvexComb_single_market, iConvexComb_single_market]
    by_cases hs' : s' = 0
    · rw [hs']
    · simp only [hs', ite_false, ite_true]
      linarith [(h.strictMono_cost t).monotone (zero_le : 0 ≤ s')]
  · rw [isBestReply_market_iff]
    by_cases hs : s = 0
    · simp only [hs, ite_true]
    · simp only [hs, ite_false, iConvexComb_single]
  · rw [iConvexComb_const, iConvexComb_const_mul]
    by_cases hs : s = 0
    · simp [hs]
    · simp [Ne.symm hs]

end

end GameTheoryLib.SignallingGame
