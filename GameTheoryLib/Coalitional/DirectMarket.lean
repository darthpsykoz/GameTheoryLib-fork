module

public import GameTheoryLib.Coalitional.Market
public import Mathlib.Algebra.Order.Pi
public import Mathlib.Data.Matrix.Mul

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Compact

/-!
# Competitive payoffs and the direct market

In a market, goods can have prices. For given prices, each player chooses a bundle that earns the
most money after paying for it. If the market clears, then the money that each player ends up with
is a competitive payoff. Competitive payoffs are always in the core of the game of the market, but
the core can contain more. See `GameTheoryLib.Examples.Coalitional.OnePrice`.

Every game has a direct market. The goods are the working hours of the players, and each coalition
is a firm that needs the same time from all its members. In this market, the core and the
competitive payoffs are the same: an element of the core gives the wages. This is a theorem of
Shapley and Shubik.
-/

namespace GameTheoryLib

open Set Filter Topology

public section

namespace Market

variable {N L : Type*} [Fintype N] [Fintype L]

/-- The market clears for the prices `p` and the bundles `x`, and the bundle of each player earns
the most money after paying for it.

Reference: Kannai, *The Core and Balancedness*, in: *Handbook of Game Theory* 1 (1992), ch. 12,
equation (7.8). -/
structure IsCompetitive (m : Market N L) (p : L → ℝ) (x : N → L → ℝ) : Prop where
  /-- The bundles share the goods of all players. -/
  mem_allocations : x ∈ m.allocations Finset.univ
  /-- No other bundle earns more money. -/
  production_sub_le : ∀ i y, 0 ≤ y → m.production i y - p ⬝ᵥ y ≤ m.production i (x i) - p ⬝ᵥ x i

/-- The money that each player has after production and trade: the player pays for the goods in
the bundle and is paid for the own goods.

Reference: Kannai, *The Core and Balancedness*, in: *Handbook of Game Theory* 1 (1992), ch. 12,
equation (7.7). -/
@[expose]
def payoff (m : Market N L) (p : L → ℝ) (x : N → L → ℝ) (i : N) : ℝ :=
  m.production i (x i) - p ⬝ᵥ (x i - m.endowment i)

/-- The payoffs for all prices and bundles for which the market clears. -/
@[expose]
def competitivePayoffs (m : Market N L) : Set (N → ℝ) :=
  {z | ∃ p x, m.IsCompetitive p x ∧ m.payoff p x = z}

/-- **Competitive payoffs are in the core.** -/
theorem competitivePayoffs_subset_core (m : Market N L) : m.competitivePayoffs ⊆ m.game.core := by
  rintro _ ⟨p, x, h, rfl⟩
  have hS (S : Finset N) : m.game.worth S ≤ ∑ i ∈ S, m.payoff p x i := by
    obtain ⟨y, hy, hyS⟩ := (m.isGreatest_worth_game S).1
    have h₁ : ∑ i ∈ S, p ⬝ᵥ y i = ∑ i ∈ S, p ⬝ᵥ m.endowment i := by
      rw [← dotProduct_sum, hy.2.2, dotProduct_sum]
    calc m.game.worth S = ∑ i ∈ S, (m.production i (y i) - p ⬝ᵥ y i + p ⬝ᵥ m.endowment i) := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, h₁, ← hyS]
          ring
      _ ≤ _ := Finset.sum_le_sum fun i _ => by
          have := h.production_sub_le i (y i) (hy.1 i)
          rw [payoff, dotProduct_sub]
          linarith
  refine ⟨le_antisymm ?_ (hS _), hS⟩
  have h₁ : ∑ i, p ⬝ᵥ (x i - m.endowment i) = 0 := by
    rw [← dotProduct_sum, Finset.sum_sub_distrib, h.mem_allocations.2.2, sub_self,
      dotProduct_zero]
  simp only [payoff, Finset.sum_sub_distrib, h₁, sub_zero]
  exact (m.isGreatest_worth_game _).2 ⟨x, h.mem_allocations, rfl⟩

end Market

namespace CoalitionalGame

variable {N : Type*} [Fintype N] [DecidableEq N] (G : CoalitionalGame N ℝ)

/-- The ways to divide the time `x i` of each player `i` among the coalitions. All members of `S`
work in `S` for the time `w S`. -/
@[expose]
def timeShares (x : N → ℝ) : Set (Finset N → ℝ) :=
  {w | (∀ S, 0 ≤ w S) ∧ w ∅ = 0 ∧ ∀ i, ∑ S with i ∈ S, w S = x i}

/-- The largest amount of money that the coalitions can make if each player `i` works for the time
`x i`. In one unit of time, the coalition `S` makes its worth.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), equation (18.88). -/
@[expose]
noncomputable def directProduction (x : N → ℝ) : ℝ :=
  sSup ((fun w => ∑ S, w S * G.worth S) '' timeShares x)

variable {G} {x y : N → ℝ} {w : Finset N → ℝ}

/-- If each player `i` earns `a i` in one unit of time, then we can add up the wages by coalitions
or by players. -/
theorem sum_mul_sum_of_mem_timeShares (hw : w ∈ timeShares x) (a : N → ℝ) :
    ∑ S, w S * ∑ i ∈ S, a i = a ⬝ᵥ x := by
  simp only [dotProduct, ← hw.2.2, Finset.mul_sum, Finset.sum_filter, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [← Finset.sum_filter, Finset.filter_univ_mem]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

private theorem le_sum_of_mem_timeShares (hw : w ∈ timeShares x) (S : Finset N) :
    w S ≤ ∑ i, x i := by
  have hx (i : N) : 0 ≤ x i := hw.2.2 i ▸ Finset.sum_nonneg fun S _ => hw.1 S
  rcases S.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
  · exact hw.2.1.trans_le (Finset.sum_nonneg fun i _ => hx i)
  · calc w S ≤ ∑ S with i ∈ S, w S :=
          Finset.single_le_sum (fun S _ => hw.1 S) (by simpa using hi)
      _ = x i := hw.2.2 i
      _ ≤ _ := Finset.single_le_sum (fun i _ => hx i) (Finset.mem_univ i)

private theorem isClosed_timeShares :
    IsClosed {q : (Finset N → ℝ) × (N → ℝ) | q.1 ∈ timeShares q.2} := by
  have h₁ : IsClosed {q : (Finset N → ℝ) × (N → ℝ) | ∀ S, 0 ≤ q.1 S} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun S => isClosed_le (by fun_prop) (by fun_prop)
  have h₂ : IsClosed {q : (Finset N → ℝ) × (N → ℝ) | q.1 ∅ = 0} :=
    isClosed_eq (by fun_prop) (by fun_prop)
  have h₃ : IsClosed {q : (Finset N → ℝ) × (N → ℝ) | ∀ i, ∑ S with i ∈ S, q.1 S = q.2 i} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun i => isClosed_eq (by fun_prop) (by fun_prop)
  exact h₁.inter (h₂.inter h₃)

/-- Everybody can work alone. -/
theorem single_mem_timeShares (hx : 0 ≤ x) :
    (∑ i, Pi.single {i} (x i) : Finset N → ℝ) ∈ timeShares x := by
  refine ⟨fun S => ?_, ?_, fun i => ?_⟩
  · rw [Finset.sum_apply]
    exact Finset.sum_nonneg fun i _ => (Pi.single_nonneg.2 (hx i) :
      0 ≤ (Pi.single {i} (x i) : Finset N → ℝ)) S
  · simp [Finset.sum_apply, eq_comm (a := (∅ : Finset N))]
  · simp only [Finset.sum_apply]
    rw [Finset.sum_comm]
    simp [Finset.sum_pi_single']

/-- The maximum in the definition of the production function is attained. -/
theorem isGreatest_directProduction (G : CoalitionalGame N ℝ) (hx : 0 ≤ x) :
    IsGreatest ((fun w => ∑ S, w S * G.worth S) '' timeShares x) (G.directProduction x) := by
  have hc : IsCompact (timeShares x) := (isCompact_Icc (a := (0 : Finset N → ℝ))
    (b := fun _ => ∑ i, x i)).of_isClosed_subset
      (isClosed_timeShares.preimage (by fun_prop : Continuous fun w => (w, x)))
      fun w hw => ⟨hw.1, le_sum_of_mem_timeShares hw⟩
  exact (hc.image (by fun_prop)).isGreatest_sSup ⟨_, _, single_mem_timeShares hx, rfl⟩

theorem sum_mul_worth_le_directProduction (hx : 0 ≤ x) (hw : w ∈ timeShares x) :
    ∑ S, w S * G.worth S ≤ G.directProduction x :=
  (G.isGreatest_directProduction hx).2 ⟨w, hw, rfl⟩

/-- Wages that cover the worth of each coalition cover the whole production. It is enough to look
at the coalitions of players who have time. -/
theorem directProduction_le (hx : 0 ≤ x) {a : N → ℝ}
    (ha : ∀ S, (∀ i ∈ S, x i ≠ 0) → G.worth S ≤ ∑ i ∈ S, a i) :
    G.directProduction x ≤ a ⬝ᵥ x := by
  obtain ⟨w, hw, h⟩ := (G.isGreatest_directProduction hx).1
  rw [← h, ← sum_mul_sum_of_mem_timeShares hw]
  refine Finset.sum_le_sum fun S _ => ?_
  by_cases hS : ∀ i ∈ S, x i ≠ 0
  · exact mul_le_mul_of_nonneg_left (ha S hS) (hw.1 S)
  · push Not at hS
    obtain ⟨i, hi, hxi⟩ := hS
    have h₁ := (Finset.sum_eq_zero_iff_of_nonneg fun S _ => hw.1 S).1 ((hw.2.2 i).trans hxi) S
      (by simpa using hi)
    simp [h₁]

/-- It does not pay to divide the time into two parts.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Lemma 18.38. -/
theorem directProduction_add_le (hx : 0 ≤ x) (hy : 0 ≤ y) :
    G.directProduction x + G.directProduction y ≤ G.directProduction (x + y) := by
  obtain ⟨v, hv, h₁⟩ := (G.isGreatest_directProduction hx).1
  obtain ⟨w, hw, h₂⟩ := (G.isGreatest_directProduction hy).1
  refine le_of_eq_of_le ?_ (sum_mul_worth_le_directProduction (w := v + w) (add_nonneg hx hy)
    ⟨fun S => add_nonneg (hv.1 S) (hw.1 S), by simp [hv.2.1, hw.2.1], fun i => ?_⟩)
  · simp [← h₁, ← h₂, add_mul, Finset.sum_add_distrib]
  · simp [Finset.sum_add_distrib, hv.2.2, hw.2.2]

/-- In a part `c` of the time, the coalitions make at least the part `c` of the money. -/
theorem mul_directProduction_le {c : ℝ} (hc : 0 ≤ c) (hx : 0 ≤ x) :
    c * G.directProduction x ≤ G.directProduction (c • x) := by
  obtain ⟨w, hw, h⟩ := (G.isGreatest_directProduction hx).1
  refine le_of_eq_of_le ?_ (sum_mul_worth_le_directProduction (w := c • w) (smul_nonneg hc hx)
    ⟨fun S => mul_nonneg hc (hw.1 S), by simp [hw.2.1], fun i => ?_⟩)
  · simp [← h, Finset.mul_sum, mul_assoc]
  · simp [← Finset.mul_sum, hw.2.2]

/-- The production function is concave.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Corollary 18.39. -/
theorem concaveOn_directProduction (G : CoalitionalGame N ℝ) :
    ConcaveOn ℝ (Ici 0) G.directProduction :=
  ⟨convex_Ici 0, fun _ hx _ hy _ _ ha hb _ =>
    (add_le_add (mul_directProduction_le ha hx) (mul_directProduction_le hb hy)).trans
      (directProduction_add_le (smul_nonneg ha hx) (smul_nonneg hb hy))⟩

/-- The production function is continuous.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Exercise 18.40. -/
theorem continuousOn_directProduction (G : CoalitionalGame N ℝ) :
    ContinuousOn G.directProduction (Ici 0) := by
  intro x hx
  replace hx : 0 ≤ x := hx
  refine tendsto_order.2 ⟨fun c hc => ?_, fun c hc => ?_⟩
  · -- Work as before for almost all the time, and alone for the rest.
    let v (i : N) : ℝ := G.worth {i}
    let g (d : ℝ) (y : N → ℝ) : ℝ := (1 - d) * G.directProduction x + v ⬝ᵥ (y - (1 - d) • x)
    have hg : Continuous fun q : ℝ × (N → ℝ) => g q.1 q.2 := by
      simp only [g, dotProduct]
      fun_prop
    have h₀ : ∀ᶠ d in 𝓝[>] (0 : ℝ), c < g d x := by
      refine (((hg.comp (Continuous.prodMk_left x)).tendsto 0).mono_left
        nhdsWithin_le_nhds).eventually (lt_mem_nhds ?_)
      simpa [g] using hc
    obtain ⟨d, hd, hd₀, hd₁⟩ :=
      (h₀.and (Ioo_mem_nhdsGT (zero_lt_one' ℝ))).exists
    have h₁ : ∀ᶠ y in 𝓝[Ici 0] x, c < g d y :=
      (((hg.comp (Continuous.prodMk_right d)).tendsto x).mono_left
        nhdsWithin_le_nhds).eventually (lt_mem_nhds hd)
    have h₂ : ∀ᶠ y in 𝓝[Ici 0] x, ∀ i, (1 - d) * x i ≤ y i := by
      refine eventually_all.2 fun i => ?_
      rcases (hx i).eq_or_lt with h | h
      · filter_upwards [self_mem_nhdsWithin] with y hy
        rw [← h]
        simpa using (hy : 0 ≤ y) i
      · have h₃ : (1 - d) * x i < x i := by
          have : 0 < d * x i := mul_pos hd₀ h
          linarith
        filter_upwards [nhdsWithin_le_nhds (((continuous_apply i).tendsto x).eventually
          (lt_mem_nhds h₃))] with y hy using hy.le
    filter_upwards [h₁, h₂] with y hy₁ hy₂
    have h₃ : 0 ≤ (1 - d) • x := smul_nonneg (by linarith) hx
    have h₄ : 0 ≤ y - (1 - d) • x := fun i => sub_nonneg.2 (hy₂ i)
    have h₅ : v ⬝ᵥ (y - (1 - d) • x) ≤ G.directProduction (y - (1 - d) • x) := by
      refine le_of_eq_of_le ?_
        (sum_mul_worth_le_directProduction h₄ (single_mem_timeShares h₄))
      simp only [Finset.sum_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      simp [dotProduct, v, Pi.single_apply, mul_comm]
    have h₆ := directProduction_add_le (G := G) h₃ h₄
    rw [add_sub_cancel] at h₆
    exact hy₁.trans_le
      ((add_le_add (mul_directProduction_le (by linarith) hx) h₅).trans h₆)
  · -- The amounts of time from which we can make `c` form a closed set.
    let K : Set ((Finset N → ℝ) × (N → ℝ)) :=
      (Icc 0 (fun _ => ∑ i, (x i + 1)) ×ˢ Icc 0 (x + 1)) ∩
        ({q | q.1 ∈ timeShares q.2} ∩ {q | c ≤ ∑ S, q.1 S * G.worth S})
    have hK : IsCompact K := (isCompact_Icc.prod isCompact_Icc).inter_right
      (isClosed_timeShares.inter (isClosed_le (by fun_prop) (by fun_prop)))
    have hxK : x ∉ Prod.snd '' K := by
      rintro ⟨⟨w, _⟩, ⟨-, hw, hcw⟩, rfl⟩
      exact hc.not_ge (hcw.trans (sum_mul_worth_le_directProduction hx hw))
    have h₁ : ∀ᶠ y in 𝓝 x, ∀ i, y i ≤ x i + 1 := eventually_all.2 fun i => by
      filter_upwards [((continuous_apply i).tendsto x).eventually
        (gt_mem_nhds (lt_add_one (x i)))] with y hy using hy.le
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds h₁, nhdsWithin_le_nhds
      ((hK.image continuous_snd).isClosed.isOpen_compl.mem_nhds hxK)] with y hy hy₁ hyK
    by_contra! h
    obtain ⟨w, hw, hwy⟩ := (G.isGreatest_directProduction hy).1
    exact hyK ⟨(w, y), ⟨⟨⟨hw.1, fun S => (le_sum_of_mem_timeShares hw S).trans
      (Finset.sum_le_sum fun i _ => hy₁ i)⟩, hy, hy₁⟩, hw, h.trans_eq hwy.symm⟩, rfl⟩

/-- **The direct market of a game.** The goods are the working hours of the players. Everybody can
hire the coalitions.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), proof of Theorem 18.37. -/
@[expose]
noncomputable def directMarket (G : CoalitionalGame N ℝ) : Market N N where
  endowment i := Pi.single i 1
  endowment_nonneg _ := Pi.single_nonneg.2 zero_le_one
  production _ := G.directProduction
  continuousOn_production _ := G.continuousOn_directProduction
  concaveOn_production _ := G.concaveOn_directProduction

omit [Fintype N] in
private theorem sum_single (S : Finset N) :
    ∑ i ∈ S, (Pi.single i 1 : N → ℝ) = fun i => if i ∈ S then 1 else 0 := by
  ext i
  simp [Finset.sum_apply, Pi.single_apply]

omit [Fintype N] in
private theorem indicator_nonneg (S : Finset N) : 0 ≤ fun i => if i ∈ S then (1 : ℝ) else 0 :=
  fun i => by dsimp only; split_ifs <;> simp

/-- In the direct market, a coalition makes the most money if one member hires everybody. -/
theorem worth_game_directMarket (G : CoalitionalGame N ℝ) (S : Finset N) :
    G.directMarket.game.worth S = G.directProduction fun i => if i ∈ S then 1 else 0 := by
  rw [Market.worth_game_of_superadditive (u := G.directProduction) (fun _ => rfl) ?_
    fun x y hx hy => directProduction_add_le hx hy]
  · exact congrArg _ (sum_single S)
  · refine le_antisymm ?_ ?_
    · simpa using directProduction_le (G := G) (x := 0) (a := 0) le_rfl fun S hS => by
        rw [Finset.eq_empty_of_forall_notMem fun i hi => hS i hi rfl]
        simp
    · simpa using mul_directProduction_le (G := G) (c := 0) (x := 0) le_rfl le_rfl

/-- In the direct market, each coalition is worth at least as much as in the game. -/
theorem worth_le_worth_directMarket (G : CoalitionalGame N ℝ) (S : Finset N) :
    G.worth S ≤ G.directMarket.game.worth S := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp
  rw [worth_game_directMarket]
  refine le_of_eq_of_le ?_ (sum_mul_worth_le_directProduction (w := Pi.single S 1)
    (indicator_nonneg S) ⟨fun R => ?_, by simp [hS.ne_empty.symm], fun i => ?_⟩)
  · simp [Pi.single_apply]
  · exact (Pi.single_nonneg.2 zero_le_one : 0 ≤ (Pi.single S 1 : Finset N → ℝ)) R
  · simp [Finset.sum_pi_single']

/-- **A totally balanced game is the game of its direct market.**

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Theorem 18.37. -/
theorem IsTotallyBalanced.game_directMarket (h : G.IsTotallyBalanced) :
    G.directMarket.game = G := by
  refine ext fun S => le_antisymm ?_ (G.worth_le_worth_directMarket S)
  obtain ⟨a, ha, haS⟩ := isTotallyBalanced_iff.1 h S
  rw [worth_game_directMarket, ← ha]
  refine (directProduction_le (a := a) (indicator_nonneg S) fun R hR => haS R fun i hi => ?_).trans
    (by simp [dotProduct])
  simpa using hR i hi

/-- An element of the core gives wages for the direct market, and with these wages each player
earns the payoff in the core. This holds for every game. -/
theorem core_subset_competitivePayoffs (G : CoalitionalGame N ℝ) :
    G.core ⊆ G.directMarket.competitivePayoffs := by
  intro a ha
  rcases isEmpty_or_nonempty N with hN | hN
  · exact ⟨0, 0, ⟨⟨fun i => isEmptyElim i, fun i => isEmptyElim i, by simp⟩,
      fun i => isEmptyElim i⟩, Subsingleton.elim _ _⟩
  -- Everybody hires all players for the same part of the time.
  let c : ℝ := (Fintype.card N : ℝ)⁻¹
  have hcard : (Fintype.card N : ℝ) ≠ 0 := by simp
  have hc : 0 ≤ c := by positivity
  have h₁ : (0 : N → ℝ) ≤ c • 1 := smul_nonneg hc zero_le_one
  have hle {y : N → ℝ} (hy : 0 ≤ y) : G.directProduction y ≤ a ⬝ᵥ y :=
    directProduction_le hy fun S _ => ha.2 S
  have heq : G.directProduction (c • 1) = a ⬝ᵥ (c • 1) := by
    refine (hle h₁).antisymm ?_
    have h₂ := mul_directProduction_le (G := G) hc (zero_le_one' (N → ℝ))
    have h₃ := G.worth_le_worth_directMarket Finset.univ
    rw [worth_game_directMarket, ← ha.1] at h₃
    refine le_trans ?_ h₂
    rw [dotProduct_smul, smul_eq_mul]
    refine mul_le_mul_of_nonneg_left ?_ hc
    simpa [dotProduct, Pi.one_def] using h₃
  refine ⟨a, fun _ => c • 1, ⟨⟨fun _ => h₁, fun i hi => absurd (Finset.mem_univ i) hi, ?_⟩,
    fun i y hy => ?_⟩, funext fun i => ?_⟩
  · ext i
    simp [directMarket, c, hcard, Finset.sum_apply, Pi.single_apply]
  · change G.directProduction y - _ ≤ G.directProduction (c • 1) - _
    linarith [hle hy]
  · change G.directProduction (c • 1) - a ⬝ᵥ (c • 1 - Pi.single i 1) = a i
    rw [heq, dotProduct_sub, dotProduct_single_one]
    ring

/-- **Theorem of Shapley and Shubik.** If the core of a game is not empty, then it is the set of
competitive payoffs of the direct market.

Reference: Kannai, *The Core and Balancedness*, in: *Handbook of Game Theory* 1 (1992), ch. 12,
§7, for totally balanced games. -/
theorem competitivePayoffs_directMarket (h : G.core.Nonempty) :
    G.directMarket.competitivePayoffs = G.core := by
  refine Subset.antisymm (fun z hz => ?_) G.core_subset_competitivePayoffs
  have hz := G.directMarket.competitivePayoffs_subset_core hz
  obtain ⟨a, ha⟩ := h
  have ha' := G.directMarket.competitivePayoffs_subset_core (G.core_subset_competitivePayoffs ha)
  exact ⟨hz.1.trans (ha'.1.symm.trans ha.1),
    fun S => (G.worth_le_worth_directMarket S).trans (hz.2 S)⟩

end CoalitionalGame

end

end GameTheoryLib
