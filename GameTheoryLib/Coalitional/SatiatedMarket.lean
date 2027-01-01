module

public import Mathlib.Analysis.InnerProductSpace.PiL2

import GameTheoryLib.MathlibExtras.KakutaniFan
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Tactic.Linarith

/-!
# Markets in which traders can have enough

In a market with fixed prices, a trader can only make some of the trades. So the set of trades is
bounded, and each trader has a best trade. Then a competitive equilibrium may not exist: a trader
with the best trade does not spend the whole budget. One way out are *dividends*. Trader `t` can
spend `c t` more than the income from the own sales (`IsDividendEquilibrium`).

* If each trader can make all small trades, then there is a dividend equilibrium in which all
  traders get the same dividend (`exists_isDividendEquilibrium`).
* In a dividend equilibrium, it is impossible to make all traders better off
  (`IsDividendEquilibrium.not_forall_lt`). If each trader has only one best trade, then the
  allocation is efficient (`IsDividendEquilibrium.isEfficient`).
* Dividends can reach too much: each efficient allocation is a dividend equilibrium if all trades
  are in the interior of the sets of possible trades
  (`exists_isDividendEquilibrium_of_isEfficient`).

Reference: Mertens, *Some Other Economic Applications of the Value*, in *Handbook of Game Theory* 3
(2002), ch. 58, §5 (Drèze and Müller 1980).
-/

namespace GameTheoryLib

public section

open Set Filter
open scoped Topology InnerProductSpace Pointwise

/-- A market in which the possible trades of each trader are a compact convex set. It contains zero,
so nobody has to trade. The utilities are concave and continuous.

Reference: Mertens, *Some Other Economic Applications of the Value* (2002), §5.2. -/
structure SatiatedMarket (T E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  /-- The possible trades of each trader. -/
  trades : T → Set E
  /-- The utility of a trade. -/
  utility : T → E → ℝ
  /-- The sets of trades are compact. -/
  isCompact_trades : ∀ t, IsCompact (trades t)
  /-- The sets of trades are convex. -/
  convex_trades : ∀ t, Convex ℝ (trades t)
  /-- Nobody has to trade. -/
  zero_mem_trades : ∀ t, 0 ∈ trades t
  /-- The utilities are concave. -/
  concaveOn_utility : ∀ t, ConcaveOn ℝ (trades t) (utility t)
  /-- The utilities are continuous. -/
  continuousOn_utility : ∀ t, ContinuousOn (utility t) (trades t)

namespace SatiatedMarket

variable {T E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (M : SatiatedMarket T E)

/-- Trader `t` has enough with the trade `x`: no possible trade is better. -/
@[expose]
def IsSatiated (t : T) (x : E) : Prop := ∀ y ∈ M.trades t, M.utility t y ≤ M.utility t x

/-- The trades are possible and add up to zero.

Reference: Mertens, *Some Other Economic Applications of the Value* (2002), §5.2. -/
@[expose]
def IsAllocation [Fintype T] (x : T → E) : Prop := (∀ t, x t ∈ M.trades t) ∧ ∑ t, x t = 0

/-- No allocation is better for some trader and not worse for the other ones. -/
@[expose]
def IsEfficient [Fintype T] (x : T → E) : Prop :=
  M.IsAllocation x ∧ ∀ y, M.IsAllocation y → (∀ t, M.utility t (x t) ≤ M.utility t (y t)) →
    ∀ t, M.utility t (y t) = M.utility t (x t)

/-- With the prices `q` and the dividends `c`, each trader makes the best trade that costs at most
the dividend. Without dividends, this is a competitive equilibrium.

Reference: Mertens, *Some Other Economic Applications of the Value* (2002), §5.2. -/
@[expose]
def IsDividendEquilibrium [Fintype T] (q : E) (c : T → ℝ) (x : T → E) : Prop :=
  M.IsAllocation x ∧ ∀ t, ⟪q, x t⟫_ℝ ≤ c t ∧
    ∀ y ∈ M.trades t, ⟪q, y⟫_ℝ ≤ c t → M.utility t y ≤ M.utility t (x t)

variable {M}

/-- Near `y`, on the way to another possible trade `z`, there are trades that are still better than
`r`. -/
private theorem exists_near {t : T} {y z : E} (hy : y ∈ M.trades t) (hz : z ∈ M.trades t) {r : ℝ}
    (hr : r < M.utility t y) : ∃ a ∈ Ioo (0 : ℝ) 1,
      r < M.utility t ((1 - a) • y + a • z) := by
  have hg (a : ℝ) (ha : a ∈ Icc (0 : ℝ) 1) : (1 - a) • y + a • z ∈ M.trades t :=
    M.convex_trades t hy hz (sub_nonneg.2 ha.2) ha.1 (by ring)
  have hcont : ContinuousOn (fun a : ℝ => M.utility t ((1 - a) • y + a • z)) (Icc 0 1) :=
    (M.continuousOn_utility t).comp (by fun_prop) hg
  have h₁ : ∀ᶠ a in 𝓝[Icc 0 1] (0 : ℝ), r < M.utility t ((1 - a) • y + a • z) :=
    (hcont 0 ⟨le_rfl, zero_le_one⟩).eventually_const_lt (by simpa using hr)
  have h₂ : 𝓝[Ioo 0 1] (0 : ℝ) ≤ 𝓝[Icc 0 1] 0 := nhdsWithin_mono _ Ioo_subset_Icc_self
  have : (𝓝[Ioo (0 : ℝ) 1] 0).NeBot := left_nhdsWithin_Ioo_neBot zero_lt_one
  obtain ⟨a, ha, ha'⟩ := (Filter.Eventually.and (h₂ h₁) self_mem_nhdsWithin).exists
  exact ⟨a, ha', ha⟩

private theorem inner_combo (q y z : E) (a : ℝ) :
    ⟪q, (1 - a) • y + a • z⟫_ℝ = (1 - a) * ⟪q, y⟫_ℝ + a * ⟪q, z⟫_ℝ := by
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]

variable [Fintype T] {q : E} {c : T → ℝ} {x : T → E}

/-- **Not everybody can be better off.** In a dividend equilibrium, no other allocation is strictly
better for all traders.

Reference: Mertens, *Some Other Economic Applications of the Value* (2002), §5.1. -/
theorem IsDividendEquilibrium.not_forall_lt [Nonempty T] (h : M.IsDividendEquilibrium q c x)
    {y : T → E} (hy : M.IsAllocation y) : ¬ ∀ t, M.utility t (x t) < M.utility t (y t) := by
  intro hlt
  have h₁ : ∑ t, ⟪q, x t⟫_ℝ < ∑ t, ⟪q, y t⟫_ℝ := by
    refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun t _ => ?_
    refine (h.2 t).1.trans_lt ?_
    by_contra! hle
    exact ((h.2 t).2 _ (hy.1 t) hle).not_gt (hlt t)
  rw [← inner_sum, ← inner_sum, hy.2, h.1.2] at h₁
  exact lt_irrefl _ h₁

/-- **The first welfare theorem with dividends.** If no trader has two different best trades, then
each dividend equilibrium is efficient.

Reference: Mertens, *Some Other Economic Applications of the Value* (2002), §5.1, where the
assumption is not mentioned. -/
theorem IsDividendEquilibrium.isEfficient (h : M.IsDividendEquilibrium q c x)
    (hM : ∀ t, ∀ y ∈ M.trades t, ∀ z ∈ M.trades t, M.IsSatiated t y → M.IsSatiated t z → y = z) :
    M.IsEfficient x := by
  refine ⟨h.1, fun y hy hle => ?_⟩
  -- A trade which is not worse does not cost less.
  have hcost (t : T) : ⟪q, x t⟫_ℝ ≤ ⟪q, y t⟫_ℝ := by
    by_cases hs : M.IsSatiated t (x t)
    · rw [hM t _ (h.1.1 t) _ (hy.1 t) hs fun z hz => (hs z hz).trans (hle t)]
    · unfold IsSatiated at hs
      push Not at hs
      obtain ⟨w, hw, hlt⟩ := hs
      by_contra! hq
      -- Move a little from `y t` to the better trade `w`.
      have hq' := hq.trans_le (h.2 t).1
      have h₁ : ∀ᶠ a in 𝓝[>] (0 : ℝ), ⟪q, (1 - a) • y t + a • w⟫_ℝ < c t := by
        have hcont : Continuous fun a : ℝ => ⟪q, (1 - a) • y t + a • w⟫_ℝ := by fun_prop
        refine nhdsWithin_le_nhds ((isOpen_lt hcont continuous_const).mem_nhds ?_)
        simpa using hq'
      have h₂ : ∀ᶠ a in 𝓝[>] (0 : ℝ), a ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT zero_lt_one
      obtain ⟨a, ha, ha'⟩ := (h₁.and h₂).exists
      have h₃ := (M.concaveOn_utility t).2 (hy.1 t) hw (sub_pos.2 ha'.2).le ha'.1.le (by ring)
      have h₄ := (h.2 t).2 _ (M.convex_trades t (hy.1 t) hw (sub_pos.2 ha'.2).le ha'.1.le
        (by ring)) ha.le
      simp only [smul_eq_mul] at h₃
      have h₅ := mul_le_mul_of_nonneg_left (hle t) (sub_pos.2 ha'.2).le
      have h₆ := mul_lt_mul_of_pos_left hlt ha'.1
      linarith
  have hsum : ∑ t, ⟪q, x t⟫_ℝ = ∑ t, ⟪q, y t⟫_ℝ := by
    rw [← inner_sum, ← inner_sum, hy.2, h.1.2]
  have heq := (Finset.sum_eq_sum_iff_of_le fun t _ => hcost t).1 hsum
  intro t
  exact le_antisymm ((h.2 t).2 _ (hy.1 t) ((heq t (Finset.mem_univ t)).symm.le.trans (h.2 t).1))
    (hle t)

/-- The best trades for the prices `q` if the dividend is `1 - ‖q‖`. -/
private def demand (M : SatiatedMarket T E) (t : T) (q : E) : Set E :=
  {x ∈ M.trades t | ⟪q, x⟫_ℝ ≤ 1 - ‖q‖ ∧
    ∀ y ∈ M.trades t, ⟪q, y⟫_ℝ ≤ 1 - ‖q‖ → M.utility t y ≤ M.utility t x}

omit [Fintype T] in
/-- If a trade is not the best one, then some better trade costs strictly less than the dividend. -/
private theorem exists_cheaper {t : T} (h₀ : 0 ∈ interior (M.trades t)) {q : E} (hq : ‖q‖ ≤ 1)
    {r : ℝ} {y : E} (hy : y ∈ M.trades t) (hyq : ⟪q, y⟫_ℝ ≤ 1 - ‖q‖) (hr : r < M.utility t y) :
    ∃ z ∈ M.trades t, ⟪q, z⟫_ℝ < 1 - ‖q‖ ∧ r < M.utility t z := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 isOpen_interior 0 h₀
  have hz : -(ε / 2) • q ∈ M.trades t := by
    refine interior_subset (hball ?_)
    rw [mem_ball_zero_iff, norm_smul, norm_neg, Real.norm_of_nonneg (by positivity)]
    nlinarith [norm_nonneg q]
  have hzq : ⟪q, -(ε / 2) • q⟫_ℝ < 1 - ‖q‖ := by
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
    rcases hq.lt_or_eq with h | h
    · nlinarith [mul_nonneg hε.le (sq_nonneg ‖q‖)]
    · rw [h]
      linarith
  obtain ⟨a, ha, hlt⟩ := exists_near hy hz hr
  refine ⟨_, M.convex_trades t hy hz (sub_pos.2 ha.2).le ha.1.le (by ring), ?_, hlt⟩
  rw [inner_combo]
  have h₁ := mul_le_mul_of_nonneg_left hyq (sub_pos.2 ha.2).le
  have h₂ := mul_lt_mul_of_pos_left hzq ha.1
  linarith

/-- **Dividend equilibria exist.** Each trader can make all small trades. Then there are prices `q`
with `‖q‖ ≤ 1` and a dividend equilibrium in which each trader gets the dividend `1 - ‖q‖`.

Reference: Mertens, *Some Other Economic Applications of the Value* (2002), §5, which gets dividend
equilibria as limits of values. -/
theorem exists_isDividendEquilibrium [FiniteDimensional ℝ E]
    (h₀ : ∀ t, 0 ∈ interior (M.trades t)) :
    ∃ q x, ‖q‖ ≤ 1 ∧ M.IsDividendEquilibrium q (fun _ => 1 - ‖q‖) x := by
  -- Prices are chosen to make the excess demand as expensive as possible.
  let C : Set (E × (T → E)) := Metric.closedBall 0 1 ×ˢ univ.pi M.trades
  let Φ (p : E × (T → E)) : Set (E × (T → E)) :=
    {q ∈ Metric.closedBall 0 1 | ∀ q' ∈ Metric.closedBall (0 : E) 1,
      ⟪q', ∑ t, p.2 t⟫_ℝ ≤ ⟪q, ∑ t, p.2 t⟫_ℝ} ×ˢ univ.pi fun t => demand M t p.1
  have hCc : IsCompact C := (isCompact_closedBall 0 1).prod (isCompact_univ_pi M.isCompact_trades)
  obtain ⟨⟨q, x⟩, hC, hfix⟩ := MathlibExtras.exists_mem_of_isClosed_graph (C := C) (Φ := Φ)
    ⟨(0, 0), by simp, fun t _ => M.zero_mem_trades t⟩ hCc
    ((convex_closedBall 0 1).prod (convex_pi fun t _ => M.convex_trades t))
    (fun p _ z hz => ⟨hz.1.1, fun t ht => (hz.2 t ht).1⟩)
    (fun p hp => by
      have hp₁ : ‖p.1‖ ≤ 1 := by simpa using hp.1
      refine Set.Nonempty.prod ?_ (univ_pi_nonempty_iff.2 fun t => ?_)
      · obtain ⟨q, hq, hmax⟩ := (isCompact_closedBall (0 : E) 1).exists_isMaxOn
          ⟨0, by simp⟩ (f := fun q => ⟪q, ∑ t, p.2 t⟫_ℝ) (by fun_prop)
        exact ⟨q, hq, fun q' hq' => hmax hq'⟩
      · have hclosed : IsClosed {y : E | ⟪p.1, y⟫_ℝ ≤ 1 - ‖p.1‖} :=
          isClosed_le (by fun_prop) continuous_const
        obtain ⟨y, hy, hmax⟩ := ((M.isCompact_trades t).inter_right hclosed).exists_isMaxOn
          ⟨0, M.zero_mem_trades t, by simpa using hp₁⟩
          ((M.continuousOn_utility t).mono inter_subset_left)
        exact ⟨y, hy.1, hy.2, fun z hz hzq => hmax ⟨hz, hzq⟩⟩)
    (fun p _ => by
      refine Convex.prod ?_ (convex_pi fun t _ => ?_)
      · intro q hq q' hq' a b ha hb hab
        refine ⟨convex_closedBall 0 1 hq.1 hq'.1 ha hb hab, fun r hr => ?_⟩
        rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
        have h₁ := mul_le_mul_of_nonneg_left (hq.2 r hr) ha
        have h₂ := mul_le_mul_of_nonneg_left (hq'.2 r hr) hb
        have h₃ : ⟪r, ∑ t, p.2 t⟫_ℝ = a * ⟪r, ∑ t, p.2 t⟫_ℝ + b * ⟪r, ∑ t, p.2 t⟫_ℝ := by
          rw [← add_mul, hab, one_mul]
        linarith
      · intro y hy z hz a b ha hb hab
        refine ⟨M.convex_trades t hy.1 hz.1 ha hb hab, ?_, fun w hw hwq => ?_⟩
        · rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
          have h₁ := mul_le_mul_of_nonneg_left hy.2.1 ha
          have h₂ := mul_le_mul_of_nonneg_left hz.2.1 hb
          have h₃ : 1 - ‖p.1‖ = a * (1 - ‖p.1‖) + b * (1 - ‖p.1‖) := by
            rw [← add_mul, hab, one_mul]
          linarith
        · refine le_trans ?_ ((M.concaveOn_utility t).2 hy.1 hz.1 ha hb hab)
          have h₁ := mul_le_mul_of_nonneg_left (hy.2.2 w hw hwq) ha
          have h₂ := mul_le_mul_of_nonneg_left (hz.2.2 w hw hwq) hb
          have h₃ : M.utility t w = a * M.utility t w + b * M.utility t w := by
            rw [← add_mul, hab, one_mul]
          simp only [smul_eq_mul]
          linarith)
    (by
      -- The graph is closed.
      have hgraph (t : T) : IsClosed {p : E × E | ‖p.1‖ ≤ 1 ∧ p.2 ∈ demand M t p.1} := by
        rw [← isSeqClosed_iff_isClosed]
        intro s p hs hlim
        have hq := (continuous_fst.tendsto p).comp hlim
        have hx := (continuous_snd.tendsto p).comp hlim
        have hp₁ : ‖p.1‖ ≤ 1 := le_of_tendsto hq.norm (.of_forall fun n => (hs n).1)
        have hp₂ : p.2 ∈ M.trades t := (M.isCompact_trades t).isClosed.mem_of_tendsto hx
          (.of_forall fun n => (hs n).2.1)
        refine ⟨hp₁, hp₂, le_of_tendsto_of_tendsto (hq.inner hx) (hq.norm.const_sub 1)
          (.of_forall fun n => (hs n).2.2.1), fun y hy hyq => ?_⟩
        by_contra! hlt
        obtain ⟨z, hz, hzq, hlt'⟩ := exists_cheaper (h₀ t) hp₁ hy hyq hlt
        have h₁ := (hq.inner (tendsto_const_nhds (x := z))).eventually_lt (hq.norm.const_sub 1) hzq
        have h₂ : Tendsto (fun n => M.utility t (s n).2) atTop (𝓝 (M.utility t p.2)) :=
          (M.continuousOn_utility t p.2 hp₂).tendsto.comp
            (tendsto_nhdsWithin_iff.2 ⟨hx, .of_forall fun n => (hs n).2.1⟩)
        obtain ⟨n, hn, hn'⟩ := (h₁.and (h₂.eventually_lt_const hlt')).exists
        exact ((hs n).2.2.2 z hz hn.le).not_gt hn'
      have h₁ : IsClosed {p : (E × (T → E)) × (E × (T → E)) |
          ∀ q' ∈ Metric.closedBall (0 : E) 1,
            ⟪q', ∑ t, p.1.2 t⟫_ℝ ≤ ⟪p.2.1, ∑ t, p.1.2 t⟫_ℝ} := by
        simp only [ofPred_forall]
        exact isClosed_biInter fun q' _ => isClosed_le (by fun_prop) (by fun_prop)
      have h₂ : IsClosed {p : (E × (T → E)) × (E × (T → E)) |
          ∀ t, (p.1.1, p.2.2 t) ∈ {p : E × E | ‖p.1‖ ≤ 1 ∧ p.2 ∈ demand M t p.1}} := by
        simp only [ofPred_forall]
        exact isClosed_iInter fun t => (hgraph t).preimage
          (f := fun p : (E × (T → E)) × (E × (T → E)) => (p.1.1, p.2.2 t)) (by fun_prop)
      have h₃ : IsClosed {p : (E × (T → E)) × (E × (T → E)) |
          p.1 ∈ C ∧ p.2.1 ∈ Metric.closedBall 0 1} :=
        (hCc.isClosed.preimage continuous_fst).inter
          (Metric.isClosed_closedBall.preimage (continuous_fst.comp continuous_snd))
      convert (h₃.inter h₁).inter h₂ using 1
      ext p
      constructor
      · rintro ⟨hp, ⟨h₄, h₅⟩, h₆⟩
        exact ⟨⟨⟨hp, h₄⟩, h₅⟩, fun t => ⟨by simpa using hp.1, h₆ t (mem_univ t)⟩⟩
      · rintro ⟨⟨⟨hp, h₄⟩, h₅⟩, h₆⟩
        exact ⟨hp, ⟨h₄, h₅⟩, fun t _ => (h₆ t).2⟩)
  obtain ⟨⟨hq, hmax⟩, hx⟩ := hfix
  have hq₁ : ‖q‖ ≤ 1 := by simpa using hq
  have hD (t : T) : x t ∈ demand M t q := hx t (mem_univ t)
  refine ⟨q, x, hq₁, ⟨fun t => (hD t).1, ?_⟩, fun t => (hD t).2⟩
  -- The excess demand is zero.
  by_contra hne
  set z := ∑ t, x t with hz
  have hz₀ : 0 < ‖z‖ := norm_pos_iff.2 hne
  have h₁ : ‖z‖ ≤ ⟪q, z⟫_ℝ := by
    have := hmax (‖z‖⁻¹ • z) (by
      rw [mem_closedBall_zero_iff, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hz₀.ne'])
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq, pow_two, ← mul_assoc,
      inv_mul_cancel₀ hz₀.ne', one_mul] at this
    exact this
  have h₂ : ⟪q, z⟫_ℝ ≤ ‖q‖ * ‖z‖ := real_inner_le_norm q z
  have h₃ : ‖q‖ = 1 := le_antisymm hq₁ (by nlinarith)
  have h₄ : ⟪q, z⟫_ℝ ≤ 0 := by
    rw [hz, inner_sum]
    refine Finset.sum_nonpos fun t _ => ?_
    have := (hD t).2.1
    rwa [h₃, sub_self] at this
  linarith

/-- **The second welfare theorem with dividends.** All trades of an efficient allocation are in the
interior of the sets of possible trades. Then the allocation is a dividend equilibrium: each trader
gets the value of the own trade as a dividend.

Reference: Mertens, *Some Other Economic Applications of the Value* (2002), §5.1, where the
assumption on the interior is not mentioned. -/
theorem exists_isDividendEquilibrium_of_isEfficient [FiniteDimensional ℝ E]
    (hx : M.IsEfficient x) (hint : ∀ t, x t ∈ interior (M.trades t)) :
    ∃ q, M.IsDividendEquilibrium q (fun t => ⟪q, x t⟫_ℝ) x := by
  classical
  by_cases hall : ∀ t, M.IsSatiated t (x t)
  · exact ⟨0, hx.1, fun t => ⟨le_rfl, fun y hy _ => hall t y hy⟩⟩
  -- The better trades of a trader who does not have enough, and the own trade of the other ones.
  let B (t : T) : Set E := {y ∈ interior (M.trades t) | M.utility t (x t) < M.utility t y}
  let P (t : T) : Set E := if M.IsSatiated t (x t) then {x t} else B t
  have hBo (t : T) : IsOpen (B t) := by
    have := (M.continuousOn_utility t).mono interior_subset |>.isOpen_inter_preimage
      isOpen_interior (isOpen_Ioi (a := M.utility t (x t)))
    exact this
  have hBc (t : T) : Convex ℝ (B t) :=
    ((M.concaveOn_utility t).subset interior_subset (M.convex_trades t).interior).convex_gt _
  have hPc (t : T) : Convex ℝ (P t) := by
    by_cases h : M.IsSatiated t (x t)
    · simp only [P, h, ite_true]
      exact convex_singleton _
    · simp only [P, h, ite_false]
      exact hBc t
  -- Better trades are arbitrarily close.
  have hnear (t : T) : x t ∈ closure (P t) := by
    by_cases h : M.IsSatiated t (x t)
    · simp only [P, h, ite_true]
      exact subset_closure rfl
    · simp only [P, h, ite_false]
      unfold IsSatiated at h
      push Not at h
      obtain ⟨w, hw, hlt⟩ := h
      have hg : Tendsto (fun a : ℝ => (1 - a) • x t + a • w) (𝓝[>] 0) (𝓝 (x t)) := by
        have hcont : Continuous fun a : ℝ => (1 - a) • x t + a • w := by fun_prop
        have := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
        simpa using this
      refine mem_closure_of_tendsto hg ?_
      filter_upwards [hg.eventually (isOpen_interior.mem_nhds (hint t)),
        Ioo_mem_nhdsGT zero_lt_one] with a ha ha'
      refine ⟨ha, ?_⟩
      have h₃ := (M.concaveOn_utility t).2 (interior_subset (hint t)) hw (sub_pos.2 ha'.2).le
        ha'.1.le (by ring)
      simp only [smul_eq_mul] at h₃
      have h₆ := mul_lt_mul_of_pos_left hlt ha'.1
      linarith
  have hPx (t : T) (y : E) (hy : y ∈ P t) :
      y ∈ M.trades t ∧ M.utility t (x t) ≤ M.utility t y := by
    by_cases h : M.IsSatiated t (x t)
    · simp only [P, h, ite_true, mem_singleton_iff] at hy
      rw [hy]
      exact ⟨hx.1.1 t, le_rfl⟩
    · simp only [P, h, ite_false] at hy
      exact ⟨interior_subset hy.1, hy.2.le⟩
  push Not at hall
  obtain ⟨j, hj⟩ := hall
  have hPj : P j = B j := by simp only [P, hj, ite_false]
  let R : Set E := (fun y : T → E => ∑ t ∈ Finset.univ.erase j, y t) '' univ.pi P
  let Z : Set E := B j + R
  have hZo : IsOpen Z := (hBo j).add_right
  have hZc : Convex ℝ Z := by
    refine (hBc j).add ?_
    refine (convex_pi fun t _ => hPc t).is_linear_image
      (f := fun y : T → E => ∑ t ∈ Finset.univ.erase j, y t) ⟨fun y z => ?_, fun a y => ?_⟩
    · simp [Finset.sum_add_distrib]
    · simp only [Pi.smul_apply, Finset.smul_sum]
  have hZ₀ : (0 : E) ∉ Z := by
    rintro ⟨b, hb, _, ⟨y, hy, rfl⟩, hsum⟩
    have hall (t : T) : Function.update y j b t ∈ M.trades t ∧
        M.utility t (x t) ≤ M.utility t (Function.update y j b t) := by
      rcases eq_or_ne t j with rfl | hne
      · rw [Function.update_self]
        exact ⟨interior_subset hb.1, hb.2.le⟩
      · rw [Function.update_of_ne hne]
        exact hPx t _ (hy t (mem_univ t))
    have h₁ := hx.2 (Function.update y j b) ⟨fun t => (hall t).1, by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), Function.update_self, ← hsum]
      congr 1
      exact Finset.sum_congr rfl fun t ht => Function.update_of_ne (Finset.ne_of_mem_erase ht) _ _⟩
      (fun t => (hall t).2) j
    rw [Function.update_self] at h₁
    exact hb.2.ne' h₁
  obtain ⟨f, hf⟩ := geometric_hahn_banach_point_open hZc hZo hZ₀
  let q : E := (InnerProductSpace.toDual ℝ E).symm f
  have hqf (y : E) : ⟪q, y⟫_ℝ = f y := InnerProductSpace.toDual_symm_apply
  have hq₀ : q ≠ 0 := by
    intro h
    have hne : Z.Nonempty := by
      have h₁ (t : T) : (P t).Nonempty := closure_nonempty_iff.1 ⟨_, hnear t⟩
      obtain ⟨b, hb⟩ := h₁ j
      rw [hPj] at hb
      choose y hy using h₁
      exact ⟨_, add_mem_add hb ⟨y, fun t _ => hy t, rfl⟩⟩
    obtain ⟨z, hz⟩ := hne
    have := hf z hz
    rw [← hqf, ← hqf, h] at this
    simp at this
  -- Better trades cost at least as much.
  have hcost (k : T) (y : E) (hy : y ∈ P k) : ⟪q, x k⟫_ℝ ≤ ⟪q, y⟫_ℝ := by
    have h₁ : ∀ p ∈ univ.pi P, 0 ≤ ∑ t, ⟪q, p t⟫_ℝ := by
      intro p hp
      have := hf (p j + ∑ t ∈ Finset.univ.erase j, p t)
        (add_mem_add (hPj ▸ hp j (mem_univ j)) ⟨p, hp, rfl⟩)
      rw [Finset.add_sum_erase _ _ (Finset.mem_univ j), map_zero, ← hqf, inner_sum] at this
      exact this.le
    have h₂ : ∀ p ∈ closure (univ.pi P), 0 ≤ ∑ t, ⟪q, p t⟫_ℝ := fun p hp =>
      closure_minimal (t := {p : T → E | 0 ≤ ∑ t, ⟪q, p t⟫_ℝ}) h₁
        (isClosed_le continuous_const (by fun_prop)) hp
    have h₃ := h₂ (Function.update x k y) (by
      rw [closure_pi_set]
      intro t _
      rcases eq_or_ne t k with rfl | hne
      · rw [Function.update_self]
        exact subset_closure hy
      · rw [Function.update_of_ne hne]
        exact hnear t)
    have h₄ : ∑ t, ⟪q, x t⟫_ℝ = 0 := by rw [← inner_sum, hx.1.2, inner_zero_right]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)] at h₃ h₄
    rw [Function.update_self, Finset.sum_congr rfl fun t ht => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase ht)]] at h₃
    linarith
  refine ⟨q, hx.1, fun t => ⟨le_rfl, fun y hy hyq => ?_⟩⟩
  by_cases hs : M.IsSatiated t (x t)
  · exact hs y hy
  by_contra! hlt
  -- Move a little from `y` to a cheaper trade in the interior.
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 isOpen_interior (x t) (hint t)
  have hq₁ : 0 < ‖q‖ := norm_pos_iff.2 hq₀
  have hz : x t - (ε / 2 * ‖q‖⁻¹) • q ∈ interior (M.trades t) := by
    refine hball ?_
    rw [mem_ball_iff_norm, sub_sub_cancel_left, norm_neg, norm_smul,
      Real.norm_of_nonneg (by positivity), mul_assoc, inv_mul_cancel₀ hq₁.ne', mul_one]
    linarith
  obtain ⟨a, ha, hlt'⟩ := exists_near hy (interior_subset hz) hlt
  have hmem : (1 - a) • y + a • (x t - (ε / 2 * ‖q‖⁻¹) • q) ∈ P t := by
    simp only [P, hs, ite_false]
    exact ⟨(M.convex_trades t).combo_self_interior_mem_interior hy hz (sub_pos.2 ha.2).le ha.1
      (by ring), hlt'⟩
  have h₁ := hcost t _ hmem
  rw [inner_combo, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq] at h₁
  have h₂ := mul_le_mul_of_nonneg_left hyq (sub_pos.2 ha.2).le
  have h₃ : 0 < a * (ε / 2 * ‖q‖⁻¹ * ‖q‖ ^ 2) := by
    have := ha.1
    positivity
  nlinarith

end SatiatedMarket

end

end GameTheoryLib
