module

public import GameTheoryLib.Coalitional.NTUStructures
public import Mathlib.Analysis.Convex.Quasiconvex

import Mathlib.Analysis.Convex.Radon
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Order.Compact

/-!
# A public good that is paid by one tax

A coalition chooses one tax rate for all of its members. It spends the taxes on a public good that
only its members can use. In a larger coalition, the same rate pays for more of this good. But the
members can disagree about the rate, and then it can be better to stay apart.

Two groups can merge if for each pair of a player from the first group and one from the second one,
there is a rate after which both are at least as well off as with their favourite rate in their own
group. We prove the results of Guesnerie and Oddou, and of Greenberg and Weber:

* Every two disjoint groups can merge if and only if the game is superadditive.
* Any two groups that contain all players can merge if and only if the game is balanced. This is
  also the condition for the large coalition to reach all efficient payoffs. Then the core is not
  empty.

The good rates for a player form an interval. Intervals on a line have a common point if any two of
them have one. So it is enough to look at pairs of players.
-/

namespace GameTheoryLib

public section

open Finset Set

/-- An economy with one private and one public good. One unit of the private good gives one unit of
the public good. The incomes can be zero, and more of the public good is never bad.

Reference: Kurz, *Game Theory and Public Economics*, in: *Handbook of Game Theory*, vol. 2 (1994),
§2.3, with the assumptions (11a) and (11b). -/
structure TaxEconomy (N : Type*) where
  /-- The income of each player. -/
  income : N → ℝ
  /-- Incomes are not negative. -/
  income_nonneg : ∀ i, 0 ≤ income i
  /-- The utility of each player for the private good and the public good. -/
  utility : N → ℝ × ℝ → ℝ
  /-- Utilities are continuous. -/
  continuousOn : ∀ i, ContinuousOn (utility i) (Ici 0)
  /-- Players like mixtures. -/
  quasiconcaveOn : ∀ i, QuasiconcaveOn ℝ (Ici 0) (utility i)
  /-- More of the public good is not worse. -/
  mono : ∀ i x y y', 0 ≤ x → 0 ≤ y → y ≤ y' → utility i (x, y) ≤ utility i (x, y')

namespace TaxEconomy

variable {N : Type*} (E : TaxEconomy N) {S R T : Finset N} {i j : N} {t : ℝ} {x : N → ℝ}

/-- The income of a coalition. -/
@[expose]
def totalIncome (S : Finset N) : ℝ := ∑ i ∈ S, E.income i

/-- The utility of player `i` if the coalition `S` has the tax rate `t`.

Reference: Kurz, *Game Theory and Public Economics*, in: *Handbook of Game Theory*, vol. 2 (1994),
(10a). -/
@[expose]
def payoff (S : Finset N) (t : ℝ) (i : N) : ℝ :=
  E.utility i ((1 - t) * E.income i, t * E.totalIncome S)

/-- The utility of player `i` for their favourite tax rate in the coalition `S`.

Reference: Kurz, *Game Theory and Public Economics*, in: *Handbook of Game Theory*, vol. 2 (1994),
(10b). -/
@[expose]
noncomputable def bestPayoff (S : Finset N) (i : N) : ℝ := sSup ((E.payoff S · i) '' Icc 0 1)

/-- The parts of the coalition `S` can merge: for each pair of players from two parts that form `S`,
some rate is at least as good for both as their favourite rate in their own part.

Reference: Kurz, *Game Theory and Public Economics*, in: *Handbook of Game Theory*, vol. 2 (1994),
§2.3, condition EBMA. -/
@[expose]
def CanMerge [DecidableEq N] (S : Finset N) : Prop :=
  ∀ R T : Finset N, Disjoint R T → R ∪ T = S → ∀ i ∈ R, ∀ j ∈ T, ∃ t ∈ Icc (0 : ℝ) 1,
    E.bestPayoff R i ≤ E.payoff S t i ∧ E.bestPayoff T j ≤ E.payoff S t j

theorem totalIncome_nonneg (S : Finset N) : 0 ≤ E.totalIncome S :=
  sum_nonneg fun i _ => E.income_nonneg i

private theorem goods_mem (S : Finset N) (i : N) (ht : t ∈ Icc (0 : ℝ) 1) :
    ((1 - t) * E.income i, t * E.totalIncome S) ∈ Ici (0 : ℝ × ℝ) :=
  ⟨mul_nonneg (sub_nonneg.mpr ht.2) (E.income_nonneg i), mul_nonneg ht.1 (E.totalIncome_nonneg S)⟩

/-- A larger income pays for more of the public good. -/
theorem payoff_mono (h : E.totalIncome R ≤ E.totalIncome S) (ht : t ∈ Icc (0 : ℝ) 1) (i : N) :
    E.payoff R t i ≤ E.payoff S t i :=
  E.mono i _ _ _ (E.goods_mem R i ht).1 (E.goods_mem R i ht).2 (mul_le_mul_of_nonneg_left h ht.1)

private theorem totalIncome_mono (h : R ⊆ S) : E.totalIncome R ≤ E.totalIncome S :=
  sum_le_sum_of_subset_of_nonneg h fun i _ _ => E.income_nonneg i

private theorem continuousOn_payoff (S : Finset N) (i : N) :
    ContinuousOn (E.payoff S · i) (Icc 0 1) :=
  (E.continuousOn i).comp (by fun_prop) fun _ ht => E.goods_mem S i ht

/-- There is a favourite rate. -/
theorem exists_payoff_eq_bestPayoff (S : Finset N) (i : N) :
    ∃ t ∈ Icc (0 : ℝ) 1, E.payoff S t i = E.bestPayoff S i := by
  have h := (isCompact_Icc.image_of_continuousOn (E.continuousOn_payoff S i)).sSup_mem
    ((Set.nonempty_Icc.mpr zero_le_one).image _)
  exact h

/-- No rate is better than the favourite rate. -/
theorem payoff_le_bestPayoff (S : Finset N) (i : N) (ht : t ∈ Icc (0 : ℝ) 1) :
    E.payoff S t i ≤ E.bestPayoff S i :=
  le_csSup (isCompact_Icc.image_of_continuousOn (E.continuousOn_payoff S i)).bddAbove
    (mem_image_of_mem _ ht)

/-- The rates that are good enough for a player form an interval. -/
private theorem convex_good (S : Finset N) (i : N) (a : ℝ) :
    Convex ℝ {t | t ∈ Icc (0 : ℝ) 1 ∧ a ≤ E.payoff S t i} := by
  intro s hs t ht p q hp hq hpq
  refine ⟨convex_Icc 0 1 hs.1 ht.1 hp hq hpq, ?_⟩
  have h := (E.quasiconcaveOn i a ⟨E.goods_mem S i hs.1, hs.2⟩ ⟨E.goods_mem S i ht.1, ht.2⟩ hp hq
    hpq).2
  convert h using 1
  rw [payoff]
  congr 1
  ext
  · simp only [smul_eq_mul, Prod.smul_mk, Prod.mk_add_mk]
    linear_combination (-E.income i) * hpq
  · simp only [smul_eq_mul, Prod.smul_mk, Prod.mk_add_mk]
    ring

/-- The game: a coalition can reach all payoffs up to those for one of the rates.

Reference: Kurz, *Game Theory and Public Economics*, in: *Handbook of Game Theory*, vol. 2 (1994),
(9), with all real payoffs. -/
@[expose]
def game : NTUGame N where
  feasible S := {x | ∃ t ∈ Icc (0 : ℝ) 1, ∀ i ∈ S, x i ≤ E.payoff S t i}
  isClosed_feasible S := by
    have h : IsClosed {p : Icc (0 : ℝ) 1 × (N → ℝ) | ∀ i ∈ S, p.2 i ≤ E.payoff S p.1 i} := by
      simp only [Set.ofPred_forall]
      refine isClosed_iInter fun i => isClosed_iInter fun _ => isClosed_le (by fun_prop) ?_
      exact (continuousOn_iff_continuous_domRestrict.mp (E.continuousOn_payoff S i)).comp
        continuous_fst
    convert isClosedMap_snd_of_compactSpace _ h using 1
    ext x
    simp
  mem_of_le _ _ := fun ⟨t, ht, hx⟩ _ h => ⟨t, ht, fun i hi => (h i hi).trans (hx i hi)⟩

/-- **It is enough to satisfy any two players.** If for each pair in the coalition some rate gives
both at least `x`, then one rate gives this to all. -/
theorem mem_feasible_of_pairs (h : ∀ i ∈ S, ∀ j ∈ S, ∃ t ∈ Icc (0 : ℝ) 1,
    x i ≤ E.payoff S t i ∧ x j ≤ E.payoff S t j) : x ∈ E.game.feasible S := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | ⟨k, hk⟩
  · exact ⟨0, by simp, by simp⟩
  have hN : Nonempty N := ⟨k⟩
  obtain ⟨t, ht⟩ := Convex.helly_theorem' (𝕜 := ℝ) (s := S)
    (F := fun i => {t | t ∈ Icc (0 : ℝ) 1 ∧ x i ≤ E.payoff S t i})
    (fun i _ => E.convex_good S i (x i)) fun I hI hcard => by
      rcases I.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
      · simp
      have h₁ : #(I.erase i) ≤ 1 := by
        rw [card_erase_of_mem hi]
        simpa using hcard
      obtain ⟨j, hj⟩ := card_le_one_iff_subset_singleton.mp h₁
      have hsub (k : N) (hk : k ∈ I) : k = i ∨ k = j := by
        by_cases hki : k = i
        · exact .inl hki
        · exact .inr (mem_singleton.mp (hj (mem_erase.mpr ⟨hki, hk⟩)))
      by_cases hjI : j ∈ I
      · obtain ⟨t, ht, hi', hj'⟩ := h i (hI hi) j (hI hjI)
        refine ⟨t, mem_iInter₂.mpr fun k hk => ⟨ht, ?_⟩⟩
        rcases hsub k hk with rfl | rfl
        exacts [hi', hj']
      · obtain ⟨t, ht, hi', -⟩ := h i (hI hi) i (hI hi)
        refine ⟨t, mem_iInter₂.mpr fun k hk => ⟨ht, ?_⟩⟩
        rcases hsub k hk with rfl | rfl
        exacts [hi', absurd hk hjI]
  have ht := mem_iInter₂.mp ht
  exact ⟨t, (ht k hk).1, fun i hi => (ht i hi).2⟩

variable [DecidableEq N]

/-- Payoffs for two parts are possible for the coalition if and only if the parts can merge. -/
private theorem canMerge_iff : E.CanMerge S ↔ ∀ R T : Finset N, R.Nonempty → T.Nonempty →
    Disjoint R T → R ∪ T = S → E.game.feasible R ∩ E.game.feasible T ⊆ E.game.feasible S := by
  constructor
  · rintro h R T - - hd rfl x ⟨⟨r, hr, hxr⟩, ⟨s, hs, hxs⟩⟩
    have hR := E.totalIncome_mono (subset_union_left (s₁ := R) (s₂ := T))
    have hT := E.totalIncome_mono (subset_union_right (s₁ := R) (s₂ := T))
    have key (i) (hi : i ∈ R) (j) (hj : j ∈ T) : ∃ t ∈ Icc (0 : ℝ) 1,
        x i ≤ E.payoff (R ∪ T) t i ∧ x j ≤ E.payoff (R ∪ T) t j := by
      obtain ⟨t, ht, h₁, h₂⟩ := h R T hd rfl i hi j hj
      exact ⟨t, ht, ((hxr i hi).trans (E.payoff_le_bestPayoff R i hr)).trans h₁,
        ((hxs j hj).trans (E.payoff_le_bestPayoff T j hs)).trans h₂⟩
    refine E.mem_feasible_of_pairs fun i hi j hj => ?_
    rcases mem_union.mp hi with hi | hi <;> rcases mem_union.mp hj with hj | hj
    · exact ⟨r, hr, (hxr i hi).trans (E.payoff_mono hR hr i),
        (hxr j hj).trans (E.payoff_mono hR hr j)⟩
    · exact key i hi j hj
    · obtain ⟨t, ht, h₁, h₂⟩ := key j hj i hi
      exact ⟨t, ht, h₂, h₁⟩
    · exact ⟨s, hs, (hxs i hi).trans (E.payoff_mono hT hs i),
        (hxs j hj).trans (E.payoff_mono hT hs j)⟩
  · intro h R T hd hRT i hi j hj
    obtain ⟨r, hr, hri⟩ := E.exists_payoff_eq_bestPayoff R i
    obtain ⟨s, hs, hsj⟩ := E.exists_payoff_eq_bestPayoff T j
    let x (k : N) : ℝ := if k ∈ R then E.payoff R r k else E.payoff T s k
    obtain ⟨t, ht, hx⟩ : x ∈ E.game.feasible S := h R T ⟨i, hi⟩ ⟨j, hj⟩ hd hRT
      ⟨⟨r, hr, fun k hk => (ite_eq_left hk).le⟩,
        ⟨s, hs, fun k hk => (ite_eq_right (disjoint_right.mp hd hk)).le⟩⟩
    refine ⟨t, ht, ?_, ?_⟩
    · have := hx i (hRT ▸ mem_union_left T hi)
      rwa [show x i = _ from ite_eq_left hi, hri] at this
    · have := hx j (hRT ▸ mem_union_right R hj)
      rwa [show x j = _ from ite_eq_right (disjoint_right.mp hd hj), hsj] at this

/-- **The tax game is superadditive if and only if the parts of every coalition can merge.**

Reference: Kurz, *Game Theory and Public Economics*, in: *Handbook of Game Theory*, vol. 2 (1994),
Theorem 2.3A, after Guesnerie and Oddou (1981). -/
theorem isSuperadditive_game_iff : E.game.IsSuperadditive ↔ ∀ S, E.CanMerge S := by
  simp only [canMerge_iff]
  exact ⟨fun h S R T hR hT hd hS => hS ▸ h R T hR hT hd,
    fun h R T hR hT hd => h _ R T hR hT hd rfl⟩

variable [Fintype N]

/-- **The tax game is balanced if and only if any two parts of the set of all players can merge.**

Reference: Kurz, *Game Theory and Public Economics*, in: *Handbook of Game Theory*, vol. 2 (1994),
Theorem 2.3D, after Greenberg and Weber (1986). -/
theorem isBalanced_game_iff : E.game.IsBalanced ↔ E.CanMerge univ := by
  constructor
  · refine fun h => E.canMerge_iff.mpr fun R T hR hT hd hRT x hx => ?_
    obtain ⟨P, hP⟩ := NTUGame.exists_feasibleFor_eq_inter (V := E.game) hR hT hd hRT
    exact h.feasibleFor_subset P (hP ▸ hx)
  intro h w hw x hx
  refine E.mem_feasible_of_pairs fun i _ j _ => ?_
  by_cases hij : ∃ S, w S ≠ 0 ∧ i ∈ S ∧ j ∈ S
  · obtain ⟨S, hS, hi, hj⟩ := hij
    obtain ⟨t, ht, hxt⟩ := hx S ⟨i, hi⟩ hS
    have hle := E.totalIncome_mono (subset_univ S)
    exact ⟨t, ht, (hxt i hi).trans (E.payoff_mono hle ht i),
      (hxt j hj).trans (E.payoff_mono hle ht j)⟩
  push Not at hij
  -- For each player, take the poorest coalition with a positive weight.
  have hmin (k : N) : ∃ S, w S ≠ 0 ∧ k ∈ S ∧
      E.totalIncome S ≤ ∑ T with k ∈ T, w T * E.totalIncome T := by
    have hne : ({T ∈ (univ : Finset (Finset N)) | k ∈ T ∧ w T ≠ 0}).Nonempty := by
      by_contra hemp
      have h₀ : ∑ T with k ∈ T, w T = 0 := sum_eq_zero fun T hT => by
        by_contra h'
        exact hemp ⟨T, by simpa [h'] using hT⟩
      exact one_ne_zero ((hw.sum_eq_one k).symm.trans h₀)
    obtain ⟨S, hS, hSmin⟩ := exists_min_image _ E.totalIncome hne
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS hSmin
    refine ⟨S, hS.2, hS.1, ?_⟩
    calc E.totalIncome S = ∑ T with k ∈ T, w T * E.totalIncome S := by
          rw [← sum_mul, hw.sum_eq_one k, one_mul]
      _ ≤ _ := sum_le_sum fun T hT => by
          by_cases h' : w T = 0
          · simp [h']
          · exact mul_le_mul_of_nonneg_left (hSmin T ⟨(Finset.mem_filter.mp hT).2, h'⟩)
              (hw.nonneg T)
  obtain ⟨S, hS, hiS, hSle⟩ := hmin i
  obtain ⟨T, hT, hjT, hTle⟩ := hmin j
  -- Together, they are not richer than all players.
  have hsum : E.totalIncome S + E.totalIncome T ≤ E.totalIncome univ := by
    refine (add_le_add hSle hTle).trans ?_
    rw [totalIncome, ← hw.sum_mul_sum, sum_filter, sum_filter, ← sum_add_distrib]
    refine sum_le_sum fun U _ => ?_
    have h₀ := mul_nonneg (hw.nonneg U) (E.totalIncome_nonneg U)
    change _ ≤ w U * E.totalIncome U
    by_cases hU : w U = 0
    · simp [hU]
    by_cases hi : i ∈ U
    · simp [hi, hij U hU hi]
    · simp only [hi, ite_false, zero_add]
      split_ifs
      exacts [le_rfl, h₀]
  have hcompl : E.totalIncome T ≤ E.totalIncome Sᶜ := by
    have : E.totalIncome S + E.totalIncome Sᶜ = E.totalIncome univ := sum_add_sum_compl S _
    linarith
  obtain ⟨r, hr, hxr⟩ := hx S ⟨i, hiS⟩ hS
  obtain ⟨s, hs, hxs⟩ := hx T ⟨j, hjT⟩ hT
  obtain ⟨t, ht, h₁, h₂⟩ := h S Sᶜ disjoint_compl_right (union_compl S) i hiS j
    (Finset.mem_compl.mpr (hij S hS hiS))
  exact ⟨t, ht, ((hxr i hiS).trans (E.payoff_le_bestPayoff S i hr)).trans h₁,
    (((hxs j hjT).trans (E.payoff_mono hcompl hs j)).trans (E.payoff_le_bestPayoff _ j hs)).trans
      h₂⟩

omit [DecidableEq N] in
private theorem le_of_mem_feasible (hi : i ∈ S) (hx : x ∈ E.game.feasible S) :
    x i ≤ E.bestPayoff univ i := by
  obtain ⟨t, ht, h⟩ := hx
  exact ((h i hi).trans (E.payoff_mono (E.totalIncome_mono (subset_univ S)) ht i)).trans
    (E.payoff_le_bestPayoff _ i ht)

variable [Nonempty N]

/-- **All players together can reach all efficient payoffs if and only if any two parts of the set
of all players can merge.**

Reference: Kurz, *Game Theory and Public Economics*, in: *Handbook of Game Theory*, vol. 2 (1994),
Theorem 2.3B, after Guesnerie and Oddou (1981). -/
theorem isUniversallyEfficient_grand_iff :
    E.game.IsUniversallyEfficient (NTUGame.grand N) ↔ E.CanMerge univ := by
  refine ⟨fun h => E.canMerge_iff.mpr fun R T hR hT hd hRT x hx => ?_,
    fun h => (E.isBalanced_game_iff.mpr h).isUniversallyEfficient⟩
  obtain ⟨P, hP⟩ := NTUGame.exists_feasibleFor_eq_inter (V := E.game) hR hT hd hRT
  obtain ⟨y, hy, hxy⟩ := NTUGame.exists_isEfficient_ge (b := E.bestPayoff univ)
    (fun Q z hz i => by
      obtain ⟨S, ⟨hS, hi⟩, -⟩ := Q.existsUnique_mem (mem_univ i)
      exact E.le_of_mem_feasible hi (hz S hS)) (hP ▸ hx : x ∈ E.game.feasibleFor P)
  exact E.game.mem_of_le _ y ((NTUGame.feasibleFor_grand (V := E.game)) ▸ h y hy) x fun i _ => hxy i

/-- **If any two parts of the set of all players can merge, then the core is not empty.**

Reference: Kurz, *Game Theory and Public Economics*, in: *Handbook of Game Theory*, vol. 2 (1994),
Theorems 2.3C and 2.3D, after Guesnerie and Oddou (1981), and Greenberg and Weber (1986). -/
theorem CanMerge.core_nonempty (h : E.CanMerge univ) : E.game.core.Nonempty := by
  refine (E.isBalanced_game_iff.mpr h).core_nonempty (b := fun i => E.bestPayoff {i} i)
    (fun i => ?_) ⟨∑ i, |E.bestPayoff univ i|, fun x hx _ i => ?_⟩
  · ext x
    constructor
    · rintro ⟨t, ht, hx⟩
      exact (hx i (Finset.mem_singleton_self i)).trans (E.payoff_le_bestPayoff _ i ht)
    · intro hx
      obtain ⟨t, ht, h⟩ := E.exists_payoff_eq_bestPayoff {i} i
      refine ⟨t, ht, fun j hj => ?_⟩
      obtain rfl := Finset.mem_singleton.mp hj
      exact hx.trans_eq h.symm
  · exact ((E.le_of_mem_feasible (mem_univ i) hx).trans (le_abs_self _)).trans
      (single_le_sum (f := fun i => |E.bestPayoff univ i|) (fun _ _ => abs_nonneg _) (mem_univ i))

end TaxEconomy

end

end GameTheoryLib
