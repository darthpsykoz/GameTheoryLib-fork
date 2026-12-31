module

public import GameTheoryLib.Coalitional.MarketPrices

import GameTheoryLib.MathlibExtras.ShapleyFolkman
import Mathlib.Algebra.Order.Pi
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# How close is a stable allocation to market prices?

The theorem of Debreu and Scarf looks at many copies of the same players, and the players like
mixtures of bundles. Here we allow any players, and preferences that are not convex. Then there may
be no market prices at all. But each stable allocation *almost* has market prices.

For prices `p` and a player `i`, the *price gap* (`PreferenceEconomy.priceGap`) measures two things:
how far the value of the own bundle is from the value of the own goods, and how much cheaper than
the own goods a better bundle can be. In a competitive equilibrium, both are zero
(`PreferenceEconomy.IsCompetitive.priceGap_eq_zero`).

**Anderson's theorem** (`PreferenceEconomy.IsStable.exists_sum_priceGap_le`): for each stable
allocation, there are prices such that the sum of the gaps of *all* players is at most `4 k M`. Here
`k` is the number of goods, and no player owns more than `M` of one good. This bound does not depend
on the number of players. So for many players, almost all of them have a small gap
(`PreferenceEconomy.IsStable.exists_card_priceGap_le`).

The proof uses the Shapley–Folkman theorem: a sum of many sets is almost convex.

Reference: Anderson, *The Core in Perfectly Competitive Economies*, in: *Handbook of Game Theory*
1 (1992), ch. 14, §§1–5. Theorem 5.1 there is due to E. Dierker and Anderson. The source gives the
main steps of the proof.
-/

namespace GameTheoryLib

public section

open Finset
open scoped Pointwise

/-- An exchange economy with the players `N` and the goods `L`, where each player compares bundles
in any way. The preferences do not need to be convex, continuous or transitive.

Reference: Anderson, *The Core in Perfectly Competitive Economies*, in: *Handbook of Game Theory*
1 (1992), ch. 14, §2. -/
structure PreferenceEconomy (N L : Type*) where
  /-- The goods that each player owns. -/
  endowment : N → L → ℝ
  /-- The amounts of goods are not negative. -/
  endowment_nonneg : ∀ i, 0 ≤ endowment i
  /-- `Prefers i x y` means that player `i` likes the bundle `x` better than `y`. -/
  Prefers : N → (L → ℝ) → (L → ℝ) → Prop

/-- Forget the utilities, and keep only which bundles are better. -/
@[expose] def ExchangeEconomy.toPreferenceEconomy {N L : Type*} (E : ExchangeEconomy N L) :
    PreferenceEconomy N L where
  endowment := E.endowment
  endowment_nonneg := E.endowment_nonneg
  Prefers i x y := E.utility i y < E.utility i x

namespace PreferenceEconomy

variable {N L : Type*} (E : PreferenceEconomy N L)

/-- The ways to share the goods of a coalition among its members. The other players are given
nothing. -/
@[expose] def allocations (S : Finset N) : Set (N → L → ℝ) :=
  {z | (∀ i, 0 ≤ z i) ∧ (∀ i ∉ S, z i = 0) ∧ ∑ i ∈ S, z i = ∑ i ∈ S, E.endowment i}

/-- **A stable allocation.** All goods are shared, and no coalition can do better for all of its
members with its own goods. In other words, the allocation is in the core.

Reference: Anderson, *The Core in Perfectly Competitive Economies*, in: *Handbook of Game Theory*
1 (1992), ch. 14, §2. -/
@[expose] def IsStable [Fintype N] (z : N → L → ℝ) : Prop :=
  z ∈ E.allocations univ ∧ ∀ S : Finset N, S.Nonempty → ∀ z' ∈ E.allocations S,
    ∃ i ∈ S, ¬E.Prefers i (z' i) (z i)

/-- **A competitive equilibrium** with the prices `p`. All goods are shared. Each player can pay the
own bundle with the own goods, and each better bundle costs more.

The source also requires that the prices are not all zero. For monotone preferences, this follows,
because some bundle is better than the own one.

Reference: Anderson, *The Core in Perfectly Competitive Economies*, in: *Handbook of Game Theory*
1 (1992), ch. 14, §2. -/
@[expose] def IsCompetitive [Fintype N] [Fintype L] (p : L → ℝ) (z : N → L → ℝ) : Prop :=
  z ∈ E.allocations univ ∧ ∀ i, p ⬝ᵥ z i ≤ p ⬝ᵥ E.endowment i ∧
    ∀ x, 0 ≤ x → E.Prefers i x (z i) → p ⬝ᵥ E.endowment i < p ⬝ᵥ x

/-- Preferences are **monotone** if a bundle is better when it has more of *every* good, and also
when it has more of every good than some better bundle.

Reference: Anderson, *The Core in Perfectly Competitive Economies*, in: *Handbook of Game Theory*
1 (1992), ch. 14, assumption M3 and (26). -/
@[expose] def IsMonotone : Prop :=
  ∀ i, (∀ x y, 0 ≤ y → (∀ l, y l < x l) → E.Prefers i x y) ∧
    ∀ x y z, 0 ≤ y → 0 ≤ z → (∀ l, y l < x l) → E.Prefers i y z → E.Prefers i x z

/-- How much more than the own goods the better bundles cost at least. This is negative if some
better bundle is cheaper than the own goods. -/
@[expose] noncomputable def betterCost [Fintype L] (p : L → ℝ) (z : N → L → ℝ) (i : N) : ℝ :=
  sInf {c | ∃ x, 0 ≤ x ∧ E.Prefers i x (z i) ∧ c = p ⬝ᵥ x - p ⬝ᵥ E.endowment i}

/-- **The price gap** of player `i`: the distance of the own bundle from the budget, plus the
distance between the budget and the cheapest better bundles.

The source counts the second part only if the better bundles are cheaper than the own goods. So the
gap here is at least as large, and an upper bound for it is also one for the source.

Reference: Anderson, *The Core in Perfectly Competitive Economies*, in: *Handbook of Game Theory*
1 (1992), ch. 14, (13). -/
@[expose] noncomputable def priceGap [Fintype L] (p : L → ℝ) (z : N → L → ℝ) (i : N) : ℝ :=
  |p ⬝ᵥ z i - p ⬝ᵥ E.endowment i| + |E.betterCost p z i|

variable {E} [Fintype L] {p : L → ℝ} {z : N → L → ℝ}

/-- The price gap is not negative. -/
theorem priceGap_nonneg (i : N) : 0 ≤ E.priceGap p z i := by
  unfold priceGap
  positivity

omit [Fintype L] in
/-- A little more of each good is better. -/
private theorem IsMonotone.prefers_add (hE : E.IsMonotone) (i : N) {y : L → ℝ} (hy : 0 ≤ y)
    {ε : ℝ} (hε : 0 < ε) : E.Prefers i (y + ε • 1) y :=
  (hE i).1 _ _ hy fun l => by simpa using hε

/-- The better bundles cost at least `c` more than the own goods, if this is true for each of
them. -/
theorem IsMonotone.le_betterCost (hE : E.IsMonotone) {i : N} (hz : 0 ≤ z i) {c : ℝ}
    (h : ∀ x, 0 ≤ x → E.Prefers i x (z i) → c ≤ p ⬝ᵥ x - p ⬝ᵥ E.endowment i) :
    c ≤ E.betterCost p z i := by
  refine le_csInf ⟨_, z i + (1 : ℝ) • 1, add_nonneg hz (by simp), hE.prefers_add i hz one_pos,
    rfl⟩ ?_
  rintro _ ⟨x, hx, hxz, rfl⟩
  exact h x hx hxz

/-- Bundles that are better than the own bundle can be almost as cheap. -/
theorem IsMonotone.betterCost_le (hE : E.IsMonotone) (hp : 0 ≤ p) {i : N} (hz : 0 ≤ z i) :
    E.betterCost p z i ≤ p ⬝ᵥ z i - p ⬝ᵥ E.endowment i := by
  have hp₁ : 0 ≤ p ⬝ᵥ 1 := dotProduct_nonneg_of_nonneg hp zero_le_one
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  have hε : 0 < δ / (p ⬝ᵥ 1 + 1) := by positivity
  have h₁ : E.betterCost p z i ≤
      p ⬝ᵥ (z i + (δ / (p ⬝ᵥ 1 + 1)) • 1) - p ⬝ᵥ E.endowment i := by
    refine csInf_le ⟨-(p ⬝ᵥ E.endowment i), ?_⟩ ⟨_, ?_, hE.prefers_add i hz hε, rfl⟩
    · rintro _ ⟨x, hx, -, rfl⟩
      linarith [dotProduct_nonneg_of_nonneg hp hx]
    · exact add_nonneg hz (smul_nonneg hε.le zero_le_one)
  have h₂ : δ / (p ⬝ᵥ 1 + 1) * p ⬝ᵥ 1 ≤ δ := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  rw [dotProduct_add, dotProduct_smul, smul_eq_mul] at h₁
  linarith

variable [Fintype N]

/-- In a competitive equilibrium, there are no price gaps. -/
theorem IsCompetitive.priceGap_eq_zero (hE : E.IsMonotone) (hp : 0 ≤ p)
    (h : E.IsCompetitive p z) (i : N) : E.priceGap p z i = 0 := by
  have h₁ : ∑ i, p ⬝ᵥ z i = ∑ i, p ⬝ᵥ E.endowment i := by
    rw [← dotProduct_sum, ← dotProduct_sum, h.1.2.2]
  have h₂ := (sum_eq_sum_iff_of_le fun i _ => (h.2 i).1).1 h₁ i (mem_univ i)
  have h₃ := hE.betterCost_le hp (h.1.1 i)
  have h₄ : 0 ≤ E.betterCost p z i := hE.le_betterCost (h.1.1 i) fun x hx hxz =>
    sub_nonneg.2 ((h.2 i).2 x hx hxz).le
  rw [priceGap, h₂, sub_self, abs_zero, zero_add, abs_eq_zero]
  linarith

/-! ### The proof of Anderson's theorem -/

/-- The changes of the own goods that make player `i` better off, and no change. -/
private def changes (E : PreferenceEconomy N L) (z : N → L → ℝ) (i : N) : Set (L → ℝ) :=
  insert 0 {v | 0 ≤ E.endowment i + v ∧ E.Prefers i (E.endowment i + v) (z i)}

omit [Fintype L] in
/-- If a sum of changes leaves over some of each good, then a coalition can do better. -/
private theorem IsStable.exists_nonneg_of_changes [Nonempty L] (hE : E.IsMonotone)
    (hz : E.IsStable z) {v : N → L → ℝ} (hv : ∀ i, v i ∈ changes E z i) :
    ∃ l, 0 ≤ (∑ i, v i) l := by
  classical
  by_contra! hneg
  let S : Finset N := {i | v i ≠ 0}
  have hsum : ∑ i ∈ S, v i = ∑ i, v i := sum_filter_ne_zero _
  have hS : S.Nonempty := by
    rw [nonempty_iff_ne_empty]
    intro hS
    obtain ⟨l⟩ := ‹Nonempty L›
    have := hneg l
    rw [← hsum, hS] at this
    simp at this
  have hcard : (0 : ℝ) < #S := by exact_mod_cast hS.card_pos
  -- Share what is left over equally.
  let e : L → ℝ := -(#S : ℝ)⁻¹ • ∑ i, v i
  have he (l : L) : 0 < e l := by
    simp only [e, Pi.smul_apply, smul_eq_mul, neg_mul]
    exact neg_pos.2 (mul_neg_of_pos_of_neg (inv_pos.2 hcard) (hneg l))
  have hv' {i : N} (hi : i ∈ S) :
      0 ≤ E.endowment i + v i ∧ E.Prefers i (E.endowment i + v i) (z i) :=
    (hv i).resolve_left (mem_filter.1 hi).2
  obtain ⟨i, hi, hnot⟩ := hz.2 S hS (fun i => if i ∈ S then E.endowment i + v i + e else 0) (by
    refine ⟨fun i => ?_, fun i hi => ite_eq_right hi, ?_⟩
    · dsimp only
      split_ifs with hi
      · exact add_nonneg (hv' hi).1 fun l => (he l).le
      · exact le_rfl
    · rw [sum_congr rfl fun i hi => ite_eq_left hi, sum_add_distrib, sum_add_distrib, hsum,
        sum_const,
        ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_neg, mul_inv_cancel₀ hcard.ne']
      simp)
  rw [ite_eq_left hi] at hnot
  exact hnot ((hE i).2 _ _ _ (hv' hi).1 (hz.1.1 i) (fun l => by simpa using he l) (hv' hi).2)

/-- The same is almost true for the convex hull. Here we use the Shapley–Folkman theorem. -/
private theorem IsStable.exists_le_of_mem_convexHull [Nonempty L] (hE : E.IsMonotone)
    (hz : E.IsStable z) {M : ℝ} (hM₀ : 0 ≤ M) (hM : ∀ i l, E.endowment i l ≤ M) {v : L → ℝ}
    (hv : v ∈ convexHull ℝ (∑ i, changes E z i)) : ∃ l, -(Fintype.card L * M) ≤ v l := by
  classical
  obtain ⟨y, hy, rfl, hcard⟩ := MathlibExtras.exists_sum_eq_of_mem_convexHull_sum _ hv
  rw [Module.finrank_fintype_fun_eq_card] at hcard
  have hy₀ (i : N) : -E.endowment i ≤ y i := by
    refine convexHull_min ?_ (convex_Ici _) (hy i)
    rintro v (rfl | hv)
    · exact neg_nonpos.2 (E.endowment_nonneg i)
    · exact neg_le_iff_add_nonneg'.2 hv.1
  -- Replace the few points that are not changes by zero.
  obtain ⟨l, hl⟩ := hz.exists_nonneg_of_changes hE
    (v := fun i => if y i ∈ changes E z i then y i else 0) fun i => by
      split_ifs with hi
      · exact hi
      · exact Set.mem_insert _ _
  refine ⟨l, ?_⟩
  rw [Finset.sum_apply] at hl ⊢
  have h₁ : ∑ i, (if y i ∈ changes E z i then y i else 0) l ≤
      ∑ i, (y i l + if y i ∈ changes E z i then 0 else M) := by
    refine sum_le_sum fun i _ => ?_
    split_ifs with hi
    · simp
    · have := hy₀ i l
      have := hM i l
      simp only [Pi.neg_apply, Pi.zero_apply] at *
      linarith
  have h₂ : ∑ i, (if y i ∈ changes E z i then 0 else M) ≤ Fintype.card L * M := by
    have h₃ : ∑ i, (if y i ∈ changes E z i then 0 else M) = #{i | y i ∉ changes E z i} * M := by
      rw [← nsmul_eq_mul, ← sum_const, sum_filter]
      exact sum_congr rfl fun i _ => by split_ifs <;> simp_all
    rw [h₃]
    refine mul_le_mul_of_nonneg_right ?_ hM₀
    rw [← Set.ncard_coe_finset, coe_filter_univ]
    exact_mod_cast hcard
  rw [sum_add_distrib] at h₁
  linarith

/-- There are prices such that each sum of changes costs at least `-k M`. -/
private theorem IsStable.exists_prices [Nonempty L] (hE : E.IsMonotone) (hz : E.IsStable z)
    {M : ℝ} (hM₀ : 0 ≤ M) (hM : ∀ i l, E.endowment i l ≤ M) :
    ∃ p : L → ℝ, 0 ≤ p ∧ ∑ l, p l = 1 ∧ ∀ v : N → L → ℝ, (∀ i, v i ∈ changes E z i) →
      -(Fintype.card L * M) ≤ ∑ i, p ⬝ᵥ v i := by
  classical
  let C : ℝ := Fintype.card L * M
  let Q : Set (L → ℝ) := {e | ∀ l, e l < -C}
  have hQ : IsOpen Q := by
    have : Q = ⋂ l, {e | e l < -C} := by ext e; simp [Q]
    rw [this]
    exact isOpen_iInter_of_finite fun l => isOpen_lt (continuous_apply l) continuous_const
  have hQ' : Convex ℝ Q := by
    have : Q = ⋂ l, {e | e l < -C} := by ext e; simp [Q]
    rw [this]
    exact convex_iInter fun l => convex_halfSpace_lt (LinearMap.proj (R := ℝ) l).isLinear _
  obtain ⟨f, u, hfQ, hf⟩ := geometric_hahn_banach_open hQ' hQ
    (convex_convexHull ℝ (∑ i, changes E z i)) (Set.disjoint_left.2 fun v hvQ hv => by
      obtain ⟨l, hl⟩ := hz.exists_le_of_mem_convexHull hE hM₀ hM hv
      exact absurd (hvQ l) (not_lt.2 hl))
  have h₀ : u ≤ 0 := by
    have := hf 0 (subset_convexHull ℝ _ (Set.mem_fintype_sum _ _ |>.2
      ⟨0, fun i => Set.mem_insert _ _, by simp⟩))
    simpa using this
  have hfx (x : L → ℝ) : f x = (fun l => f (Pi.single l 1)) ⬝ᵥ x := by
    conv_lhs => rw [pi_eq_sum_univ' x]
    simp only [map_sum, map_smul, smul_eq_mul, dotProduct]
    exact sum_congr rfl fun l _ => mul_comm _ _
  let q : L → ℝ := fun l => f (Pi.single l 1)
  have hq₀ : 0 ≤ q := fun l => by
    -- Otherwise, take a very large negative amount of this good.
    by_contra! hneg
    change q l < 0 at hneg
    let t : ℝ := |f (fun _ => -C - 1)| / -q l
    have ht : 0 ≤ t := div_nonneg (abs_nonneg _) (by linarith)
    have h₁ := hfQ ((fun _ => -C - 1) - t • Pi.single l 1) fun k => by
      have : 0 ≤ t * (Pi.single l 1 : L → ℝ) k := mul_nonneg ht (by
        rw [Pi.single_apply]; split_ifs <;> norm_num)
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      linarith
    rw [map_sub, map_smul, smul_eq_mul] at h₁
    change _ - t * q l < u at h₁
    have h₂ : t * q l = -|f (fun _ => -C - 1)| := by
      simp only [t]
      rw [div_mul_eq_mul_div, div_neg, mul_div_cancel_right₀ _ hneg.ne]
    linarith [neg_abs_le (f fun _ => -C - 1)]
  have hq₁ : 0 < ∑ l, q l := by
    refine (sum_nonneg fun l _ => hq₀ l).lt_of_ne fun h => ?_
    have h₁ : q = 0 := by
      ext l
      exact (sum_eq_zero_iff_of_nonneg fun l _ => hq₀ l).1 h.symm l (mem_univ l)
    have h₂ := hfQ (fun _ => -C - 1) fun _ => by linarith
    have h₃ := hf 0 (subset_convexHull ℝ _ (Set.mem_fintype_sum _ _ |>.2
      ⟨0, fun i => Set.mem_insert _ _, by simp⟩))
    rw [hfx] at h₂ h₃
    change q ⬝ᵥ _ < u at h₂
    change u ≤ q ⬝ᵥ _ at h₃
    rw [h₁, zero_dotProduct] at h₂ h₃
    linarith
  refine ⟨(∑ l, q l)⁻¹ • q, smul_nonneg (inv_nonneg.2 hq₁.le) hq₀, ?_, fun v hv => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum]
    exact inv_mul_cancel₀ hq₁.ne'
  · have h₁ := hf (∑ i, v i) (subset_convexHull ℝ _ (Set.mem_fintype_sum _ _ |>.2 ⟨v, hv, rfl⟩))
    have h₂ : -C * ∑ l, q l ≤ u := by
      refine le_of_forall_pos_lt_add fun δ hδ => ?_
      have h₃ := hfQ (fun _ => -C - δ / (∑ l, q l) / 2) fun _ => by
        have : 0 < δ / (∑ l, q l) / 2 := by positivity
        linarith
      rw [hfx, dotProduct, ← sum_mul] at h₃
      have h₄ : (∑ l, q l) * (-C - δ / (∑ l, q l) / 2) = -C * ∑ l, q l - δ / 2 := by
        field_simp
      change (∑ l, q l) * _ < u at h₃
      linarith
    rw [← dotProduct_sum, smul_dotProduct, smul_eq_mul, inv_mul_eq_div, le_div_iff₀ hq₁]
    rw [hfx] at h₁
    exact h₂.trans h₁

/-- **Anderson's theorem.** Let the preferences be monotone, and let no player own more than `M` of
one good. Then for each stable allocation, there are prices such that the price gaps of all players
together are at most `4 k M`, where `k` is the number of goods. The number of players does not
matter. The prices are not negative, and their sum is one. The preferences do not need to be convex.

Reference: Anderson, *The Core in Perfectly Competitive Economies*, in: *Handbook of Game Theory*
1 (1992), ch. 14, Theorem 5.1. -/
theorem IsStable.exists_sum_priceGap_le [Nonempty N] [Nonempty L] (hE : E.IsMonotone)
    (hz : E.IsStable z) {M : ℝ} (hM : ∀ i l, E.endowment i l ≤ M) :
    ∃ p : L → ℝ, 0 ≤ p ∧ ∑ l, p l = 1 ∧ ∑ i, E.priceGap p z i ≤ 4 * Fintype.card L * M := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty N›
  have hM₀ : 0 ≤ M := (E.endowment_nonneg i₀ (Classical.arbitrary L)).trans (hM i₀ _)
  obtain ⟨p, hp₀, hp₁, hchanges⟩ := hz.exists_prices hE hM₀ hM
  refine ⟨p, hp₀, hp₁, ?_⟩
  let a (i : N) : ℝ := p ⬝ᵥ z i - p ⬝ᵥ E.endowment i
  let b (i : N) : ℝ := E.betterCost p z i
  have hba (i : N) : b i ≤ a i := hE.betterCost_le hp₀ (hz.1.1 i)
  have ha : ∑ i, a i = 0 := by
    simp only [a, sum_sub_distrib, ← dotProduct_sum, hz.1.2.2, sub_self]
  -- The main point: the better bundles of all players are not much cheaper than their goods.
  have hb : -(Fintype.card L * M) ≤ ∑ i, min (b i) 0 := by
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    have hδ' : 0 < δ / (Fintype.card N + 1) := by positivity
    have hv (i : N) : ∃ v ∈ changes E z i, p ⬝ᵥ v ≤ min (b i) 0 + δ / (Fintype.card N + 1) := by
      rcases le_or_gt 0 (b i) with h | h
      · exact ⟨0, Set.mem_insert _ _, by rw [min_eq_right h, dotProduct_zero]; linarith⟩
      · have hne : {c | ∃ x, 0 ≤ x ∧ E.Prefers i x (z i) ∧
            c = p ⬝ᵥ x - p ⬝ᵥ E.endowment i}.Nonempty :=
          ⟨_, z i + (1 : ℝ) • 1, add_nonneg (hz.1.1 i) (by simp),
            hE.prefers_add i (hz.1.1 i) one_pos, rfl⟩
        obtain ⟨_, ⟨x, hx, hxz, rfl⟩, hlt⟩ :=
          exists_lt_of_csInf_lt hne (lt_add_of_pos_right (b i) hδ')
        refine ⟨x - E.endowment i, Set.mem_insert_of_mem _ ?_, ?_⟩
        · rw [Set.mem_ofPred_eq, add_sub_cancel]
          exact ⟨hx, hxz⟩
        · rw [min_eq_left h.le, dotProduct_sub]
          exact hlt.le
    choose v hv hvb using hv
    have h₁ := (hchanges v hv).trans (sum_le_sum fun i _ => hvb i)
    rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul] at h₁
    have h₂ : Fintype.card N * (δ / (Fintype.card N + 1)) ≤ δ := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith
    linarith
  have hgap (i : N) : E.priceGap p z i ≤ 2 * a i - 4 * min (b i) 0 := by
    change |a i| + |b i| ≤ _
    have := hba i
    rcases le_total 0 (b i) with h | h
    · rw [min_eq_right h, abs_of_nonneg h, abs_of_nonneg (h.trans this)]
      linarith
    · rw [min_eq_left h, abs_of_nonpos h]
      rcases abs_cases (a i) with h' | h' <;> linarith
  calc ∑ i, E.priceGap p z i ≤ ∑ i, (2 * a i - 4 * min (b i) 0) := sum_le_sum fun i _ => hgap i
    _ = -(4 * ∑ i, min (b i) 0) := by
      rw [sum_sub_distrib, ← mul_sum, ← mul_sum, ha]
      ring
    _ ≤ 4 * Fintype.card L * M := by linarith

/-- For suitable prices, at most `4 k M / ε` players have a price gap of `ε` or more. This number
does not depend on the number of players. -/
theorem IsStable.exists_card_priceGap_le [Nonempty N] [Nonempty L] (hE : E.IsMonotone)
    (hz : E.IsStable z) {M : ℝ} (hM : ∀ i l, E.endowment i l ≤ M) :
    ∃ p : L → ℝ, 0 ≤ p ∧ ∑ l, p l = 1 ∧ ∀ ε > 0,
      (#{i | ε ≤ E.priceGap p z i} : ℝ) ≤ 4 * Fintype.card L * M / ε := by
  obtain ⟨p, hp₀, hp₁, h⟩ := hz.exists_sum_priceGap_le hE hM
  refine ⟨p, hp₀, hp₁, fun ε hε => (le_div_iff₀ hε).2 ?_⟩
  rw [← nsmul_eq_mul]
  refine (card_nsmul_le_sum _ _ _ fun i hi => (mem_filter.1 hi).2).trans (le_trans ?_ h)
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i _ _ => priceGap_nonneg i

end PreferenceEconomy

namespace ExchangeEconomy

variable {N L : Type*} {E : ExchangeEconomy N L} {z : N → L → ℝ} [Fintype N]

/-- Both notions of a stable allocation agree. -/
theorem isStable_toPreferenceEconomy : E.toPreferenceEconomy.IsStable z ↔ E.IsStable z := by
  simp only [PreferenceEconomy.IsStable, IsStable, toPreferenceEconomy, not_lt]
  rfl

/-- Both notions of a competitive equilibrium agree. -/
theorem isCompetitive_toPreferenceEconomy [Fintype L] {p : L → ℝ} :
    E.toPreferenceEconomy.IsCompetitive p z ↔ E.IsCompetitive p z :=
  Iff.rfl

end ExchangeEconomy

end

end GameTheoryLib
