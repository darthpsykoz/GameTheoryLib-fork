module

public import GameTheoryLib.Coalitional.ExchangeEconomy
public import Mathlib.LinearAlgebra.Matrix.DotProduct

import Mathlib.Algebra.Order.Pi
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Market prices in large exchange economies

In a market, each good has a price. Each player can sell the own goods and buy the best bundle for
this money. If the bundles of all players together are equal to the goods that exist, then this is a
*competitive equilibrium* (`IsCompetitive`).

A competitive equilibrium is stable: no coalition can do better with its own goods
(`IsCompetitive.isStable`). The converse is false for a few players, because they can bargain. But
let there be `r` copies of each player (`replicate`). For large `r`, there are many coalitions, and
only the allocations with market prices are stable against all of them. This is the theorem of
Debreu and Scarf (`exists_isCompetitive_of_forall_isStable`, `forall_isStable_iff`).

For the proof, look at all changes of bundles that make some player better off. If a weighted
average of such changes is zero, then a coalition with suitable numbers of copies can do better. So
zero is not in the convex hull, and a hyperplane through zero gives the prices.

The file `EqualTreatment` shows that copies of a player get equal bundles, and that a competitive
equilibrium exists.

References: Kannai, *The Core and Balancedness*, in: *Handbook of Game Theory* 1 (1992), ch. 12,
§7, pages 384 and 385; Anderson, *The Core in Perfectly Competitive Economies*, in the same
volume, ch. 14, §1. Both sources state the results of Debreu and Scarf (1963) without proofs.
-/

namespace GameTheoryLib

public section

open Filter Finset Topology
open scoped Pointwise

namespace ExchangeEconomy

variable {N L : Type*} (E : ExchangeEconomy N L)

/-- **A stable allocation.** All goods are shared, and no coalition can do better for all of its
members with its own goods. In other words, the allocation is in the core.

Reference: Kannai, *The Core and Balancedness*, in: *Handbook of Game Theory* 1 (1992),
Remark 7.1. -/
@[expose] def IsStable [Fintype N] (z : N → L → ℝ) : Prop :=
  z ∈ E.allocations univ ∧ ∀ S : Finset N, S.Nonempty → ∀ z' ∈ E.allocations S,
    ∃ i ∈ S, E.utility i (z' i) ≤ E.utility i (z i)

/-- **A competitive equilibrium** with the prices `p`. All goods are shared. Each player can pay the
own bundle with the own goods, and each better bundle costs more.

Reference: Kannai, *The Core and Balancedness*, in: *Handbook of Game Theory* 1 (1992), (7.6). -/
@[expose] def IsCompetitive [Fintype N] [Fintype L] (p : L → ℝ) (z : N → L → ℝ) : Prop :=
  z ∈ E.allocations univ ∧ ∀ i, p ⬝ᵥ z i ≤ p ⬝ᵥ E.endowment i ∧
    ∀ x, 0 ≤ x → E.utility i (z i) < E.utility i x → p ⬝ᵥ E.endowment i < p ⬝ᵥ x

/-- The economy with `r` copies of each player. Copies have the same goods and the same
preferences.

Reference: Kannai, *The Core and Balancedness*, in: *Handbook of Game Theory* 1 (1992), §7,
page 385. -/
@[expose] def replicate (r : ℕ) : ExchangeEconomy (N × Fin r) L where
  endowment i := E.endowment i.1
  endowment_nonneg i := E.endowment_nonneg i.1
  utility i := E.utility i.1
  continuousOn_utility i := E.continuousOn_utility i.1
  quasiconcaveOn_utility i := E.quasiconcaveOn_utility i.1

variable {E} [Fintype N] {p : L → ℝ} {z : N → L → ℝ}

/-- **Market prices are stable.** A coalition of players who all do better needs more than its own
goods are worth.

Reference: Kannai, *The Core and Balancedness*, in: *Handbook of Game Theory* 1 (1992), §7,
page 385. -/
theorem IsCompetitive.isStable [Fintype L] (h : E.IsCompetitive p z) : E.IsStable z := by
  refine ⟨h.1, fun S hS z' hz' => ?_⟩
  by_contra! hbetter
  have h₁ := sum_lt_sum_of_nonempty hS fun i hi => (h.2 i).2 (z' i) (hz'.1 i) (hbetter i hi)
  rw [← dotProduct_sum, ← dotProduct_sum, hz'.2.2] at h₁
  exact lt_irrefl _ h₁

/-- To show that an allocation is not stable, it is enough to have a list of different players and
better bundles for them, such that these bundles use exactly their own goods. -/
theorem not_isStable_of_embedding {K : Type*} [Fintype K] [Nonempty K] (f : K ↪ N)
    (x : K → L → ℝ) (hx : ∀ k, 0 ≤ x k) (hsum : ∑ k, x k = ∑ k, E.endowment (f k))
    (hbetter : ∀ k, E.utility (f k) (z (f k)) < E.utility (f k) (x k)) : ¬E.IsStable z := by
  classical
  intro h
  have happly (k : K) : Function.extend f x 0 (f k) = x k := f.injective.extend_apply x 0 k
  have hz' : Function.extend f x 0 ∈ E.allocations (univ.map f) := by
    refine ⟨fun i => ?_, fun i hi => ?_, ?_⟩
    · by_cases hi : ∃ k, f k = i
      · obtain ⟨k, rfl⟩ := hi
        exact happly k ▸ hx k
      · rw [Function.extend_apply' _ _ _ hi]
        exact le_rfl
    · exact Function.extend_apply' _ _ _ fun ⟨k, hk⟩ => hi (mem_map.2 ⟨k, mem_univ k, hk⟩)
    · rw [sum_map, sum_map]
      exact (sum_congr rfl fun k _ => happly k).trans hsum
  obtain ⟨i, hi, hle⟩ := h.2 (univ.map f) (univ_nonempty.map) _ hz'
  obtain ⟨k, -, rfl⟩ := mem_map.1 hi
  rw [happly] at hle
  exact absurd (hbetter k) (not_lt.2 hle)

/-- If each copy gets the same bundle as the original player, then the goods of the larger economy
are shared. -/
theorem copies_mem_allocations {r : ℕ} (hz : z ∈ E.allocations univ) :
    (fun i : N × Fin r => z i.1) ∈ (E.replicate r).allocations univ := by
  refine ⟨fun i => hz.1 i.1, fun i hi => absurd (mem_univ i) hi, ?_⟩
  simp only [replicate, Fintype.sum_prod_type_right, hz.2.2]

/-- Copies of the players can use the same prices. -/
theorem IsCompetitive.replicate [Fintype L] (h : E.IsCompetitive p z) (r : ℕ) :
    (E.replicate r).IsCompetitive p fun i => z i.1 :=
  ⟨copies_mem_allocations h.1, fun i => h.2 i.1⟩

/-! ### Stable allocations of large economies -/

/-- The changes of the own goods that make player `i` better off than the bundle `z i`. -/
private def better (E : ExchangeEconomy N L) (z : N → L → ℝ) : Set (L → ℝ) :=
  {v | ∃ i, 0 ≤ E.endowment i + v ∧ E.utility i (z i) < E.utility i (E.endowment i + v)}

/-- If a coalition with several copies of the same player can do better, then the allocation is not
stable. Member `m` of the coalition is a copy of `τ m` and gets the bundle `x m`. -/
private theorem not_isStable_of_family {r : ℕ} (hr : 0 < r) (τ : Fin r → N) (x : Fin r → L → ℝ)
    (hx : ∀ m, 0 ≤ x m) (hsum : ∑ m, x m = ∑ m, E.endowment (τ m))
    (hbetter : ∀ m, E.utility (τ m) (z (τ m)) < E.utility (τ m) (x m)) :
    ¬(E.replicate r).IsStable fun i => z i.1 :=
  have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  not_isStable_of_embedding (E := E.replicate r)
    ⟨fun m => (τ m, m), fun _ _ hab => (Prod.ext_iff.1 hab).2⟩ x hx hsum hbetter

/-- The main step. If a weighted average of changes that make players better off is zero, then the
allocation is not stable for some number of copies. -/
private theorem zero_notMem_convexHull (hz : ∀ r, (E.replicate r).IsStable fun i => z i.1) :
    (0 : L → ℝ) ∉ convexHull ℝ (better E z) := by
  classical
  intro h
  obtain ⟨ι, _, w, v, hw₀, hw₁, hv, hzero⟩ := mem_convexHull_iff_exists_fintype.1 h
  choose τ hτ₀ hτ using hv
  let J := {j // w j ≠ 0}
  have hwJ (j : J) : 0 < w j := (hw₀ j).lt_of_ne j.2.symm
  have hJ : Nonempty J := by
    by_contra hJ
    have h₁ : ∀ j, w j = 0 := fun j => by
      by_contra hj
      exact hJ ⟨⟨j, hj⟩⟩
    simp [h₁] at hw₁
  have hsumJ : ∑ j : J, w j • v j = 0 := by
    rw [← hzero, ← Fintype.sum_subtype_add_sum_subtype (fun j => w j ≠ 0) fun j => w j • v j,
      left_eq_add]
    exact sum_eq_zero fun j _ => by rw [not_ne_iff.1 j.2, zero_smul]
  -- For many copies, the numbers of copies are almost proportional to the weights.
  let a (n : ℕ) (j : J) : ℕ := ⌈w j * n⌉₊
  let s (n : ℕ) (j : J) : ℝ := w j * n / a n j
  have hs (j : J) : Tendsto (fun n => s n j) atTop (𝓝 1) := by
    have h₁ := (tendsto_nat_ceil_mul_div_atTop (hw₀ j)).comp tendsto_natCast_atTop_atTop
    have h₂ := (tendsto_const_nhds (x := w j)).div h₁ (hwJ j).ne'
    rw [div_self (hwJ j).ne'] at h₂
    refine h₂.congr fun n => ?_
    simp only [Pi.div_apply, Function.comp_apply, s, a]
    rw [div_div_eq_mul_div]
  have ha {n : ℕ} (hn : 0 < n) (j : J) : 0 < a n j :=
    Nat.ceil_pos.2 (mul_pos (hwJ j) (by exact_mod_cast hn))
  have hs₀ (n : ℕ) (j : J) : 0 ≤ s n j := div_nonneg (mul_nonneg (hw₀ j) n.cast_nonneg)
    (Nat.cast_nonneg _)
  have hs₁ {n : ℕ} (hn : 0 < n) (j : J) : s n j ≤ 1 :=
    (div_le_one (by exact_mod_cast ha hn j)).2 (Nat.le_ceil _)
  have hnonneg {c : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) (j : ι) : 0 ≤ E.endowment (τ j) + c • v j := by
    have h₁ : E.endowment (τ j) + c • v j =
        (1 - c) • E.endowment (τ j) + c • (E.endowment (τ j) + v j) := by module
    rw [h₁]
    exact add_nonneg (smul_nonneg (sub_nonneg.2 hc₁) (E.endowment_nonneg _))
      (smul_nonneg hc₀ (hτ₀ j))
  -- So the members of the coalition are still better off.
  have hev : ∀ᶠ n in atTop, 0 < n ∧ ∀ j : J, E.utility (τ j) (z (τ j)) <
      E.utility (τ j) (E.endowment (τ j) + s n j • v j) := by
    refine (eventually_gt_atTop 0).and (eventually_all.2 fun j => ?_)
    have h₁ : Tendsto (fun n => E.endowment (τ j) + s n j • v j) atTop
        (𝓝[Set.Ici 0] (E.endowment (τ j) + v j)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · simpa using tendsto_const_nhds.add ((hs j).smul_const (v j))
      · filter_upwards [eventually_gt_atTop 0] with n hn
        exact hnonneg (hs₀ n j) (hs₁ hn j) j
    exact ((E.continuousOn_utility (τ j) _ (hτ₀ j)).tendsto.comp h₁).eventually_const_lt (hτ j)
  obtain ⟨n, hn, hbetter⟩ := hev.exists
  -- The coalition has `a n j` copies of the player `τ j`.
  let e := Fintype.equivFin (Σ j : J, Fin (a n j))
  have hcard : 0 < Fintype.card (Σ j : J, Fin (a n j)) := by
    obtain ⟨j⟩ := hJ
    exact Fintype.card_pos_iff.2 ⟨⟨j, ⟨0, ha hn j⟩⟩⟩
  refine not_isStable_of_family (E := E) (z := z) hcard (fun m => τ (e.symm m).1)
    (fun m => E.endowment (τ (e.symm m).1) + s n (e.symm m).1 • v (e.symm m).1)
    (fun m => hnonneg (hs₀ _ _) (hs₁ hn _) _) ?_ (fun m => hbetter _) (hz _)
  rw [sum_add_distrib, add_eq_left,
    e.symm.sum_comp fun k => s n k.1 • v k.1, Fintype.sum_sigma]
  have h₁ (j : J) : ∑ _q : Fin (a n j), s n j • v j = (n : ℝ) • w j • v j := by
    rw [sum_const, card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, smul_smul]
    congr 1
    have h₂ : (a n j : ℝ) ≠ 0 := by exact_mod_cast (ha hn j).ne'
    simp only [s]
    field_simp
  simp only [h₁, ← smul_sum, hsumJ, smul_zero]

/-- **The theorem of Debreu and Scarf.** Suppose that each player owns something of each good and
always likes more goods better. Let an allocation be stable for each number of copies of the
players, if each copy gets the same bundle as the original player. Then there are prices for which
it is a competitive equilibrium. The prices are not negative, and not all are zero.

References: Kannai, *The Core and Balancedness*, in: *Handbook of Game Theory* 1 (1992), §7,
page 385; Anderson, *The Core in Perfectly Competitive Economies*, ch. 14 of the same volume, §1. -/
theorem exists_isCompetitive_of_forall_isStable [Fintype L] [Nonempty N] [Nonempty L]
    (hω : ∀ i l, 0 < E.endowment i l) (hmono : ∀ i, StrictMonoOn (E.utility i) (Set.Ici 0))
    (hz : ∀ r, (E.replicate r).IsStable fun i => z i.1) :
    ∃ p : L → ℝ, 0 ≤ p ∧ p ≠ 0 ∧ E.IsCompetitive p z := by
  classical
  -- The allocation shares the goods of the original economy.
  have hz₁ : z ∈ E.allocations univ := by
    refine ⟨fun i => (hz 1).1.1 (i, 0), fun i hi => absurd (mem_univ i) hi, ?_⟩
    have h := (hz 1).1.2.2
    simpa [replicate, Fintype.sum_prod_type_right] using h
  -- Separate zero from an open convex set.
  let Q : Set (L → ℝ) := {e | ∀ l, 0 < e l}
  have hQ : IsOpen Q := by
    have : Q = ⋂ l, {e | 0 < e l} := by ext e; simp [Q]
    rw [this]
    exact isOpen_iInter_of_finite fun l => isOpen_lt continuous_const (continuous_apply l)
  have hQ' : Convex ℝ Q := fun x hx y hy a b ha hb hab l => by
    have h₁ := hx l
    have h₂ := hy l
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rcases ha.eq_or_lt with rfl | ha
    · rw [zero_add] at hab
      simpa [hab] using h₂
    · positivity
  have hup {v e : L → ℝ} (hv : v ∈ convexHull ℝ (better E z)) (he : 0 ≤ e) :
      v + e ∈ convexHull ℝ (better E z) := by
    have h₁ : v + e ∈ e +ᵥ convexHull ℝ (better E z) :=
      Set.mem_vadd_set.2 ⟨v, hv, (vadd_eq_add e v).trans (add_comm e v)⟩
    rw [← convexHull_vadd] at h₁
    refine convexHull_mono ?_ h₁
    rintro _ ⟨x, ⟨i, hx₀, hx⟩, rfl⟩
    change e + x ∈ _
    rw [add_comm e x]
    have h₃ : E.endowment i + x ≤ E.endowment i + (x + e) := by
      rw [← add_assoc]
      exact le_add_of_nonneg_right he
    exact ⟨i, hx₀.trans h₃, hx.trans_le ((hmono i).monotoneOn hx₀ (hx₀.trans h₃) h₃)⟩
  obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point (x := (0 : L → ℝ))
    ((convex_convexHull ℝ (better E z)).add hQ') hQ.add_left (by
      rintro ⟨v, hv, e, he, hve⟩
      refine zero_notMem_convexHull hz ?_
      have h₁ := hup hv fun l => (he l).le
      rwa [show v + e = 0 from hve] at h₁)
  let p : L → ℝ := fun l => -f (Pi.single l 1)
  have hp (x : L → ℝ) : p ⬝ᵥ x = -f x := by
    have h₁ : f x = ∑ l, x l * f (Pi.single l 1) := by
      conv_lhs => rw [pi_eq_sum_univ' x]
      simp only [map_sum, map_smul, smul_eq_mul]
    rw [h₁, dotProduct, ← sum_neg_distrib]
    exact sum_congr rfl fun l _ => by ring
  have hpos {v e : L → ℝ} (hv : v ∈ better E z) (he : ∀ l, 0 < e l) : 0 < p ⬝ᵥ (v + e) := by
    have h₁ := hf (v + e) ⟨v, subset_convexHull ℝ _ hv, e, he, rfl⟩
    rw [map_zero] at h₁
    rw [hp]
    linarith
  have hlim {v e : L → ℝ} (h : ∀ ε > (0 : ℝ), 0 < p ⬝ᵥ (v + ε • e)) : 0 ≤ p ⬝ᵥ v := by
    refine le_of_forall_pos_lt_add fun δ hδ => ?_
    have h₁ : 0 < |p ⬝ᵥ e| + 1 := by positivity
    have h₂ := h (δ / (|p ⬝ᵥ e| + 1)) (by positivity)
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul] at h₂
    have h₃ : δ / (|p ⬝ᵥ e| + 1) * p ⬝ᵥ e ≤ δ / (|p ⬝ᵥ e| + 1) * (|p ⬝ᵥ e| + 1) := by
      gcongr
      linarith [le_abs_self (p ⬝ᵥ e)]
    rw [div_mul_cancel₀ δ h₁.ne'] at h₃
    linarith
  -- More of each good is better.
  have hz₂ (i : N) {ε : ℝ} (hε : 0 < ε) : z i + ε • 1 - E.endowment i ∈ better E z := by
    have h₁ : z i ≤ z i + ε • 1 := le_add_of_nonneg_right (smul_nonneg hε.le zero_le_one)
    refine ⟨i, ?_, ?_⟩
    · rw [add_sub_cancel]
      exact (hz₁.1 i).trans h₁
    · rw [add_sub_cancel]
      refine hmono i (hz₁.1 i) ((hz₁.1 i).trans h₁) (h₁.lt_of_ne fun h => ?_)
      obtain ⟨l⟩ := ‹Nonempty L›
      have := congrFun h l
      simp only [Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one] at this
      linarith
  obtain ⟨i₀⟩ := ‹Nonempty N›
  have hp₀ : 0 ≤ p := fun l => by
    have h₁ : 0 ≤ p ⬝ᵥ Pi.single l 1 := by
      refine hlim (e := z i₀ + (1 : ℝ) • 1 - E.endowment i₀ + 1) fun ε hε => ?_
      have h₂ := hpos (hz₂ i₀ one_pos) (e := ε⁻¹ • Pi.single l 1 + 1) fun k => by
        have h₃ : 0 ≤ (Pi.single l 1 : L → ℝ) k := by
          rw [Pi.single_apply]
          split_ifs <;> norm_num
        simp only [Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul]
        positivity
      have h₄ := mul_pos hε h₂
      rw [← smul_eq_mul, ← dotProduct_smul] at h₄
      convert h₄ using 2
      generalize (Pi.single l 1 : L → ℝ) = e
      ext k
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul]
      field_simp
      ring
    simpa using h₁
  have hp₁ : p ≠ 0 := fun h => by
    have := hpos (hz₂ i₀ one_pos) (e := 1) fun _ => one_pos
    simp [h] at this
  have hworth (i : N) : 0 < p ⬝ᵥ E.endowment i := by
    obtain ⟨l, hl⟩ := Function.ne_iff.1 hp₁
    exact sum_pos' (fun k _ => mul_nonneg (hp₀ k) (hω i k).le)
      ⟨l, mem_univ l, mul_pos ((hp₀ l).lt_of_ne hl.symm) (hω i l)⟩
  -- A better bundle is not cheaper than the own goods.
  have hcost (i : N) {x : L → ℝ} (hx₀ : 0 ≤ x) (hx : E.utility i (z i) < E.utility i x) :
      p ⬝ᵥ E.endowment i ≤ p ⬝ᵥ x := by
    have h₁ : 0 ≤ p ⬝ᵥ (x - E.endowment i) := hlim (e := 1) fun ε hε =>
      hpos ⟨i, by rwa [add_sub_cancel], by rwa [add_sub_cancel]⟩ fun l => by simpa using hε
    rw [dotProduct_sub] at h₁
    linarith
  have hge (i : N) : p ⬝ᵥ E.endowment i ≤ p ⬝ᵥ z i := by
    have h₁ : 0 ≤ p ⬝ᵥ (z i - E.endowment i) := hlim (e := 1 + 1) fun ε hε => by
      have h₂ := hpos (hz₂ i hε) (e := ε • 1) fun l => by simpa using hε
      convert h₂ using 2
      rw [smul_add]
      abel
    rw [dotProduct_sub] at h₁
    linarith
  have heq (i : N) : p ⬝ᵥ z i = p ⬝ᵥ E.endowment i := by
    have h₁ : ∑ i, p ⬝ᵥ E.endowment i = ∑ i, p ⬝ᵥ z i := by
      rw [← dotProduct_sum, ← dotProduct_sum, hz₁.2.2]
    exact ((sum_eq_sum_iff_of_le fun i _ => hge i).1 h₁ i (mem_univ i)).symm
  refine ⟨p, hp₀, hp₁, hz₁, fun i => ⟨(heq i).le, fun x hx₀ hx => ?_⟩⟩
  -- A better bundle for the same money would allow a cheaper bundle that is still better.
  refine (hcost i hx₀ hx).lt_of_ne fun h => ?_
  have h₁ : Tendsto (fun c : ℝ => c • x) (𝓝[<] 1) (𝓝[Set.Ici 0] x) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun c : ℝ => c • x) (𝓝 1) (𝓝 ((1 : ℝ) • x)) :=
        (continuous_id.smul continuous_const).tendsto 1
      rw [one_smul] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with c hc
      exact smul_nonneg hc.1.le hx₀
  have h₂ := ((E.continuousOn_utility i x hx₀).tendsto.comp h₁).eventually_const_lt hx
  obtain ⟨c, hc, hc'⟩ := (h₂.and (Ioo_mem_nhdsLT (zero_lt_one' ℝ))).exists
  have h₃ := hcost i (smul_nonneg hc'.1.le hx₀) hc
  rw [dotProduct_smul, smul_eq_mul, ← h] at h₃
  nlinarith [hworth i, hc'.2]

/-- **Stable for all numbers of copies means competitive.** Suppose that each player owns something
of each good and always likes more goods better. An allocation is stable for each number of copies
if and only if it is a competitive equilibrium for some prices.

References: Kannai, *The Core and Balancedness*, in: *Handbook of Game Theory* 1 (1992), §7,
page 385; Anderson, *The Core in Perfectly Competitive Economies*, ch. 14 of the same volume, §1. -/
theorem forall_isStable_iff [Fintype L] [Nonempty N] [Nonempty L]
    (hω : ∀ i l, 0 < E.endowment i l) (hmono : ∀ i, StrictMonoOn (E.utility i) (Set.Ici 0)) :
    (∀ r, (E.replicate r).IsStable fun i => z i.1) ↔ ∃ p, E.IsCompetitive p z :=
  ⟨fun h => (exists_isCompetitive_of_forall_isStable hω hmono h).imp fun _ h => h.2.2,
    fun ⟨_, h⟩ r => (h.replicate r).isStable⟩

end ExchangeEconomy

end

end GameTheoryLib
