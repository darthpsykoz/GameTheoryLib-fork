module

public import GameTheoryLib.Coalitional.MarketPrices

import Mathlib.Algebra.Order.Pi
import Mathlib.Analysis.Convex.Combination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Compactness.Compact

/-!
# Equal bundles for equal players, and existence of market prices

Suppose that each player likes a mixture of two different bundles better than the worse one of them.
Then copies of the same player get the same bundle in each stable allocation
(`IsStable.eq_of_copies`). So a stable allocation of a large economy is a list with one bundle for
each original player.

This shows that market prices exist (`exists_isCompetitive`). By the theorem of Scarf, there is a
stable allocation for each number of copies. More copies leave fewer stable allocations. These sets
are compact and not empty, so some allocation is stable for each number of copies. By the theorem
of Debreu and Scarf in `MarketPrices`, it is a competitive equilibrium.

Reference: Kannai, *The Core and Balancedness*, in: *Handbook of Game Theory* 1 (1992), ch. 12, §7,
page 385. The source describes this way to an equilibrium, without the details.
-/

namespace GameTheoryLib

public section

open Filter Finset Topology

variable {N L : Type*}

/-- **Mixtures are better.** A mixture of two different bundles is better than the worse one of
them. The source calls such preferences strictly convex. -/
@[expose] def LikesMixtures (u : (L → ℝ) → ℝ) : Prop :=
  ∀ x y : L → ℝ, 0 ≤ x → 0 ≤ y → x ≠ y → ∀ a b : ℝ, 0 < a → 0 < b → a + b = 1 →
    min (u x) (u y) < u (a • x + b • y)

namespace ExchangeEconomy

variable {E : ExchangeEconomy N L}

/-- The average of bundles is at least as good as the worst one. -/
private theorem le_utility_average {K : Type*} {s : Finset K} (hs : s.Nonempty) (i : N)
    {x : K → L → ℝ} (hx : ∀ k ∈ s, 0 ≤ x k) {c : ℝ} (hc : ∀ k ∈ s, c ≤ E.utility i (x k)) :
    0 ≤ (#s : ℝ)⁻¹ • ∑ k ∈ s, x k ∧ c ≤ E.utility i ((#s : ℝ)⁻¹ • ∑ k ∈ s, x k) := by
  have h₀ : (#s : ℝ) ≠ 0 := by exact_mod_cast hs.card_ne_zero
  have := (E.quasiconcaveOn_utility i c).sum_mem (t := s) (w := fun _ => (#s : ℝ)⁻¹) (z := x)
    (fun _ _ => by positivity) (by rw [sum_const, nsmul_eq_mul, mul_inv_cancel₀ h₀])
    fun k hk => ⟨hx k hk, hc k hk⟩
  rwa [← smul_sum] at this

/-- If the bundles are not all equal, then the average is better than the worst one. -/
private theorem lt_utility_average {r : ℕ} (i : N) (hmix : LikesMixtures (E.utility i))
    {x : Fin r → L → ℝ} (hx : ∀ k, 0 ≤ x k) {c : ℝ} (hc : ∀ k, c ≤ E.utility i (x k))
    {q q' : Fin r} (hq : x q ≠ x q') : c < E.utility i ((r : ℝ)⁻¹ • ∑ k, x k) := by
  have hqq : q ≠ q' := fun h => hq (h ▸ rfl)
  have hr : (0 : ℝ) < r := by exact_mod_cast q.pos
  -- Some bundle is different from the average of the others.
  obtain ⟨k, hk⟩ : ∃ k, x k ≠ (r : ℝ)⁻¹ • ∑ k, x k := by
    by_contra! h
    exact hq ((h q).trans (h q').symm)
  have hs : (univ.erase k).Nonempty := by
    by_cases h : q = k
    · exact ⟨q', mem_erase.2 ⟨fun h' => hqq (h.trans h'.symm), mem_univ _⟩⟩
    · exact ⟨q, mem_erase.2 ⟨h, mem_univ _⟩⟩
  have hcard : (#(univ.erase k) : ℝ) = r - 1 := by
    rw [card_erase_of_mem (mem_univ k), card_univ, Fintype.card_fin, Nat.cast_sub q.pos,
      Nat.cast_one]
  have hr₁ : (0 : ℝ) < r - 1 := hcard ▸ by exact_mod_cast hs.card_pos
  obtain ⟨h₀, h₁⟩ := le_utility_average (E := E) hs i (fun k _ => hx k) fun k _ => hc k
  rw [hcard] at h₀ h₁
  set y := ((r : ℝ) - 1)⁻¹ • ∑ k ∈ univ.erase k, x k with hy
  have havg : (r : ℝ)⁻¹ • ∑ k, x k = (r : ℝ)⁻¹ • x k + (((r : ℝ) - 1) / r) • y := by
    rw [← add_sum_erase univ x (mem_univ k), smul_add, hy, smul_smul]
    congr 2
    field_simp
  have hne : x k ≠ y := fun h => hk (by
    rw [havg, ← h, ← add_smul, show (r : ℝ)⁻¹ + (r - 1) / r = 1 by field_simp; ring, one_smul])
  rw [havg]
  exact (le_min (hc k) h₁).trans_lt (hmix _ _ (hx k) h₀ hne _ _ (by positivity) (by positivity)
    (by field_simp; ring))

variable [Fintype N]

/-- **Equal players get equal bundles.** Suppose that all players always like more goods better, and
like mixtures better. In a stable allocation of the economy with `r` copies of each player, all
copies of the same player get the same bundle.

Reference: Kannai, *The Core and Balancedness*, in: *Handbook of Game Theory* 1 (1992), §7,
page 385. -/
theorem IsStable.eq_of_copies (hmono : ∀ i, StrictMonoOn (E.utility i) (Set.Ici 0))
    (hmix : ∀ i, LikesMixtures (E.utility i)) {r : ℕ} {w : N × Fin r → L → ℝ}
    (hw : (E.replicate r).IsStable w) (i : N) (q q' : Fin r) : w (i, q) = w (i, q') := by
  classical
  by_contra hne
  have hr : (0 : ℝ) < r := by exact_mod_cast q.pos
  have : Nonempty N := ⟨i⟩
  have hw₀ (j : N × Fin r) : 0 ≤ w j := hw.1.1 j
  -- The coalition consists of the copies with the worst bundles.
  have hmin (j : N) : ∃ m : Fin r, ∀ k, E.utility j (w (j, m)) ≤ E.utility j (w (j, k)) := by
    obtain ⟨m, -, hm⟩ := exists_min_image univ (fun k => E.utility j (w (j, k))) ⟨q, mem_univ q⟩
    exact ⟨m, fun k => hm k (mem_univ k)⟩
  choose m hm using hmin
  -- The average bundles are at least as good, and better for player `i`.
  let y : N → L → ℝ := fun j => (r : ℝ)⁻¹ • ∑ k, w (j, k)
  have hy (j : N) : 0 ≤ y j ∧ E.utility j (w (j, m j)) ≤ E.utility j (y j) := by
    have := le_utility_average (E := E) (s := (univ : Finset (Fin r))) ⟨q, mem_univ q⟩ j
      (fun k _ => hw₀ (j, k)) fun k _ => hm j k
    rwa [card_univ, Fintype.card_fin] at this
  have hyi : E.utility i (w (i, m i)) < E.utility i (y i) :=
    lt_utility_average (E := E) i (hmix i) (fun k => hw₀ (i, k)) (hm i) hne
  have hyi₀ : y i ≠ 0 := fun h => by
    have h₁ : ∑ k, w (i, k) = 0 := (smul_eq_zero.1 h).resolve_left (inv_ne_zero hr.ne')
    have h₂ := (sum_eq_zero_iff_of_nonneg fun k _ => hw₀ (i, k)).1 h₁
    exact hne ((h₂ q (mem_univ q)).trans (h₂ q' (mem_univ q')).symm)
  have hsum : ∑ j, y j = ∑ j, E.endowment j := by
    have h₁ := hw.1.2.2
    simp only [replicate, Fintype.sum_prod_type, sum_const, card_univ, Fintype.card_fin] at h₁
    rw [← smul_sum, h₁, ← smul_sum, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
      inv_mul_cancel₀ hr.ne', one_smul]
  -- Player `i` can give a small part to all members, and is still better off.
  obtain ⟨c, hc, hc₀, hc₁⟩ : ∃ c : ℝ, E.utility i (w (i, m i)) < E.utility i (c • y i) ∧
      0 < c ∧ c < 1 := by
    have h₁ : Tendsto (fun c : ℝ => c • y i) (𝓝[<] 1) (𝓝[Set.Ici 0] y i) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Tendsto (fun c : ℝ => c • y i) (𝓝 1) (𝓝 ((1 : ℝ) • y i)) :=
          (continuous_id.smul continuous_const).tendsto 1
        rw [one_smul] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with c hc
        exact smul_nonneg hc.1.le (hy i).1
    have h₂ := ((E.continuousOn_utility i _ (hy i).1).tendsto.comp h₁).eventually_const_lt hyi
    obtain ⟨c, hc, hc'⟩ := (h₂.and (Ioo_mem_nhdsLT (zero_lt_one' ℝ))).exists
    exact ⟨c, hc, hc'⟩
  have hn : (0 : ℝ) < Fintype.card N := by exact_mod_cast Fintype.card_pos
  have hd : 0 < (1 - c) / Fintype.card N := div_pos (sub_pos.2 hc₁) hn
  let g : L → ℝ := ((1 - c) / Fintype.card N) • y i
  have hng : (Fintype.card N : ℝ) • g = (1 - c) • y i := by
    rw [smul_smul, mul_div_cancel₀ _ hn.ne']
  have hg₀ : 0 ≤ g := smul_nonneg hd.le (hy i).1
  have hg : g ≠ 0 := smul_ne_zero hd.ne' hyi₀
  let x : N → L → ℝ := fun j => Function.update y i (c • y i) j + g
  have hx₀ (j : N) : 0 ≤ Function.update y i (c • y i) j := by
    rcases eq_or_ne j i with rfl | hj
    · rw [Function.update_self]
      exact smul_nonneg hc₀.le (hy j).1
    · rw [Function.update_of_ne hj]
      exact (hy j).1
  refine not_isStable_of_embedding (E := E.replicate r) (z := w)
    ⟨fun j => (j, m j), fun _ _ h => (Prod.ext_iff.1 h).1⟩ x
    (fun j => add_nonneg (hx₀ j) hg₀) ?_ (fun j => ?_) hw
  · change ∑ j, (Function.update y i (c • y i) j + g) = ∑ j, E.endowment j
    rw [sum_add_distrib, sum_update_of_mem (mem_univ i), sum_const, card_univ,
      ← Nat.cast_smul_eq_nsmul ℝ, hng, ← hsum, ← add_sum_erase univ y (mem_univ i), erase_eq]
    generalize y i = v
    module
  · change E.utility j (w (j, m j)) < E.utility j (Function.update y i (c • y i) j + g)
    have h₁ : E.utility j (w (j, m j)) ≤ E.utility j (Function.update y i (c • y i) j) := by
      rcases eq_or_ne j i with rfl | hj
      · rw [Function.update_self]
        exact hc.le
      · rw [Function.update_of_ne hj]
        exact (hy j).2
    refine h₁.trans_lt (hmono j (hx₀ j) (add_nonneg (hx₀ j) hg₀) ?_)
    exact lt_add_of_pos_right _ (hg₀.lt_of_ne hg.symm)

/-- With fewer copies, more allocations are stable. -/
theorem isStable_replicate_of_succ {z : N → L → ℝ} (hz : z ∈ E.allocations univ) {r : ℕ}
    (h : (E.replicate (r + 1)).IsStable fun i => z i.1) :
    (E.replicate r).IsStable fun i => z i.1 := by
  refine ⟨copies_mem_allocations hz, fun S hS z' hz' => ?_⟩
  by_contra! hbetter
  have : Nonempty S := hS.to_subtype
  refine not_isStable_of_embedding (E := E.replicate (r + 1)) (z := fun i => z i.1)
    (K := S) ⟨fun i => (i.1.1, i.1.2.castSucc), fun a b hab => ?_⟩ (fun i => z' i)
    (fun i => hz'.1 i) ?_ (fun i => hbetter i i.2) h
  · obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 hab
    exact Subtype.ext (Prod.ext h₁ (Fin.castSucc_injective r h₂))
  · exact (sum_coe_sort S z').trans (hz'.2.2.trans
      (sum_coe_sort S fun i => E.endowment i.1).symm)

private theorem isClosed_setOf_isStable (r : ℕ) :
    IsClosed {z | z ∈ E.allocations univ ∧ (E.replicate r).IsStable fun i => z i.1} := by
  have hA : IsClosed (E.allocations (univ : Finset N)) := (E.isCompact_allocations univ).isClosed
  have h₁ : {z | z ∈ E.allocations univ ∧ (E.replicate r).IsStable fun i => z i.1} =
      E.allocations univ ∩ ⋂ (S : Finset (N × Fin r)) (_ : S.Nonempty)
        (z' : N × Fin r → L → ℝ) (_ : z' ∈ (E.replicate r).allocations S),
          ⋃ i ∈ S, E.allocations univ ∩ {z | E.utility i.1 (z' i) ≤ E.utility i.1 (z i.1)} := by
    ext z
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
    refine and_congr_right fun hz => ⟨fun h S hS z' hz' => ?_, fun h =>
      ⟨copies_mem_allocations hz, fun S hS z' hz' => ?_⟩⟩
    · obtain ⟨i, hi, hle⟩ := h.2 S hS z' hz'
      exact ⟨i, hi, hz, hle⟩
    · obtain ⟨i, hi, -, hle⟩ := h S hS z' hz'
      exact ⟨i, hi, hle⟩
  rw [h₁]
  refine hA.inter (isClosed_iInter fun S => isClosed_iInter fun _ => isClosed_iInter fun z' =>
    isClosed_iInter fun _ => isClosed_biUnion_finset fun i _ => ?_)
  have hcont : ContinuousOn (fun z : N → L → ℝ => E.utility i.1 (z i.1)) (E.allocations univ) :=
    (E.continuousOn_utility i.1).comp (continuous_apply i.1).continuousOn fun _ hz => hz.1 i.1
  exact hcont.preimage_isClosed_of_isClosed hA isClosed_Ici

/-- **Market prices exist.** Suppose that each player owns something of each good, always likes more
goods better, and likes mixtures better. Then the economy has a competitive equilibrium. The prices
are not negative, and not all are zero.

Reference: Kannai, *The Core and Balancedness*, in: *Handbook of Game Theory* 1 (1992), §7,
page 385. -/
theorem exists_isCompetitive [Fintype L] [Nonempty N] [Nonempty L]
    (hω : ∀ i l, 0 < E.endowment i l) (hmono : ∀ i, StrictMonoOn (E.utility i) (Set.Ici 0))
    (hmix : ∀ i, LikesMixtures (E.utility i)) :
    ∃ (p : L → ℝ) (z : N → L → ℝ), 0 ≤ p ∧ p ≠ 0 ∧ E.IsCompetitive p z := by
  let C : ℕ → Set (N → L → ℝ) := fun r =>
    {z | z ∈ E.allocations univ ∧ (E.replicate (r + 1)).IsStable fun i => z i.1}
  obtain ⟨z, hz⟩ : (⋂ r, C r).Nonempty := by
    refine IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed C
      (fun r z hz => ⟨hz.1, isStable_replicate_of_succ hz.1 hz.2⟩) (fun r => ?_)
      ((E.isCompact_allocations univ).of_isClosed_subset (isClosed_setOf_isStable 1)
        fun z hz => hz.1) fun r => isClosed_setOf_isStable (r + 1)
    -- There is a stable allocation, and all copies get the same bundle.
    obtain ⟨w, hw₀, hw₁⟩ := (E.replicate (r + 1)).exists_stable_allocation
    have hw : (E.replicate (r + 1)).IsStable w := ⟨hw₀, hw₁⟩
    have heq : (fun i : N × Fin (r + 1) => w (i.1, 0)) = w := funext fun i =>
      hw.eq_of_copies hmono hmix i.1 0 i.2
    refine ⟨fun i => w (i, 0), ⟨fun i => hw₀.1 _, fun i hi => absurd (mem_univ i) hi, ?_⟩, ?_⟩
    · have h₁ := hw₀.2.2
      rw [← heq] at h₁
      simp only [replicate, Fintype.sum_prod_type_right, sum_const, card_univ,
        Fintype.card_fin] at h₁
      exact (smul_right_injective _ (Nat.succ_ne_zero r)) h₁
    · change (E.replicate (r + 1)).IsStable fun i => w (i.1, 0)
      rwa [heq]
  have hz (r : ℕ) := Set.mem_iInter.1 hz r
  obtain ⟨p, hp₀, hp₁, hp⟩ := exists_isCompetitive_of_forall_isStable hω hmono fun r =>
    isStable_replicate_of_succ (hz r).1 (hz r).2
  exact ⟨p, z, hp₀, hp₁, hp⟩

end ExchangeEconomy

end

end GameTheoryLib
