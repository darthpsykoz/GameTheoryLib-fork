module

public import GameTheoryLib.Coalitional.DirectMarket

import GameTheoryLib.MathlibExtras.Supergradient
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Markets with money and many copies of each player

Take a market in which players turn goods into money. If each good is owned by somebody, then the
market has competitive prices (`Market.competitivePayoffs_nonempty`).

Now take `r` copies of each player. In the core, all copies of a player get the same payoff
(`Market.eq_of_copies`). Competitive payoffs are in the core for every number of copies. Conversely,
only competitive payoffs stay in the core for every number of copies
(`Market.forall_mem_core_replicate_iff`). So in large markets, bargaining leads to prices. This is
the version with money of the theorem of Debreu and Scarf in
`GameTheoryLib.Coalitional.MarketPrices`.

For the proof, look at all trades of the original players, with the gains compared with the payoffs
in the core. If a mixture of trades clears the market and has a positive gain, then a coalition of
suitable numbers of copies can do better. If there is no such mixture, then separation gives prices.
-/

namespace GameTheoryLib

open Set MathlibExtras

public section

namespace Market

variable {N L : Type*} (m : Market N L)

/-- The market with `r` copies of each player. Copies own the same goods and have the same
production function. -/
@[expose]
def replicate (r : ℕ) : Market (N × Fin r) L where
  endowment i := m.endowment i.1
  endowment_nonneg i := m.endowment_nonneg i.1
  production i := m.production i.1
  continuousOn_production i := m.continuousOn_production i.1
  concaveOn_production i := m.concaveOn_production i.1

variable {m}

/-- A list of different players can share their goods. -/
theorem sum_production_le_worth {K : Type*} [Fintype K] (f : K ↪ N) {x : K → L → ℝ}
    (hx : ∀ k, 0 ≤ x k) (hsum : ∑ k, x k = ∑ k, m.endowment (f k)) :
    ∑ k, m.production (f k) (x k) ≤ m.game.worth (Finset.univ.map f) := by
  classical
  have happly (k : K) : Function.extend f x 0 (f k) = x k := f.injective.extend_apply x 0 k
  refine (m.isGreatest_worth_game _).2
    ⟨Function.extend f x 0, ⟨fun i => ?_, fun i hi => ?_, ?_⟩, ?_⟩
  · by_cases hi : ∃ k, f k = i
    · obtain ⟨k, rfl⟩ := hi
      exact happly k ▸ hx k
    · rw [Function.extend_apply' _ _ _ hi]
      exact le_rfl
  · exact Function.extend_apply' _ _ _ fun ⟨k, hk⟩ => hi (by simp [← hk])
  · simp only [Finset.sum_map, happly, hsum]
  · simp only [Finset.sum_map, happly]

variable [Fintype N]

/-- Copies do not help all players together: with `r` copies of each player, they make at most `r`
times as much. -/
theorem worth_replicate_univ_le (m : Market N L) (r : ℕ) :
    (m.replicate r).game.worth Finset.univ ≤ r * m.game.worth Finset.univ := by
  classical
  rcases r.eq_zero_or_pos with rfl | hr
  · simp [Finset.univ_eq_empty]
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  obtain ⟨x, hx, h⟩ := ((m.replicate r).isGreatest_worth_game Finset.univ).1
  -- Each original player gets the average bundle of the copies.
  let y (i : N) : L → ℝ := ∑ q : Fin r, (r : ℝ)⁻¹ • x (i, q)
  have hy : y ∈ m.allocations Finset.univ := by
    refine ⟨fun i => Finset.sum_nonneg fun q _ => smul_nonneg (by positivity) (hx.1 _),
      fun i hi => absurd (Finset.mem_univ i) hi, ?_⟩
    have h₁ : ∑ i, ∑ q, x (i, q) = (r : ℝ) • ∑ i, m.endowment i := by
      rw [← Fintype.sum_prod_type, hx.2.2, Fintype.sum_prod_type_right]
      simp [replicate, Nat.cast_smul_eq_nsmul]
    simp only [y, ← Finset.smul_sum, h₁]
    rw [smul_smul, inv_mul_cancel₀ hr'.ne', one_smul]
  have h₂ := (m.isGreatest_worth_game Finset.univ).2 ⟨y, hy, rfl⟩
  rw [← h]
  dsimp only
  rw [Fintype.sum_prod_type]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h₂ hr'.le)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have h₃ := (m.concaveOn_production i).le_map_sum (t := Finset.univ)
    (w := fun _ : Fin r => (r : ℝ)⁻¹) (p := fun q => x (i, q)) (fun _ _ => by positivity)
    (by simp [hr'.ne']) fun q _ => hx.1 (i, q)
  simp only [smul_eq_mul, ← Finset.mul_sum] at h₃
  exact (inv_mul_le_iff₀ hr').1 h₃

/-- **Copies get the same.** In the core, all copies of a player get the same payoff. -/
theorem eq_of_copies {r : ℕ} {z : N × Fin r → ℝ} (hz : z ∈ (m.replicate r).game.core) (i : N)
    (q q' : Fin r) : z (i, q) = z (i, q') := by
  classical
  -- Take one copy of each player.
  have hone (c : N → Fin r) : m.game.worth Finset.univ ≤ ∑ j, z (j, c j) := by
    let f : N ↪ N × Fin r := ⟨fun j => (j, c j), fun _ _ h => (Prod.ext_iff.1 h).1⟩
    obtain ⟨x, hx, h⟩ := (m.isGreatest_worth_game Finset.univ).1
    have h₁ := (sum_production_le_worth (m := m.replicate r) f hx.1 hx.2.2).trans (hz.2 _)
    rw [Finset.sum_map] at h₁
    exact h.symm.trans_le h₁
  have htotal : ∑ q, ∑ j, z (j, q) ≤ ∑ _q : Fin r, m.game.worth Finset.univ := by
    rw [← Fintype.sum_prod_type_right, hz.1]
    simpa using m.worth_replicate_univ_le r
  have heq (q : Fin r) : ∑ j, z (j, q) = m.game.worth Finset.univ := by
    by_contra h
    exact htotal.not_gt (Finset.sum_lt_sum (fun q _ => hone fun _ => q)
      ⟨q, Finset.mem_univ q, (hone fun _ => q).lt_of_ne' h⟩)
  have hle (q q' : Fin r) : z (i, q) ≤ z (i, q') := by
    have h₁ := hone (Function.update (fun _ => q) i q')
    rw [← heq q, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ (fun j => z (j, Function.update (fun _ => q) i q' j))
        (Finset.mem_univ i), Function.update_self] at h₁
    have h₂ : ∑ j ∈ Finset.univ.erase i, z (j, Function.update (fun _ => q) i q' j) =
        ∑ j ∈ Finset.univ.erase i, z (j, q) := Finset.sum_congr rfl fun j hj => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [h₂] at h₁
    exact le_of_add_le_add_right h₁
  exact (hle q q').antisymm (hle q' q)

variable [Fintype L]

/-- The original prices also work for the copies. -/
theorem IsCompetitive.replicate {p : L → ℝ} {x : N → L → ℝ} (h : m.IsCompetitive p x) (r : ℕ) :
    (m.replicate r).IsCompetitive p fun i => x i.1 := by
  refine ⟨⟨fun i => h.mem_allocations.1 i.1, fun i hi => absurd (Finset.mem_univ i) hi, ?_⟩,
    fun i => h.production_sub_le i.1⟩
  simp only [Market.replicate, Fintype.sum_prod_type_right, h.mem_allocations.2.2]

/-- Competitive payoffs are in the core for each number of copies. -/
theorem mem_core_replicate {z : N → ℝ} (hz : z ∈ m.competitivePayoffs) (r : ℕ) :
    (fun i : N × Fin r => z i.1) ∈ (m.replicate r).game.core := by
  obtain ⟨p, x, h, rfl⟩ := hz
  exact (m.replicate r).competitivePayoffs_subset_core ⟨p, _, h.replicate r, rfl⟩

/-- Suppose that the payoffs `z` share the worth of all players, and that no trade is better than
`z` after paying for it. Then `z` is a competitive payoff. -/
private theorem mem_competitivePayoffs_of_le {z : N → ℝ} {p : L → ℝ}
    (hz : ∑ i, z i = m.game.worth Finset.univ)
    (hp : ∀ i y, 0 ≤ y → m.production i y - z i ≤ p ⬝ᵥ (y - m.endowment i)) :
    z ∈ m.competitivePayoffs := by
  obtain ⟨x, hx, h⟩ := (m.isGreatest_worth_game Finset.univ).1
  have hpay : ∑ i, p ⬝ᵥ (x i - m.endowment i) = 0 := by
    rw [← dotProduct_sum, Finset.sum_sub_distrib, hx.2.2, sub_self, dotProduct_zero]
  have hsum : ∑ i, (m.production i (x i) - z i) = ∑ i, p ⬝ᵥ (x i - m.endowment i) := by
    rw [hpay, Finset.sum_sub_distrib, hz, ← h, sub_self]
  have heq (i : N) : m.production i (x i) - z i = p ⬝ᵥ (x i - m.endowment i) :=
    (Finset.sum_eq_sum_iff_of_le fun i _ => hp i _ (hx.1 i)).1 hsum i (Finset.mem_univ i)
  refine ⟨p, x, ⟨hx, fun i y hy => ?_⟩, funext fun i => ?_⟩
  · have h₁ := hp i y hy
    have h₂ := heq i
    rw [dotProduct_sub] at h₁ h₂
    linarith
  · rw [payoff, ← heq i, sub_sub_cancel]

omit [Fintype N] [Fintype L] in
private theorem zero_mem_interior [Finite L] {A : Set (L → ℝ)} {e : L → ℝ} (he : ∀ l, 0 < e l)
    (hA : ∀ d, 0 ≤ d + e → d ∈ A) : (0 : L → ℝ) ∈ interior A := by
  refine mem_interior.2 ⟨⋂ l, {d | 0 < d l + e l}, fun d hd => hA d fun l => ?_,
    isOpen_iInter_of_finite fun l => isOpen_lt continuous_const
      ((continuous_apply l).add continuous_const), mem_iInter.2 fun l => ?_⟩
  · exact (mem_iInter.1 hd l).le
  · simpa using he l

/-- **Competitive prices exist.** If somebody owns each good, then the market has a competitive
payoff. -/
theorem competitivePayoffs_nonempty [Nonempty N] (ha : ∀ l, 0 < ∑ i, m.endowment i l) :
    m.competitivePayoffs.Nonempty := by
  classical
  -- All changes of the total amounts of goods, with the change of the money.
  let Γ : Set ((L → ℝ) × ℝ) := {q | ∃ y : N → L → ℝ, (∀ i, 0 ≤ y i) ∧
    ∑ i, y i = q.1 + ∑ i, m.endowment i ∧
      q.2 ≤ ∑ i, m.production i (y i) - m.game.worth Finset.univ}
  have hΓ : Convex ℝ Γ := by
    rintro ⟨d, c⟩ ⟨y, hy₀, hy, hc⟩ ⟨d', c'⟩ ⟨y', hy₀', hy', hc'⟩ s t hs ht hst
    refine ⟨s • y + t • y', fun i => add_nonneg (smul_nonneg hs (hy₀ i)) (smul_nonneg ht (hy₀' i)),
      ?_, ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_add_distrib, ← Finset.smul_sum, hy, hy',
        smul_add, Prod.fst_add, Prod.smul_fst]
      conv_rhs => rw [← one_smul ℝ (∑ i, m.endowment i), ← hst, add_smul]
      abel
    · have h₁ : s * ∑ i, m.production i (y i) + t * ∑ i, m.production i (y' i) ≤
          ∑ i, m.production i ((s • y + t • y') i) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun i _ => (m.concaveOn_production i).2 (hy₀ i) (hy₀' i) hs ht hst
      have h₂ := mul_le_mul_of_nonneg_left hc hs
      have h₃ := mul_le_mul_of_nonneg_left hc' ht
      have h₄ : m.game.worth Finset.univ =
          s * m.game.worth Finset.univ + t * m.game.worth Finset.univ := by
        rw [← add_mul, hst, one_mul]
      simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      linarith
  obtain ⟨p, hp⟩ := exists_forall_le_dotProduct hΓ
    (zero_mem_interior (e := ∑ i, m.endowment i) (fun l => by simpa using ha l) fun d hd => by
      let j := Classical.arbitrary N
      exact ⟨(d, _), ⟨Pi.single j (d + ∑ i, m.endowment i),
        fun i => (Pi.single_nonneg.2 hd : 0 ≤ (Pi.single j _ : N → L → ℝ)) i, by simp, le_rfl⟩,
        rfl⟩)
    fun c ⟨y, hy₀, hy, hc⟩ => hc.trans (sub_nonpos.2 ((m.isGreatest_worth_game _).2
      ⟨y, ⟨hy₀, fun i hi => absurd (Finset.mem_univ i) hi, by simpa using hy⟩, rfl⟩))
  obtain ⟨x, hx, h⟩ := (m.isGreatest_worth_game Finset.univ).1
  refine ⟨_, p, x, ⟨hx, fun i y hy => ?_⟩, rfl⟩
  -- Only player `i` changes the bundle.
  have h₁ := hp (y - x i, m.production i y - m.production i (x i))
    ⟨Function.update x i y, fun j => ?_, ?_, ?_⟩
  · simp only [dotProduct_sub] at h₁
    linarith
  · by_cases hj : j = i
    · subst hj
      simpa using hy
    · simpa [hj] using hx.1 j
  · rw [Finset.sum_update_of_mem (Finset.mem_univ i), ← hx.2.2,
      ← Finset.add_sum_erase _ x (Finset.mem_univ i), Finset.sdiff_singleton_eq_erase,
      ← add_assoc, sub_add_cancel]
  · rw [← h]
    dsimp only
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ (fun j => m.production j (x j)) (Finset.mem_univ i),
      Function.update_self, Finset.sum_congr rfl fun j hj => by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]]
    exact le_of_eq (by ring)

omit [Fintype L] in
/-- The main step. If the payoffs `z` are in the core for every number of copies, then no mixture
of trades that clears the market has a positive gain. -/
private theorem mixture_nonpos {z : N → ℝ}
    (hz : ∀ r, (fun i : N × Fin r => z i.1) ∈ (m.replicate r).game.core)
    {J : Type*} [Fintype J] {w : J → ℝ} (hw : ∀ j, 0 ≤ w j) (τ : J → N) {y : J → L → ℝ}
    (hy : ∀ j, 0 ≤ y j) (hsum : ∑ j, w j • (y j - m.endowment (τ j)) = 0) :
    ∑ j, w j * (m.production (τ j) (y j) - z (τ j)) ≤ 0 := by
  classical
  set c := ∑ j, w j * (m.production (τ j) (y j) - z (τ j)) with hc
  let C := ∑ j, |m.production (τ j) (m.endowment (τ j)) - z (τ j)|
  -- Take about `k * w j` copies for the trade `j`. They mix it with their own goods.
  have hk (k : ℕ) : k * c ≤ C := by
    let n (j : J) : ℕ := ⌈k * w j⌉₊
    have hkw (j : J) : 0 ≤ k * w j := mul_nonneg k.cast_nonneg (hw j)
    have hn (j : J) : k * w j ≤ n j := Nat.le_ceil _
    have hn' (j : J) : n j - k * w j ≤ 1 := by
      linarith [Nat.ceil_lt_add_one (hkw j)]
    let s (j : J) : ℝ := k * w j / n j
    have hs₀ (j : J) : 0 ≤ s j := div_nonneg (hkw j) (n j).cast_nonneg
    have hs₁ (j : J) : s j ≤ 1 := div_le_one_of_le₀ (hn j) (n j).cast_nonneg
    have hns (j : J) : n j * s j = k * w j := by
      by_cases h : (n j : ℝ) = 0
      · have := hn j
        rw [h, zero_mul]
        exact (le_antisymm (this.trans_eq h) (hkw j)).symm
      · exact mul_div_cancel₀ _ h
    let x (j : J) : L → ℝ := s j • y j + (1 - s j) • m.endowment (τ j)
    have hx (j : J) : 0 ≤ x j := add_nonneg (smul_nonneg (hs₀ j) (hy j))
      (smul_nonneg (sub_nonneg.2 (hs₁ j)) (m.endowment_nonneg _))
    let M := Σ j, Fin (n j)
    let f : M ↪ N × Fin (Fintype.card M) :=
      ⟨fun a => (τ a.1, Fintype.equivFin M a), fun _ _ h =>
        (Fintype.equivFin M).injective (Prod.ext_iff.1 h).2⟩
    have hclear : ∑ a : M, x a.1 = ∑ a : M, m.endowment (τ a.1) := by
      rw [← sub_eq_zero, ← Finset.sum_sub_distrib, Fintype.sum_sigma]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      have h₁ (j : J) : n j • (x j - m.endowment (τ j)) =
          (k : ℝ) • w j • (y j - m.endowment (τ j)) := by
        have h₂ : x j - m.endowment (τ j) = s j • (y j - m.endowment (τ j)) := by
          simp only [x, smul_sub, sub_smul, one_smul]
          abel
        rw [h₂, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, smul_smul, hns]
      simp only [h₁, ← Finset.smul_sum, hsum, smul_zero]
    have h₁ := (sum_production_le_worth (m := m.replicate _) f (x := fun a => x a.1)
      (fun a => hx _) hclear).trans ((hz _).2 _)
    rw [Finset.sum_map, Fintype.sum_sigma, Fintype.sum_sigma] at h₁
    change ∑ j, ∑ _q : Fin (n j), m.production (τ j) (x j) ≤ ∑ j, ∑ _q : Fin (n j), z (τ j) at h₁
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h₁
    have h₂ (j : J) : k * (w j * (m.production (τ j) (y j) - z (τ j))) -
        |m.production (τ j) (m.endowment (τ j)) - z (τ j)| ≤
          n j * m.production (τ j) (x j) - n j * z (τ j) := by
      have h₃ := mul_le_mul_of_nonneg_left ((m.concaveOn_production (τ j)).2 (hy j)
        (m.endowment_nonneg (τ j)) (hs₀ j) (sub_nonneg.2 (hs₁ j)) (add_sub_cancel _ _))
        (n j).cast_nonneg (α := ℝ)
      simp only [smul_eq_mul] at h₃
      set u := m.production (τ j) (m.endowment (τ j))
      have h₄ : (n j : ℝ) * (s j * m.production (τ j) (y j) + (1 - s j) * u) =
          k * w j * m.production (τ j) (y j) + (n j - k * w j) * u := by
        rw [← hns]
        ring
      rw [h₄] at h₃
      have h₅ : -|u - z (τ j)| ≤ (n j - k * w j) * (u - z (τ j)) := by
        refine (neg_le_neg ?_).trans (neg_abs_le _)
        rw [abs_mul, abs_of_nonneg (sub_nonneg.2 (hn j))]
        exact mul_le_of_le_one_left (abs_nonneg _) (hn' j)
      linarith
    have h₃ := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => h₂ j
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at h₃
    linarith
  by_contra! h
  obtain ⟨k, hk'⟩ := exists_nat_gt (C / c)
  exact (hk k).not_gt ((div_lt_iff₀ h).1 hk')

/-- **Only prices survive.** Let somebody own each good. If payoffs are in the core for every number
of copies, then they are competitive payoffs. -/
theorem mem_competitivePayoffs_of_forall_mem_core [Nonempty N]
    (ha : ∀ l, 0 < ∑ i, m.endowment i l) {z : N → ℝ}
    (hz : ∀ r, (fun i : N × Fin r => z i.1) ∈ (m.replicate r).game.core) :
    z ∈ m.competitivePayoffs := by
  classical
  let Γ : Set ((L → ℝ) × ℝ) := {q | ∃ i, 0 ≤ q.1 + m.endowment i ∧
    q.2 = m.production i (q.1 + m.endowment i) - z i}
  have hcard : (0 : ℝ) < Fintype.card N := by exact_mod_cast Fintype.card_pos
  obtain ⟨p, hp⟩ := exists_forall_le_dotProduct (convex_convexHull ℝ Γ)
    (zero_mem_interior (e := (Fintype.card N : ℝ)⁻¹ • ∑ i, m.endowment i)
      (fun l => by simpa using mul_pos (inv_pos.2 hcard) (ha l)) fun d hd => by
      -- Everybody gets the same bundle.
      let e := (Fintype.card N : ℝ)⁻¹ • ∑ i, m.endowment i
      refine ⟨∑ i, (Fintype.card N : ℝ)⁻¹ • (d + e - m.endowment i,
        m.production i (d + e - m.endowment i + m.endowment i) - z i),
        (convex_convexHull ℝ Γ).sum_mem (fun _ _ => by positivity) (by simp [hcard.ne'])
          fun i _ => subset_convexHull ℝ Γ ⟨i, by simpa using hd, rfl⟩, ?_⟩
      rw [Prod.fst_sum]
      simp only [Prod.smul_fst, ← Finset.smul_sum, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, smul_sub]
      rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hcard.ne', one_smul]
      exact add_sub_cancel_right _ _)
    fun c hc => by
      obtain ⟨J, _, w, v, hw₀, -, hv, hzero⟩ := mem_convexHull_iff_exists_fintype.1 hc
      choose τ hτ₀ hτ using hv
      have h₁ := congrArg Prod.fst hzero
      have h₂ := congrArg Prod.snd hzero
      simp only [Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, hτ] at h₁ h₂
      rw [← h₂]
      exact mixture_nonpos hz hw₀ τ hτ₀ (by simpa using h₁)
  have hz₁ : ∑ i, z i = m.game.worth Finset.univ := by
    refine le_antisymm ?_ ?_
    · have h₁ := (hz 1).1.trans_le (m.worth_replicate_univ_le 1)
      simpa [Fintype.sum_prod_type] using h₁
    · obtain ⟨x, hx, h⟩ := (m.isGreatest_worth_game Finset.univ).1
      let f : N ↪ N × Fin 1 := ⟨fun j => (j, 0), fun _ _ h => (Prod.ext_iff.1 h).1⟩
      have h₁ := (sum_production_le_worth (m := m.replicate 1) f hx.1 hx.2.2).trans ((hz 1).2 _)
      rw [Finset.sum_map] at h₁
      exact h.symm.trans_le h₁
  refine mem_competitivePayoffs_of_le (p := p) hz₁ fun i y hy => ?_
  have h₁ := hp (y - m.endowment i, m.production i y - z i)
    (subset_convexHull ℝ Γ ⟨i, by simpa using hy, by simp⟩)
  exact h₁

/-- **The theorem of Debreu and Scarf with money.** Let somebody own each good. Payoffs are in the
core for every number of copies if and only if they are competitive payoffs. -/
theorem forall_mem_core_replicate_iff [Nonempty N] (ha : ∀ l, 0 < ∑ i, m.endowment i l)
    {z : N → ℝ} : (∀ r, (fun i : N × Fin r => z i.1) ∈ (m.replicate r).game.core) ↔
      z ∈ m.competitivePayoffs :=
  ⟨mem_competitivePayoffs_of_forall_mem_core ha, mem_core_replicate⟩

end Market

end

end GameTheoryLib
