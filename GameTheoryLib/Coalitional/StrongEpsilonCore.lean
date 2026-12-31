module

public import GameTheoryLib.Coalitional.LargeMarket
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function

import GameTheoryLib.MathlibExtras.Supergradient
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Large markets with smooth utilities

In a large market, the weak `ε`-core is not empty: it costs a little for each member to join a
coalition (`LargeMarket.exists_mem_weakEpsilonCore`). Now the cost `ε` is for the whole coalition,
for any number of members. Then more is needed: the utilities must be smooth.

Suppose that there are *average market prices*: each player has a best bundle for these prices, and
the market clears if some players of a type take one best bundle and some take another one. The
utilities do not need to be concave. For `k` players of each type, these numbers of players may not
be integers. So we round them, and scale the bundles up or down a little. If the utilities are
differentiable along the rays from zero, then the total loss goes to zero for large `k`, although
the number of players grows. The market prices give payoffs that no coalition can improve, and all
players together lose at most `ε` (`IsAverageEquilibrium.exists_mem_epsilonCore`).

If all players have the same utility, then such prices exist if the utility has a concave cover
(`exists_mem_epsilonCore_of_concaveOn`). This is a theorem of Shapley and Shubik.
-/

namespace GameTheoryLib

public section

open Finset Filter Topology Asymptotics

/-- Let no coalition be worth more than the sum of its payoffs `x`, and let the payoffs together be
at most `ε` more than all players have. If all players together are worth at least as much as
separately, then we can lower the payoffs to a member of the `ε`-core. Each player loses the same
part `d` of the gain. So each player still gets at least the own worth. -/
theorem CoalitionalGame.exists_mem_epsilonCore {N : Type*} [Fintype N] {G : CoalitionalGame N ℝ}
    {x : N → ℝ} {ε : ℝ} (hx : ∀ S, G.worth S ≤ ∑ i ∈ S, x i)
    (hε : ∑ i, x i ≤ G.worth univ + ε) (hG : ∑ i, G.worth {i} ≤ G.worth univ) :
    ∃ d ∈ Set.Icc (0 : ℝ) 1, (fun i => x i - d * (x i - G.worth {i})) ∈ G.epsilonCore ε := by
  have hi (i : N) : 0 ≤ x i - G.worth {i} := by simpa using hx {i}
  let g := ∑ i, (x i - G.worth {i})
  have hg : g = ∑ i, x i - ∑ i, G.worth {i} := sum_sub_distrib ..
  have hloss := hx univ
  -- The loss of all players together.
  obtain ⟨d, hd, hdg⟩ : ∃ d ∈ Set.Icc (0 : ℝ) 1, d * g = ∑ i, x i - G.worth univ := by
    rcases (sum_nonneg fun i _ => hi i : 0 ≤ g).eq_or_lt with h | h
    · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by linarith⟩
    · exact ⟨(∑ i, x i - G.worth univ) / g, ⟨div_nonneg (by linarith) h.le,
        (div_le_one h).2 (by linarith)⟩, div_mul_cancel₀ _ h.ne'⟩
  refine ⟨d, hd, ?_, fun S _ _ => ?_⟩
  · rw [sum_sub_distrib, ← mul_sum]
    change _ - d * g = _
    linarith
  · rw [sum_sub_distrib, ← mul_sum]
    have h₁ : ∑ i ∈ S, (x i - G.worth {i}) ≤ g :=
      sum_le_sum_of_subset_of_nonneg (subset_univ S) fun i _ _ => hi i
    have h₂ := mul_le_mul_of_nonneg_left h₁ hd.1
    linarith [hx S]

namespace LargeMarket

/-- A player alone can only keep the own goods. -/
theorem worth_single {K L : Type*} [Fintype K] [DecidableEq K] (m : LargeMarket K L) (t : K) :
    m.technology.worth (Pi.single t 1) = m.utility t (m.endowment t) := by
  have h₁ : m.technology.worth (Pi.single t 1) = m.groupWorth fun _ : Unit => t := by
    rw [groupWorth_eq]
    congr 1
    funext s
    by_cases h : t = s
    · subst h; simp
    · simp [h, Ne.symm h]
  have h₂ : {x : Unit → L → ℝ | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = ∑ _i : Unit, m.endowment t} =
      {fun _ => m.endowment t} := by
    ext x
    simp only [univ_unique, sum_singleton, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    refine ⟨fun h => funext fun _ => h.2, ?_⟩
    rintro rfl
    exact ⟨fun _ => m.endowment_nonneg t, rfl⟩
  rw [h₁, groupWorth, h₂, Set.image_singleton, csSup_singleton]
  simp

variable {K L : Type*} [Fintype K] [Fintype L] {m : LargeMarket K L}

/-- **Average market prices.** For the prices `p`, a player of type `t` can get at most the utility
`c t` after paying for the bundle. A part `w t j` of the players of type `t` takes the bundle
`y t j`, which is a best bundle. Then the market clears. Only bundles of goods that somebody owns
are compared. With one bundle for each type, these are the prices of a competitive equilibrium. -/
structure IsAverageEquilibrium (m : LargeMarket K L) {J : Type*} [Fintype J] (p : L → ℝ)
    (c : K → ℝ) (w : K → J → ℝ) (y : K → J → L → ℝ) : Prop where
  /-- The parts are not negative. -/
  weight_nonneg : ∀ t j, 0 ≤ w t j
  /-- All players of a type take some bundle. -/
  sum_weight : ∀ t, ∑ j, w t j = 1
  /-- The amounts of goods are not negative. -/
  bundle_nonneg : ∀ t j, 0 ≤ y t j
  /-- The market clears. -/
  sum_bundle : ∑ t, ∑ j, w t j • y t j = ∑ t, m.endowment t
  /-- No bundle is better than `c t` after paying for it. -/
  utility_le : ∀ t x, 0 ≤ x → (∀ l, ∑ s, m.endowment s l = 0 → x l = 0) →
    m.utility t x ≤ c t + p ⬝ᵥ x
  /-- The bundles that are taken are best bundles. -/
  utility_eq : ∀ t j, 0 < w t j → m.utility t (y t j) = c t + p ⬝ᵥ y t j

/-- We can round the parts `w j` of `k` players to numbers of players, so that they still add up
to `k`. Nobody gets a part that is zero. -/
private theorem exists_round {J : Type*} [Fintype J] {w : J → ℝ} (hw : ∀ j, 0 ≤ w j)
    (hw₁ : ∑ j, w j = 1) (k : ℕ) : ∃ n : J → ℕ, ∑ j, n j = k ∧
      (∀ j, |k * w j - n j| ≤ Fintype.card J) ∧ ∀ j, w j = 0 → n j = 0 := by
  classical
  obtain ⟨j₀, -, hj₀⟩ : ∃ j ∈ univ, 0 < w j := exists_lt_of_sum_lt (by simp [hw₁])
  have hfloor (j : J) := Nat.floor_le (mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (hw j))
  have hfloor' (j : J) := Nat.lt_floor_add_one (k * w j)
  have hsum : ∑ j, k * w j = k := by rw [← mul_sum, hw₁, mul_one]
  have hle : ∑ j, ⌊k * w j⌋₊ ≤ k := by
    have := sum_le_sum fun j (_ : j ∈ univ) => hfloor j
    rw [hsum] at this
    exact_mod_cast this
  -- One type of bundle gets all the players that are left.
  let r := k - ∑ j, ⌊k * w j⌋₊
  have hr : (r : ℝ) = k - ∑ j, (⌊k * w j⌋₊ : ℝ) := by
    rw [Nat.cast_sub hle, Nat.cast_sum]
  have hr' : (r : ℝ) ≤ Fintype.card J := by
    have := sum_le_sum fun j (_ : j ∈ univ) => (hfloor' j).le
    rw [hsum, sum_add_distrib] at this
    simp only [sum_const, card_univ, nsmul_eq_mul, mul_one] at this
    linarith
  have hcard : (1 : ℝ) ≤ Fintype.card J := by
    exact_mod_cast Fintype.card_pos_iff.2 ⟨j₀⟩
  refine ⟨fun j => ⌊k * w j⌋₊ + if j = j₀ then r else 0, ?_, fun j => ?_, fun j hj => ?_⟩
  · rw [sum_add_distrib, sum_ite_eq' univ j₀]
    simp only [mem_univ, ite_true]
    omega
  · have h₁ := hfloor j
    have h₂ := hfloor' j
    rw [abs_le]
    dsimp only
    split_ifs
    · push_cast
      constructor <;> linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
    · push_cast
      constructor <;> linarith
  · have : j ≠ j₀ := by rintro rfl; exact hj₀.ne' hj
    simp [hj, this]

/-- If `φ` and its derivative are zero at one, then `n k` times `φ` at `k * w / n k` goes to zero,
where `n k` is close to `k * w`. -/
private theorem tendsto_mul_scale {φ : ℝ → ℝ} (hφ : HasDerivAt φ 0 1) (hφ₁ : φ 1 = 0) {w B : ℝ}
    (hw : 0 < w) {n : ℕ → ℕ} (hn : ∀ k : ℕ, |k * w - n k| ≤ B) :
    Tendsto (fun k => n k * φ (k * w / n k)) atTop (𝓝 0) := by
  have hntop : Tendsto (fun k => (n k : ℝ)) atTop atTop := by
    refine tendsto_atTop_mono (fun k => ?_) (tendsto_atTop_add_const_right _ (-B)
      ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const hw))
    linarith [(abs_le.1 (hn k)).2]
  have hpos : ∀ᶠ k in atTop, (0 : ℝ) < n k := hntop.eventually_gt_atTop 0
  have hs : Tendsto (fun k : ℕ => k * w / n k) atTop (𝓝 1) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
      (hntop.const_div_atTop B)
    filter_upwards [hpos] with k hk
    rw [Real.norm_eq_abs, div_sub_one hk.ne', abs_div, abs_of_pos hk]
    exact div_le_div_of_nonneg_right (hn k) hk.le
  have h₁ : (fun k : ℕ => φ (k * w / n k)) =o[atTop] fun k : ℕ => k * w / n k - 1 := by
    have := (hasDerivAt_iff_isLittleO.1 hφ).comp_tendsto hs
    simpa [Function.comp_def, hφ₁] using this
  have h₂ := (isBigO_refl (fun k => (n k : ℝ)) atTop).mul_isLittleO h₁
  have h₃ : (fun k : ℕ => (n k : ℝ) * (k * w / n k - 1)) =O[atTop] fun _ => (1 : ℝ) := by
    refine IsBigO.of_bound B ?_
    filter_upwards [hpos] with k hk
    rw [mul_sub, mul_div_cancel₀ _ hk.ne', mul_one, norm_one, mul_one]
    exact hn k
  exact (isLittleO_one_iff ℝ).1 (h₂.trans_isBigO h₃)

namespace IsAverageEquilibrium

variable {J : Type*} [Fintype J] {p : L → ℝ} {c : K → ℝ} {w : K → J → ℝ} {y : K → J → L → ℝ}

private theorem sum_utility_le (h : m.IsAverageEquilibrium p c w y) {ι : Type*} [Fintype ι]
    {τ : ι → K} {x : ι → L → ℝ} (hx₀ : ∀ i, 0 ≤ x i)
    (hx : ∑ i, x i = ∑ i, m.endowment (τ i)) :
    ∑ i, m.utility (τ i) (x i) ≤ ∑ i, (c (τ i) + p ⬝ᵥ m.endowment (τ i)) := by
  refine (sum_le_sum fun i _ => h.utility_le _ _ (hx₀ i) fun l hl => ?_).trans_eq ?_
  · -- Nobody owns this good, so nobody gets it.
    have h₁ (t : K) : m.endowment t l = 0 :=
      (sum_eq_zero_iff_of_nonneg fun s _ => m.endowment_nonneg s l).1 hl t (mem_univ t)
    have h₂ := congrFun hx l
    simp only [Finset.sum_apply, h₁, sum_const_zero] at h₂
    exact (sum_eq_zero_iff_of_nonneg fun i _ => hx₀ i l).1 h₂ i (mem_univ i)
  · rw [sum_add_distrib, sum_add_distrib, ← dotProduct_sum, ← dotProduct_sum, hx]

/-- No group is worth more than the sum of the payoffs for the average market prices. A player of
type `t` gets the best utility after trading, and the price of the own goods. -/
theorem groupWorth_le (h : m.IsAverageEquilibrium p c w y) {ι : Type*} [Fintype ι] (τ : ι → K) :
    m.groupWorth τ ≤ ∑ i, (c (τ i) + p ⬝ᵥ m.endowment (τ i)) := by
  refine csSup_le ⟨_, fun i => m.endowment (τ i), ⟨fun _ => m.endowment_nonneg _, rfl⟩, rfl⟩ ?_
  rintro _ ⟨x, ⟨hx₀, hx⟩, rfl⟩
  exact h.sum_utility_le hx₀ hx

private theorem le_groupWorth (h : m.IsAverageEquilibrium p c w y) {ι : Type*} [Fintype ι]
    {τ : ι → K} {x : ι → L → ℝ} (hx₀ : ∀ i, 0 ≤ x i)
    (hx : ∑ i, x i = ∑ i, m.endowment (τ i)) :
    ∑ i, m.utility (τ i) (x i) ≤ m.groupWorth τ := by
  refine le_csSup ⟨∑ i, (c (τ i) + p ⬝ᵥ m.endowment (τ i)), ?_⟩ ⟨x, ⟨hx₀, hx⟩, rfl⟩
  rintro _ ⟨z, ⟨hz₀, hz⟩, rfl⟩
  exact h.sum_utility_le hz₀ hz

/-- A good that nobody owns is in no bundle that is taken. -/
private theorem bundle_eq_zero (h : m.IsAverageEquilibrium p c w y) {t : K} {j : J}
    (hj : 0 < w t j) {l : L} (hl : ∑ s, m.endowment s l = 0) : y t j l = 0 := by
  have h₁ := congrFun h.sum_bundle l
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hl] at h₁
  have h₂ (s : K) (i : J) : 0 ≤ w s i * y s i l :=
    mul_nonneg (h.weight_nonneg s i) (h.bundle_nonneg s i l)
  have h₃ := (sum_eq_zero_iff_of_nonneg fun s _ => sum_nonneg fun i _ => h₂ s i).1 h₁ t (mem_univ t)
  have h₄ := (sum_eq_zero_iff_of_nonneg fun i _ => h₂ t i).1 h₃ j (mem_univ j)
  exact (mul_eq_zero.1 h₄).resolve_left hj.ne'

/-- **Only little is missing.** For `k` players of each type, all players together lose less than
`ε`, if they get the payoffs for the average market prices and `k` is large. -/
theorem eventually_le_worth (h : m.IsAverageEquilibrium p c w y)
    (hd : ∀ t j, 0 < w t j → DifferentiableAt ℝ (fun s : ℝ => m.utility t (s • y t j)) 1) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ k : ℕ in atTop,
      k * ∑ t, (c t + p ⬝ᵥ m.endowment t) ≤ m.technology.worth (fun _ => k) + ε := by
  classical
  choose n hnk hn hn₀ using fun t => exists_round (h.weight_nonneg t) (h.sum_weight t)
  -- The loss of a player who takes `s` times the bundle.
  let φ (t : K) (j : J) (s : ℝ) : ℝ := c t + s * p ⬝ᵥ y t j - m.utility t (s • y t j)
  have hφ₁ (t : K) (j : J) (hj : 0 < w t j) : φ t j 1 = 0 := by
    simp only [φ, one_smul, one_mul, h.utility_eq t j hj, sub_self]
  have hφ₀ (t : K) (j : J) (hj : 0 < w t j) (s : ℝ) (hs : 0 ≤ s) : 0 ≤ φ t j s := by
    have := h.utility_le t (s • y t j) (smul_nonneg hs (h.bundle_nonneg t j)) fun l hl => by
      rw [Pi.smul_apply, h.bundle_eq_zero hj hl, smul_zero]
    rw [dotProduct_smul, smul_eq_mul] at this
    exact sub_nonneg.2 this
  have hφ (t : K) (j : J) (hj : 0 < w t j) : HasDerivAt (φ t j) 0 1 := by
    have h₁ : DifferentiableAt ℝ (φ t j) 1 :=
      ((differentiableAt_id.mul_const _).const_add _).sub (hd t j hj)
    have h₂ : IsLocalMin (φ t j) 1 := by
      filter_upwards [lt_mem_nhds (zero_lt_one (α := ℝ))] with s hs
      rw [hφ₁ t j hj]
      exact hφ₀ t j hj s hs.le
    simpa [h₂.deriv_eq_zero] using h₁.hasDerivAt
  have hlim : Tendsto (fun k : ℕ => ∑ t, ∑ j, n t k j * φ t j (k * w t j / n t k j)) atTop
      (𝓝 0) := by
    rw [show (0 : ℝ) = ∑ _t : K, ∑ _j : J, 0 by simp]
    refine tendsto_finsetSum _ fun t _ => tendsto_finsetSum _ fun j _ => ?_
    rcases (h.weight_nonneg t j).eq_or_lt with hj | hj
    · simp [hn₀ t _ j hj.symm]
    · exact tendsto_mul_scale (hφ t j hj) (hφ₁ t j hj) hj fun k => hn t k j
  have hpos : ∀ᶠ k : ℕ in atTop, ∀ t j, 0 < w t j → 0 < n t k j := by
    refine eventually_all.2 fun t => eventually_all.2 fun j => ?_
    rcases (h.weight_nonneg t j).eq_or_lt with hj | hj
    · exact Eventually.of_forall fun _ h => absurd h hj.not_lt
    · filter_upwards [((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const
        hj).eventually_gt_atTop (Fintype.card J : ℝ)] with k hk _
      have := (abs_le.1 (hn t k j)).2
      exact_mod_cast (by linarith : (0 : ℝ) < n t k j)
  filter_upwards [hlim.eventually_lt_const hε, hpos] with k hk hkpos
  have hscale (t : K) (j : J) : (n t k j : ℝ) * (k * w t j / n t k j) = k * w t j := by
    rcases (h.weight_nonneg t j).eq_or_lt with hj | hj
    · simp [← hj]
    · have : (n t k j : ℝ) ≠ 0 := by exact_mod_cast (hkpos t j hj).ne'
      field_simp
  -- `n t k j` players of type `t` take the bundle `y t j`, scaled a little.
  let τ : (Σ t, Σ j, Fin (n t k j)) → K := Sigma.fst
  let x : (Σ t, Σ j, Fin (n t k j)) → L → ℝ := fun i =>
    (k * w i.1 i.2.1 / n i.1 k i.2.1 : ℝ) • y i.1 i.2.1
  have hτ (t : K) : #{i | τ i = t} = k := by
    rw [← Fintype.card_subtype, Fintype.card_congr (Equiv.sigmaSubtype t), Fintype.card_sigma]
    simpa using hnk t k
  have hsumx : ∑ i, x i = ∑ i, m.endowment (τ i) := by
    simp only [x, τ, Fintype.sum_sigma, sum_const, card_univ, Fintype.card_fin,
      Fintype.card_sigma, hnk, ← smul_sum, ← h.sum_bundle]
    rw [smul_sum]
    refine sum_congr rfl fun t _ => ?_
    rw [smul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [← Nat.cast_smul_eq_nsmul ℝ, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, smul_smul, hscale]
  have hworth := h.le_groupWorth (τ := τ) (x := x)
    (fun i => smul_nonneg (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (h.weight_nonneg _ _))
      (Nat.cast_nonneg _)) (h.bundle_nonneg _ _)) hsumx
  rw [groupWorth_eq] at hworth
  simp only [hτ] at hworth
  have hutility : ∑ i, m.utility (τ i) (x i) = k * ∑ t, (c t + p ⬝ᵥ m.endowment t) -
      ∑ t, ∑ j, n t k j * φ t j (k * w t j / n t k j) := by
    have h₁ (t : K) (j : J) : (n t k j : ℝ) * φ t j (k * w t j / n t k j) =
        n t k j * c t + k * (w t j * p ⬝ᵥ y t j) -
          n t k j * m.utility t ((k * w t j / n t k j : ℝ) • y t j) := by
      simp only [φ]
      linear_combination (p ⬝ᵥ y t j) * hscale t j
    have h₂ : ∑ t, ∑ j, w t j * p ⬝ᵥ y t j = ∑ t, p ⬝ᵥ m.endowment t := by
      rw [← dotProduct_sum, ← h.sum_bundle, dotProduct_sum]
      simp only [dotProduct_sum, dotProduct_smul, smul_eq_mul]
    have h₃ (t : K) : ∑ j, (n t k j : ℝ) = k := by exact_mod_cast hnk t k
    simp only [h₁, sum_sub_distrib, sum_add_distrib, ← sum_mul, h₃, ← mul_sum, h₂]
    simp only [x, τ, Fintype.sum_sigma, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  linarith

/-- No coalition is worth more than the sum of its payoffs for the average market prices. -/
private theorem worth_replica_le [DecidableEq K] (h : m.IsAverageEquilibrium p c w y) {k : ℕ}
    (S : Finset (K × Fin k)) :
    (m.technology.replica k).worth S ≤ ∑ i ∈ S, (c i.1 + p ⬝ᵥ m.endowment i.1) := by
  rw [worth_replica]
  exact (h.groupWorth_le _).trans_eq
    (sum_coe_sort S fun i : K × Fin k => c i.1 + p ⬝ᵥ m.endowment i.1)

/-- **Market prices give a core allocation.** If all players of a type take the same bundle, then
the payoffs for the market prices are in the core, for any number of players of each type. The
utilities do not need to be smooth or concave.

Reference: Kannai, *The Core and Balancedness*, in: *Handbook of Game Theory* 1 (1992), ch. 12,
equations (7.7) and (7.8). -/
theorem mem_core [DecidableEq K] [Unique J] (h : m.IsAverageEquilibrium p c w y) (k : ℕ) :
    (fun i : K × Fin k => c i.1 + p ⬝ᵥ m.endowment i.1) ∈ (m.technology.replica k).core := by
  have hw (t : K) : w t default = 1 := by simpa using h.sum_weight t
  have hy : ∑ t, y t default = ∑ t, m.endowment t := by simpa [hw] using h.sum_bundle
  have hsum : ∑ i : K × Fin k, y i.1 default = ∑ i : K × Fin k, m.endowment i.1 := by
    simp only [Fintype.sum_prod_type, sum_const, ← smul_sum, hy]
  refine ⟨le_antisymm ?_ (h.worth_replica_le univ), h.worth_replica_le⟩
  have h₁ := h.le_groupWorth (τ := Prod.fst) (fun i => h.bundle_nonneg i.1 default) hsum
  have h₂ : m.groupWorth (Prod.fst : K × Fin k → K) = (m.technology.replica k).worth univ := by
    rw [groupWorth_eq]
    rfl
  rw [← h₂]
  refine le_trans (le_of_eq ?_) h₁
  simp only [fun t => h.utility_eq t default (by rw [hw]; exact one_pos)]
  rw [sum_add_distrib, sum_add_distrib, ← dotProduct_sum, ← dotProduct_sum, hsum]

/-- **Large markets with smooth utilities.** Suppose that there are average market prices, and the
utilities are differentiable along the rays through the bundles that are taken. Then for each
`ε > 0` and all large `k`, the market with `k` players of each type has an element of the `ε`-core.
Here, `ε` is for a whole coalition, for any number of members. Players of the same type get the
same. Each player gets at least the own worth, and at most the payoff for the market prices. All
players together get at most `ε` less than for the market prices. -/
theorem exists_mem_epsilonCore [DecidableEq K] (h : m.IsAverageEquilibrium p c w y)
    (hd : ∀ t j, 0 < w t j → DifferentiableAt ℝ (fun s : ℝ => m.utility t (s • y t j)) 1) :
    ∀ ε > 0, ∀ᶠ k : ℕ in atTop, ∃ x : K → ℝ,
      (∀ t, m.utility t (m.endowment t) ≤ x t ∧ x t ≤ c t + p ⬝ᵥ m.endowment t) ∧
      k * ∑ t, (c t + p ⬝ᵥ m.endowment t - x t) ≤ ε ∧
      (fun i : K × Fin k => x i.1) ∈ (m.technology.replica k).epsilonCore ε := by
  intro ε hε
  filter_upwards [h.eventually_le_worth hd hε] with k hk
  have hsingle (i : K × Fin k) :
      (m.technology.replica k).worth {i} = m.utility i.1 (m.endowment i.1) := by
    rw [← worth_single]
    change m.technology.worth _ = _
    congr 1
    funext t
    by_cases ht : i.1 = t
    · subst ht; simp [filter_singleton]
    · simp [ht, Ne.symm ht]
  have hown : ∑ i, (m.technology.replica k).worth {i} ≤ (m.technology.replica k).worth univ := by
    have h₁ := h.le_groupWorth (τ := (Prod.fst : K × Fin k → K))
      (fun i => m.endowment_nonneg i.1) rfl
    rw [groupWorth_eq] at h₁
    simp only [hsingle]
    exact h₁
  have hsum (f : K → ℝ) : ∑ i : K × Fin k, f i.1 = k * ∑ t, f t := by
    simp only [Fintype.sum_prod_type, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_sum]
  obtain ⟨d, hd, hcore⟩ := CoalitionalGame.exists_mem_epsilonCore (ε := ε) h.worth_replica_le
    (by rw [hsum fun t => c t + p ⬝ᵥ m.endowment t, Technology.worth_replica_univ]; exact hk) hown
  simp only [hsingle] at hcore
  have hgain (t : K) : 0 ≤ c t + p ⬝ᵥ m.endowment t - m.utility t (m.endowment t) := by
    refine sub_nonneg.2 (h.utility_le t _ (m.endowment_nonneg t) fun l hl => ?_)
    exact (sum_eq_zero_iff_of_nonneg fun s _ => m.endowment_nonneg s l).1 hl t (mem_univ t)
  refine ⟨fun t => c t + p ⬝ᵥ m.endowment t -
    d * (c t + p ⬝ᵥ m.endowment t - m.utility t (m.endowment t)), fun t => ⟨?_, ?_⟩, ?_, hcore⟩
  · linarith [mul_le_of_le_one_left (hgain t) hd.2]
  · linarith [mul_nonneg hd.1 (hgain t)]
  · have h₁ := hcore.1
    rw [hsum fun t => c t + p ⬝ᵥ m.endowment t -
      d * (c t + p ⬝ᵥ m.endowment t - m.utility t (m.endowment t)),
      Technology.worth_replica_univ] at h₁
    rw [sum_sub_distrib, mul_sub, h₁]
    linarith

end IsAverageEquilibrium

omit [Fintype L] in
/-- **The theorem of Shapley and Shubik.** Let all players have the same utility `u`, and let `C` be
a concave function with `u ≤ C`. Suppose that `C` is a weighted mean of values of `u` at the average
of the goods, and that `u` is differentiable along the rays through these bundles. Then for each
`ε > 0` and all large `k`, the market with `k` players of each type has an element of the `ε`-core.
Players of the same type get the same, and each player gets at least the own worth.

Reference: Kannai, *The Core and Balancedness*, in: *Handbook of Game Theory* 1 (1992), ch. 12,
Theorem 8.2 (Shapley and Shubik). -/
theorem exists_mem_epsilonCore_of_concaveOn [DecidableEq K] [Nonempty K] [Finite L]
    {u C : (L → ℝ) → ℝ}
    (hu : ∀ t, m.utility t = u) (hC : ConcaveOn ℝ (Set.Ici 0) C) (huC : ∀ x, 0 ≤ x → u x ≤ C x)
    {J : Type*} [Fintype J] {w : J → ℝ} {y : J → L → ℝ} (hw : ∀ j, 0 ≤ w j) (hw₁ : ∑ j, w j = 1)
    (hy : ∀ j, 0 ≤ y j)
    (hya : ∑ j, w j • y j = (Fintype.card K : ℝ)⁻¹ • ∑ t, m.endowment t)
    (hyC : ∑ j, w j * u (y j) = C ((Fintype.card K : ℝ)⁻¹ • ∑ t, m.endowment t))
    (hd : ∀ j, 0 < w j → DifferentiableAt ℝ (fun s : ℝ => u (s • y j)) 1) :
    ∀ ε > 0, ∀ᶠ k : ℕ in atTop, ∃ x : K → ℝ, (∀ t, u (m.endowment t) ≤ x t) ∧
      (fun i : K × Fin k => x i.1) ∈ (m.technology.replica k).epsilonCore ε := by
  have := Fintype.ofFinite L
  have hcard : (0 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos
  set a := (Fintype.card K : ℝ)⁻¹ • ∑ t, m.endowment t with ha
  have hal (l : L) : a l = 0 ↔ ∑ t, m.endowment t l = 0 := by
    simp [ha, hcard.ne']
  -- The slope of the concave function at the average gives the prices.
  obtain ⟨p, hp⟩ := MathlibExtras.exists_supergradient_of_nonneg hC (a := a)
    (smul_nonneg (inv_nonneg.2 hcard.le) (sum_nonneg fun t _ => m.endowment_nonneg t))
  have hle (x : L → ℝ) (hx₀ : 0 ≤ x) (hx : ∀ l, a l = 0 → x l = 0) :
      u x ≤ C a - p ⬝ᵥ a + p ⬝ᵥ x := by
    have := (huC x hx₀).trans (hp x hx₀ hx)
    rw [dotProduct_sub] at this
    linarith
  have hy₀ (j : J) (hj : 0 < w j) (l : L) (hl : a l = 0) : y j l = 0 := by
    have h₁ := congrFun hya l
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hl] at h₁
    have h₂ := (sum_eq_zero_iff_of_nonneg fun i _ => mul_nonneg (hw i) (hy i l)).1 h₁ j (mem_univ j)
    exact (mul_eq_zero.1 h₂).resolve_left hj.ne'
  have hgap (j : J) : 0 ≤ w j * (C a - p ⬝ᵥ a + p ⬝ᵥ y j - u (y j)) := by
    rcases (hw j).eq_or_lt with hj | hj
    · simp [← hj]
    · exact mul_nonneg hj.le (sub_nonneg.2 (hle _ (hy j) (hy₀ j hj)))
  have hsum : ∑ j, w j * (C a - p ⬝ᵥ a + p ⬝ᵥ y j - u (y j)) = 0 := by
    have h₁ : ∑ j, w j * p ⬝ᵥ y j = p ⬝ᵥ a := by
      rw [← hya, dotProduct_sum]
      simp only [dotProduct_smul, smul_eq_mul]
    simp only [mul_sub, mul_add, sum_sub_distrib, sum_add_distrib, ← sum_mul, hw₁, h₁, hyC]
    ring
  have hE : m.IsAverageEquilibrium p (fun _ => C a - p ⬝ᵥ a) (fun _ => w) fun _ => y := by
    refine ⟨fun _ => hw, fun _ => hw₁, fun _ => hy, ?_, fun t x hx₀ hx => ?_, fun t j hj => ?_⟩
    · rw [hya, sum_const, card_univ, ha, ← Nat.cast_smul_eq_nsmul ℝ, smul_inv_smul₀ hcard.ne']
    · rw [hu]
      exact hle x hx₀ fun l hl => hx l ((hal l).1 hl)
    · rw [hu]
      have h₁ := (sum_eq_zero_iff_of_nonneg fun j _ => hgap j).1 hsum j (mem_univ j)
      linarith [(mul_eq_zero.1 h₁).resolve_left hj.ne']
  intro ε hε
  filter_upwards [hE.exists_mem_epsilonCore (fun t j hj => by rw [hu]; exact hd j hj) ε hε]
  rintro k ⟨x, hx, -, hcore⟩
  exact ⟨x, fun t => by simpa only [hu] using (hx t).1, hcore⟩

end LargeMarket

end

end GameTheoryLib
