module

public import GameTheoryLib.Coalitional.WeakEpsilonCore
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

import GameTheoryLib.MathlibExtras.OrthantSeparation
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Subadditive
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Large games almost have a core

There are finitely many types of players. A *technology* says how much a group is worth if we know
how many players of each type it has. This gives a coalitional game for each number `k` of players
of each type.

Let two groups together be worth at least as much as both alone, and let the worth for each player
be bounded. Then there are fixed payoffs for the types, such that no group is worth more than the
sum of its payoffs (`exists_prices`). Take the worth of `k` players of each type, divided
by `k`. For large `k`, it goes to the sum of the payoffs of all types (`tendsto_worth_div`). So
almost nothing is missing. This is the theorem of Wooders: for each `ε > 0`, the weak `ε`-core of
all large games is not empty (`exists_mem_weakEpsilonCore`).

For the proof, consider a mixture of groups that is worth more than the limit allows. Take many
copies of these groups. They would form one large group that is worth too much.
-/

namespace GameTheoryLib

public section

open Finset Filter Topology

/-- A **technology** (or *pre-game*) with the types `K`: the worth of a group with `s t` players of
each type `t`.

Reference: Kannai, *The Core and Balancedness*, in: *Handbook of Game Theory* 1 (1992), ch. 12,
§8. -/
structure Technology (K : Type*) where
  /-- The worth of a group with the given numbers of players. -/
  worth : (K → ℕ) → ℝ
  /-- A group without players is worth nothing. -/
  worth_zero : worth 0 = 0

namespace Technology

variable {K : Type*} (T : Technology K)

/-- Two groups together are worth at least as much as both alone.

Reference: Kannai, *The Core and Balancedness*, in: *Handbook of Game Theory* 1 (1992), ch. 12,
equation (8.9). -/
@[expose] def IsSuperadditive : Prop :=
  ∀ s s', T.worth s + T.worth s' ≤ T.worth (s + s')

/-- The worth of `k` players of each type is at most a constant times `k`.

Reference: Kannai, *The Core and Balancedness*, in: *Handbook of Game Theory* 1 (1992), ch. 12,
equation (8.10). -/
@[expose] def IsBoundedPerCapita : Prop :=
  ∃ C : ℝ, ∀ k : ℕ, T.worth (fun _ => k) ≤ C * k

/-- The game with `k` players of each type. The player `(t, j)` is the `j`-th player of type `t`.

Reference: Kannai, *The Core and Balancedness*, in: *Handbook of Game Theory* 1 (1992), ch. 12,
equation (8.8). -/
@[expose] def replica [DecidableEq K] (k : ℕ) : CoalitionalGame (K × Fin k) ℝ where
  worth S := T.worth fun t => #{i ∈ S | i.1 = t}
  worth_empty := T.worth_zero

/-- The largest worth of `k` players of each type, divided by `k`. It is also the limit for large
`k`, see `tendsto_worth_div`. -/
@[expose] noncomputable def limitWorth : ℝ :=
  sSup ((fun k : ℕ => T.worth (fun _ => k) / k) '' Set.Ici 1)

variable {T}

theorem worth_replica_univ [Fintype K] [DecidableEq K] (k : ℕ) :
    (T.replica k).worth univ = T.worth fun _ => k := by
  have h (t : K) : #{i : K × Fin k | i.1 = t} = k := by
    have : ({i : K × Fin k | i.1 = t} : Finset _) = {t} ×ˢ univ := by
      ext ⟨l, j⟩
      simp [eq_comm]
    rw [this, card_product, card_singleton, one_mul, card_univ, Fintype.card_fin]
  simp only [replica, h]

private theorem bddAbove (hb : T.IsBoundedPerCapita) :
    BddAbove ((fun k : ℕ => T.worth (fun _ => k) / k) '' Set.Ici 1) := by
  obtain ⟨C, hC⟩ := hb
  refine ⟨C, ?_⟩
  rintro _ ⟨k, hk, rfl⟩
  exact (div_le_iff₀ (by exact_mod_cast hk)).2 (hC k)

private theorem worth_le_limitWorth (hb : T.IsBoundedPerCapita) (k : ℕ) :
    T.worth (fun _ => k) ≤ k * T.limitWorth := by
  rcases k.eq_zero_or_pos with rfl | hk
  · rw [Nat.cast_zero, zero_mul]
    exact T.worth_zero.le
  · rw [← div_le_iff₀' (by exact_mod_cast hk)]
    exact le_csSup (bddAbove hb) ⟨k, hk, rfl⟩

/-- For many players of each type, the worth divided by `k` goes to its largest value. This is
Fekete's lemma.

Reference: Kannai, *The Core and Balancedness*, in: *Handbook of Game Theory* 1 (1992), ch. 12,
proof of Theorem 8.3. -/
theorem tendsto_worth_div (hT : T.IsSuperadditive) (hb : T.IsBoundedPerCapita) :
    Tendsto (fun k : ℕ => T.worth (fun _ => k) / k) atTop (𝓝 T.limitWorth) := by
  have hsub : Subadditive fun k : ℕ => -T.worth fun _ => k := fun m n => by
    have h : T.worth (fun _ => m) + T.worth (fun _ => n) ≤ T.worth fun _ => m + n :=
      hT (fun _ => m) fun _ => n
    dsimp only
    linarith
  obtain ⟨C, hC⟩ := hb
  have hbdd : BddBelow (Set.range fun n : ℕ => (-T.worth fun _ => n) / (n : ℝ)) := by
    refine ⟨-|C|, ?_⟩
    rintro _ ⟨n, rfl⟩
    rcases n.eq_zero_or_pos with rfl | hn
    · simp
    · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      simp only [neg_div]
      exact neg_le_neg ((div_le_iff₀ hn').2 ((hC n).trans
        (mul_le_mul_of_nonneg_right (le_abs_self C) hn'.le)))
  have hlim := (hsub.tendsto_lim hbdd).neg
  have h : -hsub.lim = T.limitWorth := by
    rw [Subadditive.lim, limitWorth, Real.sInf_def, neg_neg]
    congr 1
    ext x
    simp only [Set.mem_neg, Set.mem_image, neg_div, neg_inj]
  rw [h] at hlim
  simpa [neg_div] using hlim

private theorem sum_worth_le (hT : T.IsSuperadditive) {ι : Type*} (I : Finset ι)
    (s : ι → K → ℕ) : ∑ i ∈ I, T.worth (s i) ≤ T.worth (∑ i ∈ I, s i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [T.worth_zero]
  | insert i I hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact (add_le_add_right ih _).trans (hT _ _)

private theorem mul_worth_le (hT : T.IsSuperadditive) (n : ℕ) (s : K → ℕ) :
    n * T.worth s ≤ T.worth (n • s) := by
  simpa using sum_worth_le hT (range n) fun _ => s

variable [Fintype K]

section Surplus

variable [DecidableEq K]

/-- What a group is worth in addition to the worth of its members alone. -/
private noncomputable def surplus (T : Technology K) (s : K → ℕ) : ℝ :=
  T.worth s - ∑ t, s t * T.worth (Pi.single t 1)

private theorem surplus_nonneg (hT : T.IsSuperadditive) (s : K → ℕ) : 0 ≤ T.surplus s := by
  have h : ∑ t, s t • (Pi.single t 1 : K → ℕ) = s := by
    ext l
    simp [Finset.sum_apply, Pi.single_apply]
  refine sub_nonneg.2 ?_
  calc ∑ t, s t * T.worth (Pi.single t 1) ≤ ∑ t, T.worth (s t • (Pi.single t 1 : K → ℕ)) :=
        sum_le_sum fun t _ => mul_worth_le hT _ _
    _ ≤ _ := (sum_worth_le hT _ _).trans_eq (by rw [h])

/-- The surplus is again a technology. -/
private noncomputable def surplusTechnology (T : Technology K) : Technology K where
  worth := T.surplus
  worth_zero := by simp [surplus, T.worth_zero]

private theorem isSuperadditive_surplus (hT : T.IsSuperadditive) :
    T.surplusTechnology.IsSuperadditive := fun s s' => by
  have := hT s s'
  simp only [surplusTechnology, surplus, Pi.add_apply, Nat.cast_add, add_mul, sum_add_distrib]
  linarith

private theorem surplus_mono (hT : T.IsSuperadditive) {s s' : K → ℕ} (h : s ≤ s') :
    T.surplus s ≤ T.surplus s' := by
  have h₁ := isSuperadditive_surplus hT s (s' - s)
  have h₀ : s + (s' - s) = s' := by
    ext t
    exact Nat.add_sub_of_le (h t)
  rw [h₀] at h₁
  have h₂ := surplus_nonneg hT (s' - s)
  simp only [surplusTechnology] at h₁
  linarith

/-- What `k` players of each type gain together is at most `k` times this number. -/
private noncomputable def gain (T : Technology K) : ℝ :=
  T.limitWorth - ∑ t, T.worth (Pi.single t 1)

private theorem surplus_const_le (hb : T.IsBoundedPerCapita) (k : ℕ) :
    T.surplus (fun _ => k) ≤ k * T.gain := by
  have := worth_le_limitWorth hb k
  simp only [surplus, gain, ← mul_sum, mul_sub]
  linarith

private theorem gain_nonneg (hT : T.IsSuperadditive) (hb : T.IsBoundedPerCapita) :
    0 ≤ T.gain := by
  simpa using (surplus_nonneg hT _).trans (surplus_const_le hb 1)

/-- The main step: a mixture of groups cannot be worth too much. -/
private theorem exists_le_mixture [Nonempty K] (hT : T.IsSuperadditive)
    (hb : T.IsBoundedPerCapita) {ι : Type*} [Fintype ι] {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    (s : ι → K → ℕ) : ∃ t, ∑ i, w i * T.surplus (s i) ≤ T.gain * ∑ i, w i * s i t := by
  let q (t : K) : ℝ := ∑ i, w i * s i t
  obtain ⟨t₀, ht₀⟩ := Finite.exists_max q
  refine ⟨t₀, ?_⟩
  by_contra! hlt
  change T.gain * q t₀ < _ at hlt
  have hq (t : K) : 0 ≤ q t := sum_nonneg fun i _ => mul_nonneg (hw i) (Nat.cast_nonneg _)
  -- Take `m` times the mixture, rounded down.
  have key (m : ℕ) : m * (∑ i, w i * T.surplus (s i) - T.gain * q t₀) ≤
      ∑ i, T.surplus (s i) := by
    let n (i : ι) : ℕ := ⌊m * w i⌋₊
    have hn (i : ι) : (n i : ℝ) ≤ m * w i :=
      Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (hw i))
    have h₁ : ∑ i, n i • s i ≤ fun _ => ⌊m * q t₀⌋₊ := fun t => by
      refine Nat.le_floor ?_
      calc ((∑ i, n i • s i) t : ℝ) = ∑ i, (n i : ℝ) * s i t := by
            simp [Finset.sum_apply]
        _ ≤ ∑ i, m * w i * s i t :=
            sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hn i) (Nat.cast_nonneg _)
        _ = m * q t := by simp only [q, mul_sum, mul_assoc]
        _ ≤ m * q t₀ := mul_le_mul_of_nonneg_left (ht₀ t) (Nat.cast_nonneg _)
    have h₂ : T.surplus (∑ i, n i • s i) ≤ m * q t₀ * T.gain :=
      ((surplus_mono hT h₁).trans (surplus_const_le hb _)).trans
        (mul_le_mul_of_nonneg_right
          (Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (hq t₀))) (gain_nonneg hT hb))
    have h₃ : ∑ i, (n i : ℝ) * T.surplus (s i) ≤ T.surplus (∑ i, n i • s i) :=
      (sum_le_sum fun i _ => mul_worth_le (isSuperadditive_surplus hT) (n i) (s i)).trans
        (sum_worth_le (isSuperadditive_surplus hT) _ _)
    have h₄ : ∑ i, (m * w i - 1) * T.surplus (s i) ≤ ∑ i, (n i : ℝ) * T.surplus (s i) :=
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (Nat.sub_one_lt_floor _).le
        (surplus_nonneg hT _)
    simp only [sub_mul, one_mul, sum_sub_distrib, mul_assoc, ← mul_sum] at h₄
    linarith
  obtain ⟨m, hm⟩ := exists_nat_gt
    ((∑ i, T.surplus (s i)) / (∑ i, w i * T.surplus (s i) - T.gain * q t₀))
  rw [div_lt_iff₀ (sub_pos.2 hlt)] at hm
  exact hm.not_ge (key m)

private theorem exists_shares [Nonempty K] (hT : T.IsSuperadditive) (hb : T.IsBoundedPerCapita) :
    ∃ q : K → ℝ, 0 ≤ q ∧ ∑ t, q t = 1 ∧ ∀ s : K → ℕ,
      T.surplus s ≤ T.gain * ∑ t, q t * s t := by
  obtain ⟨q, hq₀, hq₁, hq⟩ := MathlibExtras.exists_weights_of_convexHull (C := 0)
    (X := Set.range fun (s : K → ℕ) (t : K) => T.gain * s t - T.surplus s)
    (Set.range_nonempty _) fun v hv => by
      obtain ⟨ι, _, w, r, hw₀, -, hr, rfl⟩ := mem_convexHull_iff_exists_fintype.1 hv
      choose s hs using hr
      obtain ⟨t, ht⟩ := exists_le_mixture hT hb hw₀ s
      refine ⟨t, ?_⟩
      have h : (∑ i, w i • r i) t = T.gain * ∑ i, w i * s i t - ∑ i, w i * T.surplus (s i) := by
        simp only [← hs, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sum,
          ← sum_sub_distrib]
        exact sum_congr rfl fun i _ => by ring
      rw [h, neg_zero]
      linarith
  refine ⟨q, hq₀, hq₁, fun s => ?_⟩
  have h := hq _ ⟨s, rfl⟩
  have h₁ : q ⬝ᵥ (fun t => T.gain * s t - T.surplus s) =
      T.gain * ∑ t, q t * s t - T.surplus s := by
    simp only [dotProduct, mul_sub, sum_sub_distrib, ← sum_mul, hq₁, one_mul, mul_sum]
    congr 1
    exact sum_congr rfl fun t _ => by ring
  rw [h₁, neg_zero] at h
  linarith

private theorem worth_le_of_shares {q : K → ℝ} {s : K → ℕ}
    (h : T.surplus s ≤ T.gain * ∑ t, q t * s t) :
    T.worth s ≤ ∑ t, s t * (T.worth (Pi.single t 1) + T.gain * q t) := by
  have h₁ : ∑ t, s t * (T.worth (Pi.single t 1) + T.gain * q t) =
      ∑ t, s t * T.worth (Pi.single t 1) + T.gain * ∑ t, q t * s t := by
    rw [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun t _ => by ring
  rw [surplus] at h
  linarith

end Surplus

/-- **Payoffs for the types.** Let the technology be superadditive, with a bounded worth for each
player. Then there are payoffs for the types such that no group is worth more than its payoffs. All
types together get the limit of the worth for each player of a type. So these payoffs cannot be
smaller.

Reference: Kannai, *The Core and Balancedness*, in: *Handbook of Game Theory* 1 (1992), ch. 12, §8.
The source works with balanced weights. These payoffs and the proof are our own. -/
theorem exists_prices [Nonempty K] (hT : T.IsSuperadditive)
    (hb : T.IsBoundedPerCapita) : ∃ p : K → ℝ, ∑ t, p t = T.limitWorth ∧
      ∀ s : K → ℕ, T.worth s ≤ ∑ t, s t * p t := by
  classical
  obtain ⟨q, -, hq₁, hq⟩ := exists_shares hT hb
  refine ⟨fun t => T.worth (Pi.single t 1) + T.gain * q t, ?_, fun s => worth_le_of_shares (hq s)⟩
  rw [sum_add_distrib, ← mul_sum, hq₁, mul_one, gain, add_sub_cancel]

/-- In the replica game, a coalition gets the sum of the payoffs of its types. -/
private theorem sum_replica [DecidableEq K] {k : ℕ} (S : Finset (K × Fin k)) (x : K → ℝ) :
    ∑ i ∈ S, x i.1 = ∑ t, (#{i ∈ S | i.1 = t} : ℝ) * x t := by
  rw [← sum_fiberwise_of_maps_to (g := Prod.fst) (t := univ) fun _ _ => mem_univ _]
  refine sum_congr rfl fun t _ => ?_
  rw [sum_congr rfl fun i hi => by rw [(mem_filter.1 hi).2], sum_const, nsmul_eq_mul]

/-- **Wooders' theorem.** Let the technology be superadditive, with a bounded worth for each player.
Then there are payoffs `p` for the types with the following property. For each `ε > 0` and all large
`k`, the game with `k` players of each type has an element of the weak `ε`-core that gives each
player at most `ε` less than `p`. Players of the same type get the same, and each player gets at
least the own worth.

Reference: Kannai, *The Core and Balancedness*, in: *Handbook of Game Theory* 1 (1992), ch. 12,
Theorem 8.3 (Wooders). The source does not state the properties of the payoffs. -/
theorem exists_mem_weakEpsilonCore [DecidableEq K] [Nonempty K] (hT : T.IsSuperadditive)
    (hb : T.IsBoundedPerCapita) : ∃ p : K → ℝ, ∑ t, p t = T.limitWorth ∧
      ∀ ε > 0, ∀ᶠ k : ℕ in atTop, ∃ x : K → ℝ, (∀ t, p t - ε ≤ x t ∧ x t ≤ p t) ∧
        (∀ t, T.worth (Pi.single t 1) ≤ x t) ∧
          (fun i : K × Fin k => x i.1) ∈ (T.replica k).weakEpsilonCore ε := by
  obtain ⟨q, hq₀, hq₁, hq⟩ := exists_shares hT hb
  refine ⟨fun t => T.worth (Pi.single t 1) + T.gain * q t, ?_, fun ε hε => ?_⟩
  · rw [sum_add_distrib, ← mul_sum, hq₁, mul_one, gain, add_sub_cancel]
  have hlim := (tendsto_worth_div hT hb).eventually_const_lt (sub_lt_self T.limitWorth hε)
  filter_upwards [hlim, eventually_ge_atTop 1] with k hk hk₁
  have hk₀ : (0 : ℝ) < k := by exact_mod_cast hk₁
  -- This is what is really gained, for each player of a type.
  let a : ℝ := T.worth (fun _ => k) / k - ∑ t, T.worth (Pi.single t 1)
  have ha₀ : 0 ≤ a := by
    have := surplus_nonneg hT fun _ => k
    rw [surplus, ← mul_sum] at this
    refine sub_nonneg.2 ((le_div_iff₀' hk₀).2 ?_)
    linarith
  have ha₁ : a ≤ T.gain := by
    have := (div_le_iff₀' hk₀).2 (worth_le_limitWorth hb k)
    simp only [a, gain]
    linarith
  have ha₂ : T.gain - a ≤ ε := by
    simp only [a, gain]
    linarith
  have hqle (t : K) : q t ≤ 1 := hq₁ ▸ single_le_sum (fun t _ => hq₀ t) (mem_univ t)
  have hdiff (t : K) : (T.gain - a) * q t ≤ ε :=
    (mul_le_of_le_one_right (sub_nonneg.2 ha₁) (hqle t)).trans ha₂
  let x (t : K) : ℝ := T.worth (Pi.single t 1) + a * q t
  have hx (t : K) : T.worth (Pi.single t 1) + T.gain * q t - ε ≤ x t := by
    have := hdiff t
    rw [sub_mul] at this
    simp only [x]
    linarith
  refine ⟨x, fun t => ⟨hx t, add_le_add_right (mul_le_mul_of_nonneg_right ha₁ (hq₀ t)) _⟩,
    fun t => le_add_of_nonneg_right (mul_nonneg ha₀ (hq₀ t)), ?_, fun S => ?_⟩
  · rw [worth_replica_univ, Fintype.sum_prod_type]
    simp only [x, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum,
      sum_add_distrib, hq₁, mul_one, a, add_sub_cancel]
    exact mul_div_cancel₀ _ hk₀.ne'
  · have h₁ := worth_le_of_shares (hq fun t => #{i ∈ S | i.1 = t})
    have h₂ := sum_replica S fun t => T.worth (Pi.single t 1) + T.gain * q t
    have h₃ : ∑ i ∈ S, (T.worth (Pi.single i.1 1) + T.gain * q i.1 - ε) ≤ ∑ i ∈ S, x i.1 :=
      sum_le_sum fun i _ => hx i.1
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul] at h₃
    simp only [replica]
    linarith

end Technology

end

end GameTheoryLib
