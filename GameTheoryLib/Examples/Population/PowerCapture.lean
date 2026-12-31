module

public import GameTheoryLib.NormalForm.MixedStrategy
public import GameTheoryLib.Population.Convergence
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import GameTheoryLib.Population.Contractive
import GameTheoryLib.Population.Players
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Fin.SuccPred
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The strongest signal wins

Mobiles send to the same receiver at the same time. Each mobile chooses one of the power levels
`0, …, n`, where the level `0` means to wait. A packet gets through if its level is higher than the
levels of all other mobiles, and this is worth `1`. The level `a` costs `c a`.

Without costs, a pure profile is an equilibrium if and only if a mobile uses the highest level
(`isNashEquilibrium_zero_iff`). If all mobiles use the same mixed strategy, then in equilibrium they
all use the highest level (`isNashEquilibrium_zero_iff_eq_single`). So no packet gets through.

Now let more power cost more, and let the highest level cost less than `1`. With at least two levels
above zero, there is no pure equilibrium (`not_isNashEquilibrium`). There is exactly one symmetric
equilibrium. In a game with `k + 1` mobiles, a mobile uses a level below `a` with the probability
`c a ^ (1 / k)` (`isNashEquilibrium_iff`, `existsUnique_isNashEquilibrium`). So a mobile waits with
the probability `c 1 ^ (1 / k)`. The mobiles pay for power as much as they gain: the expected payoff
is zero (`expectedPayoff_eq_zero`).

If the mobiles meet at random in a large population, then the game is strictly contractive for all
costs and all numbers of mobiles (`isStrictlyContractive_population`). So the only equilibrium state
is globally evolutionarily stable, and the replicator dynamics converge to it
(`exists_forall_tendsto`).

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), §3.5.6 and
Tables 3.1–3.3. The book has the pure equilibria of two mobiles with at most two levels above zero.
It has no formula for the mixed equilibrium. The caption of Table 3.1 says that the stable state
without costs is an interior state, but all mobiles use the highest level there.
-/

namespace GameTheoryLib.Examples.PowerCapture

public section

open Convexity Filter MathlibExtras StrategicGame
open scoped Topology

variable {n k : ℕ} {c : Fin (n + 1) → ℝ}

/-! ### Pure strategies -/

section Pure

variable {N : Type*} [DecidableEq N]

open Classical in
/-- The game of the mobiles `N`. The packet of a mobile is worth `1` if its level is higher than all
other levels, and the level `a` costs `c a`.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), §3.5.6. -/
@[expose] noncomputable def game (N : Type*) (c : Fin (n + 1) → ℝ) : StrategicGame N ℝ where
  strategy _ := Fin (n + 1)
  payoff p i := (if ∀ j, j ≠ i → p j < p i then 1 else 0) - c (p i)

open Classical in
private theorem payoff_deviate (p : N → Fin (n + 1)) (i : N) (a : Fin (n + 1)) :
    (game N c).payoff (deviate (G := game N c) p i a) i =
      (if ∀ j, j ≠ i → p j < a then 1 else 0) - c a := by
  change (if ∀ j, j ≠ i → Function.update p i a j < Function.update p i a i then 1 else 0) -
    c (Function.update p i a i) = _
  rw [Function.update_self]
  congr 1
  refine if_congr (forall_congr' fun j => forall_congr' fun hj => ?_) rfl rfl
  rw [Function.update_of_ne hj]

open Classical in
private theorem isNashEquilibrium_iff_forall (p : N → Fin (n + 1)) :
    (game N c).IsNashEquilibrium p ↔ ∀ (i : N) (a : Fin (n + 1)),
      (if ∀ j, j ≠ i → p j < a then (1 : ℝ) else 0) - c a ≤
        (if ∀ j, j ≠ i → p j < p i then 1 else 0) - c (p i) :=
  forall_congr' fun i => forall_congr' fun a =>
    iff_of_eq (congrArg (· ≤ (game N c).payoff p i) (payoff_deviate p i a))

/-- **Without costs**, a pure profile is an equilibrium if and only if at least one mobile uses the
highest level.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), Tables 3.1
and 3.2, for two mobiles. -/
theorem isNashEquilibrium_zero_iff [Nontrivial N] (p : N → Fin (n + 1)) :
    (game N (0 : Fin (n + 1) → ℝ)).IsNashEquilibrium p ↔ ∃ i, p i = Fin.last n := by
  classical
  rw [isNashEquilibrium_iff_forall]
  simp only [Pi.zero_apply, sub_zero]
  constructor
  · intro h
    by_contra! hp
    have hlt (i : N) : p i < Fin.last n := Fin.lt_last_iff_ne_last.2 (hp i)
    have hwin (i : N) : ∀ j, j ≠ i → p j < p i := by
      by_contra hi
      have h₁ := h i (Fin.last n)
      rw [ite_eq_left fun j _ => hlt j, ite_eq_right hi] at h₁
      linarith
    obtain ⟨i, j, hij⟩ := exists_pair_ne N
    exact lt_asymm (hwin i j hij.symm) (hwin j i hij)
  · rintro ⟨i₀, h₀⟩ i a
    by_cases hi : i = i₀
    · subst hi
      split_ifs with h₁ h₂
      · rfl
      · refine absurd (fun j hj => (h₁ j hj).trans_le ?_) h₂
        rw [h₀]
        exact Fin.le_last a
      · exact zero_le_one
      · rfl
    · rw [ite_eq_right fun h₁ => ((h₁ i₀ (Ne.symm hi)).trans_le (Fin.le_last a)).ne h₀]
      split_ifs <;> norm_num

/-- **With costs, there is no pure equilibrium**, if there are at least two mobiles and at least two
levels above zero.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), Table 3.3,
for two mobiles and two levels above zero. -/
theorem not_isNashEquilibrium [Nontrivial N] (hn : 2 ≤ n) (hc : StrictMono c) (hc₀ : c 0 = 0)
    (hc₁ : c (Fin.last n) < 1) (p : N → Fin (n + 1)) : ¬(game N c).IsNashEquilibrium p := by
  classical
  rw [isNashEquilibrium_iff_forall]
  intro h
  have hpos {a : Fin (n + 1)} (ha : a ≠ 0) : 0 < c a := hc₀ ▸ hc (Fin.pos_iff_ne_zero.2 ha)
  have hlt (a : Fin (n + 1)) : c a < 1 := (hc.monotone (Fin.le_last a)).trans_lt hc₁
  -- A mobile without success waits.
  have hwait (i : N) (hi : ¬∀ j, j ≠ i → p j < p i) : p i = 0 := by
    by_contra h₀
    have h₁ := h i (0 : Fin (n + 1))
    rw [ite_eq_right fun h₂ => by
      obtain ⟨j, hj⟩ := exists_ne i
      exact Fin.not_lt_zero _ (h₂ j hj)] at h₁
    rw [ite_eq_right hi] at h₁
    linarith [hpos h₀]
  by_cases hw : ∃ i, ∀ j, j ≠ i → p j < p i
  · -- Another mobile can use more power than the winner, or the winner can save power.
    obtain ⟨i, hi⟩ := hw
    have hzero (j : N) (hj : j ≠ i) : p j = 0 := hwait j fun h₁ => lt_asymm (h₁ i hj.symm) (hi j hj)
    obtain ⟨j, hj⟩ := exists_ne i
    have hone : (1 : Fin (n + 1)).val = 1 := by
      rw [Fin.val_one']
      exact Nat.mod_eq_of_lt (by omega)
    have hle : p i ≤ 1 := by
      by_contra! h₂
      have h₁ := h i (1 : Fin (n + 1))
      rw [ite_eq_left fun j hj => by
        rw [hzero j hj, Fin.lt_def, hone]
        exact Nat.one_pos] at h₁
      rw [ite_eq_left hi] at h₁
      linarith [hc h₂]
    have h₁ := h j (Fin.last n)
    rw [ite_eq_left fun l hl => by
      by_cases hli : l = i
      · subst hli
        refine hle.trans_lt ?_
        rw [Fin.lt_def, hone, Fin.val_last]
        omega
      · rw [hzero l hli, Fin.lt_def, Fin.val_last]
        exact (Nat.zero_lt_two.trans_le hn)] at h₁
    rw [ite_eq_right fun h₂ => lt_asymm (h₂ i hj.symm) (hi j hj), hzero j hj, hc₀] at h₁
    linarith
  · -- If all mobiles wait, then each mobile can win.
    push Not at hw
    have hzero (j : N) : p j = 0 := hwait j fun h₁ => by
      obtain ⟨l, hl, hle⟩ := hw j
      exact absurd (h₁ l hl) (not_lt.2 hle)
    obtain ⟨i⟩ := (inferInstance : Nonempty N)
    have h₁ := h i (Fin.last n)
    rw [ite_eq_left fun l _ => by
      rw [hzero l, Fin.lt_def, Fin.val_last]
      exact (Nat.zero_lt_two.trans_le hn)] at h₁
    rw [ite_eq_right fun h₂ => by
      obtain ⟨l, hl⟩ := exists_ne i
      exact absurd (h₂ l hl) (by rw [hzero, hzero]; exact lt_irrefl _), hzero i, hc₀] at h₁
    linarith

end Pure

/-! ### One mixed strategy for all -/

/-- The share of the levels below `a`. -/
@[expose] def below (x : StdSimplex ℝ (Fin (n + 1))) (a : Fin (n + 1)) : ℝ :=
  ∑ b ∈ Finset.Iio a, x.weights b

/-- A large population of mobiles. A mobile meets `k` other mobiles, and `x` are the shares of the
levels. -/
@[expose] def population (k : ℕ) (c : Fin (n + 1) → ℝ) : PopulationGame (Fin (n + 1)) where
  payoff x a := below x a ^ k - c a

variable {x : StdSimplex ℝ (Fin (n + 1))}

private theorem below_nonneg (a : Fin (n + 1)) : 0 ≤ below x a :=
  Finset.sum_nonneg fun b _ => x.weights_nonneg b

private theorem below_zero : below x 0 = 0 :=
  Finset.sum_eq_zero fun b hb => absurd (Finset.mem_Iio.1 hb) (Fin.not_lt_zero b)

private theorem below_add_le {a b : Fin (n + 1)} (h : a < b) :
    below x a + x.weights a ≤ below x b := by
  rw [below, add_comm, ← Finset.sum_insert (by simp)]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun d hd => ?_) fun b _ _ => x.weights_nonneg b
  rcases Finset.mem_insert.1 hd with rfl | hd
  · exact Finset.mem_Iio.2 h
  · exact Finset.mem_Iio.2 ((Finset.mem_Iio.1 hd).trans h)

private theorem below_eq_of_unused {a b : Fin (n + 1)} (h : a ≤ b)
    (hx : ∀ d, a ≤ d → d < b → x.weights d = 0) : below x b = below x a :=
  (Finset.sum_subset (Finset.Iio_subset_Iio h) fun d hd hd' =>
    hx d (not_lt.1 fun h => hd' (Finset.mem_Iio.2 h)) (Finset.mem_Iio.1 hd)).symm

/-- **The equilibrium with costs.** Let more power cost more, let waiting be free, and let all
levels cost less than `1`. A state is an equilibrium if and only if for each level `a`, all `k`
other mobiles use lower levels with the probability `c a`. -/
theorem isNashEquilibrium_iff (hk : k ≠ 0) (hc : StrictMono c) (hc₀ : c 0 = 0)
    (hc₁ : c (Fin.last n) < 1) :
    (population k c).IsNashEquilibrium x ↔ ∀ a, below x a ^ k = c a := by
  constructor
  · intro h
    have hle := PopulationGame.isNashEquilibrium_iff_forall_payoff_le.1 h
    have heq (a : Fin (n + 1)) (ha : x.weights a ≠ 0) := h.payoff_eq (Finsupp.mem_support_iff.2 ha)
    simp only [population] at hle heq
    set V := PopulationGame.groupPayoff ⟨fun x a => below x a ^ k - c a⟩ x x
    -- An unused level is never below a level in use.
    have hdown {a b : Fin (n + 1)} (hab : a < b) (ha : x.weights a = 0) : x.weights b = 0 := by
      by_contra hb
      have hs : (Finset.univ.filter fun d => a < d ∧ x.weights d ≠ 0).Nonempty :=
        ⟨b, by simp [hab, hb]⟩
      obtain ⟨d, hd, hmin⟩ := Finset.exists_minimal hs
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd hmin
      have h₁ := below_eq_of_unused (x := x) hd.1.le fun e hae hed => by
        by_contra he
        rcases hae.eq_or_lt with rfl | hae
        · exact he ha
        · exact absurd (hmin ⟨hae, he⟩ hed.le) (not_le.2 hed)
      have h₂ := hle a
      rw [← heq d hd.2, h₁] at h₂
      linarith [hc hd.1]
    have h₀ : x.weights 0 ≠ 0 := by
      intro h₀
      have h₁ := StdSimplex.total_of_fintype x
      rw [Finset.sum_eq_zero fun a _ => ?_] at h₁
      · exact zero_ne_one h₁
      · rcases (Fin.zero_le a).eq_or_lt with rfl | ha
        · exact h₀
        · exact hdown ha h₀
    have hV : V = 0 := by rw [← heq 0 h₀, below_zero, hc₀, zero_pow hk, sub_zero]
    have hused (a : Fin (n + 1)) : x.weights a ≠ 0 := by
      intro ha
      have h₁ : below x a = 1 := by
        rw [← StdSimplex.total_of_fintype x]
        refine Finset.sum_subset (Finset.subset_univ _) fun b _ hb => ?_
        rcases (not_lt.1 fun h => hb (Finset.mem_Iio.2 h)).eq_or_lt with rfl | hab
        · exact ha
        · exact hdown hab ha
      have h₂ := hle a
      rw [h₁, one_pow, hV] at h₂
      linarith [hc.monotone (Fin.le_last a)]
    exact fun a => sub_eq_zero.1 ((heq a (hused a)).trans hV)
  · intro h
    refine PopulationGame.isNashEquilibrium_iff_forall_payoff_le.2 fun a => ?_
    have h₁ (a : Fin (n + 1)) : (population k c).payoff x a = 0 := sub_eq_zero.2 (h a)
    rw [PopulationGame.groupPayoff_eq_sum]
    simp [h₁]

/-- In equilibrium, the average payoff is zero. The mobiles pay for power as much as they gain. -/
theorem groupPayoff_eq_zero (hk : k ≠ 0) (hc : StrictMono c) (hc₀ : c 0 = 0)
    (hc₁ : c (Fin.last n) < 1) (h : (population k c).IsNashEquilibrium x) :
    (population k c).groupPayoff x x = 0 := by
  have h₁ (a : Fin (n + 1)) : (population k c).payoff x a = 0 :=
    sub_eq_zero.2 ((isNashEquilibrium_iff hk hc hc₀ hc₁).1 h a)
  rw [PopulationGame.groupPayoff_eq_sum]
  simp [h₁]

private theorem weights_eq_sub (x : StdSimplex ℝ (Fin (n + 1))) (a : Fin (n + 1)) :
    x.weights a = (∑ b ∈ Finset.Iic a, x.weights b) - below x a := by
  rw [below, ← Finset.insert_Iio, Finset.sum_insert (by simp), add_sub_cancel_right]

private theorem eq_of_below_eq {y : StdSimplex ℝ (Fin (n + 1))} (h : ∀ a, below x a = below y a) :
    x = y := by
  refine StdSimplex.weights_inj.1 (Finsupp.ext fun a => ?_)
  rw [weights_eq_sub, weights_eq_sub, h]
  congr 1
  rcases (Fin.le_last a).eq_or_lt with rfl | ha
  · have : Finset.Iic (Fin.last n) = Finset.univ := by
      ext b
      simp [Fin.le_last]
    rw [this, StdSimplex.total_of_fintype, StdSimplex.total_of_fintype]
  · have : Finset.Iic a = Finset.Iio ⟨a + 1, by have := Fin.lt_def.1 ha; simp at this; omega⟩ := by
      ext b
      simp only [Finset.mem_Iic, Finset.mem_Iio, Fin.le_def, Fin.lt_def]
      omega
    rw [this]
    exact h _

private theorem exists_below_eq {d : Fin (n + 1) → ℝ} (hd : Monotone d) (hd₀ : d 0 = 0)
    (hd₁ : ∀ a, d a ≤ 1) : ∃ x : StdSimplex ℝ (Fin (n + 1)), ∀ a, below x a = d a := by
  let e (i : ℕ) : ℝ := if h : i < n + 1 then d ⟨i, h⟩ else 1
  have he (a : Fin (n + 1)) : e a = d a := dite_eq_left a.isLt
  have he₁ : e (n + 1) = 1 := dite_eq_right (lt_irrefl _)
  have hmono (a : Fin (n + 1)) : e a ≤ e (a + 1) := by
    rw [he]
    by_cases h : a.val + 1 < n + 1
    · simp only [e, dite_eq_left h]
      exact hd (Fin.le_def.2 (Nat.le_succ _))
    · simp only [e, dite_eq_right h]
      exact hd₁ a
  let x : StdSimplex ℝ (Fin (n + 1)) :=
    { weights := Finsupp.equivFunOnFinite.symm fun a => e (a + 1) - e a
      nonneg := fun a => sub_nonneg.2 (hmono a)
      total := by
        rw [Finsupp.sum_fintype _ _ fun _ => rfl]
        change ∑ a : Fin (n + 1), (e (a + 1) - e a) = 1
        rw [Fin.sum_univ_eq_sum_range fun i => e (i + 1) - e i, Finset.sum_range_sub, he₁]
        rw [show e 0 = 0 from (he 0).trans hd₀, sub_zero] }
  refine ⟨x, fun a => ?_⟩
  have h₁ : below x a = ∑ i ∈ Finset.range a, (e (i + 1) - e i) := by
    change ∑ b ∈ Finset.Iio a, (e (b + 1) - e b) = _
    refine Finset.sum_bij (fun b _ => b.val) (fun b hb => ?_) (fun _ _ _ _ h => Fin.ext h)
      (fun i hi => ?_) fun _ _ => rfl
    · exact Finset.mem_range.2 (Fin.lt_def.1 (Finset.mem_Iio.1 hb))
    · have := Finset.mem_range.1 hi
      exact ⟨⟨i, this.trans a.isLt⟩, Finset.mem_Iio.2 (Fin.lt_def.2 this), rfl⟩
  rw [h₁, Finset.sum_range_sub, he, show e 0 = 0 from (he 0).trans hd₀, sub_zero]

/-- In each equilibrium state, a mobile uses a level below `a` with the probability
`c a ^ (1 / k)`. -/
theorem below_eq_rpow (hk : k ≠ 0) (hc : StrictMono c) (hc₀ : c 0 = 0) (hc₁ : c (Fin.last n) < 1)
    (h : (population k c).IsNashEquilibrium x) (a : Fin (n + 1)) :
    below x a = c a ^ (1 / k : ℝ) := by
  rw [← (isNashEquilibrium_iff hk hc hc₀ hc₁).1 h a, one_div,
    Real.pow_rpow_inv_natCast (below_nonneg a) hk]

/-- **There is exactly one equilibrium state.** It has the formula from `below_eq_rpow`. -/
theorem existsUnique_isNashEquilibrium (hk : k ≠ 0) (hc : StrictMono c) (hc₀ : c 0 = 0)
    (hc₁ : c (Fin.last n) < 1) : ∃! x, (population k c).IsNashEquilibrium x := by
  have hpos (a : Fin (n + 1)) : 0 ≤ c a := hc₀ ▸ hc.monotone (Fin.zero_le a)
  have hk' : (0 : ℝ) < 1 / k := by positivity
  obtain ⟨x, hx⟩ := exists_below_eq (d := fun a => c a ^ (1 / k : ℝ))
    (fun a b h => Real.rpow_le_rpow (hpos a) (hc.monotone h) hk'.le)
    (by rw [hc₀, Real.zero_rpow hk'.ne'])
    fun a => Real.rpow_le_one (hpos a) ((hc.monotone (Fin.le_last a)).trans hc₁.le) hk'.le
  refine ⟨x, (isNashEquilibrium_iff hk hc hc₀ hc₁).2 fun a => ?_, fun y hy =>
    eq_of_below_eq fun a => (below_eq_rpow hk hc hc₀ hc₁ hy a).trans (hx a).symm⟩
  rw [hx, one_div, Real.rpow_inv_natCast_pow (hpos a) hk]

/-- **Without costs**, the only equilibrium state is that all mobiles use the highest level. Then no
packet gets through. -/
theorem isNashEquilibrium_zero_iff_eq_single (hk : k ≠ 0) :
    (population k (0 : Fin (n + 1) → ℝ)).IsNashEquilibrium x ↔ x = .single (Fin.last n) := by
  constructor
  · intro h
    have hzero (a : Fin (n + 1)) (ha : a ≠ Fin.last n) : x.weights a = 0 := by
      by_contra h₁
      have h₂ := PopulationGame.isNashEquilibrium_iff_forall_payoff_le.1 h (Fin.last n)
      rw [← h.payoff_eq (Finsupp.mem_support_iff.2 h₁)] at h₂
      simp only [population, Pi.zero_apply, sub_zero] at h₂
      refine h₂.not_gt (pow_lt_pow_left₀ ?_ (below_nonneg a) hk)
      have h₃ := below_add_le (x := x) (Fin.lt_last_iff_ne_last.2 ha)
      have h₄ := (x.weights_nonneg a).lt_of_ne' h₁
      linarith
    refine StdSimplex.weights_inj.1 (Finsupp.ext fun a => ?_)
    rcases eq_or_ne a (Fin.last n) with rfl | ha
    · have h₁ := StdSimplex.total_of_fintype x
      rw [Finset.sum_eq_single (Fin.last n) (fun b _ hb => hzero b hb) (by simp)] at h₁
      simp [h₁]
    · simp [hzero a ha, ha.symm]
  · rintro rfl
    refine PopulationGame.isNashEquilibrium_iff_forall_payoff_le.2 fun a => ?_
    rw [PopulationGame.groupPayoff_single]
    simp only [population, Pi.zero_apply, sub_zero]
    refine pow_le_pow_left₀ (below_nonneg a) ?_ k
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Iio_subset_Iio (Fin.le_last a))
      fun b _ _ => (StdSimplex.single (Fin.last n)).weights_nonneg b

/-! ### From the population to a finite number of mobiles -/

section Finite

variable {N : Type*} [Fintype N] [DecidableEq N]

/-- If all other mobiles use the mixed strategy `x`, then the level `a` has the same expected payoff
as in the population. -/
theorem expectedPayoff_deviate (c : Fin (n + 1) → ℝ) (x : StdSimplex ℝ (Fin (n + 1))) (i : N)
    (a : Fin (n + 1)) :
    (game N c).expectedPayoff (deviate (G := (game N c).mixedExtension) (fun _ => x) i
      (StdSimplex.single a)) i = (population (Fintype.card N - 1) c).payoff x a := by
  classical
  let _ : ∀ j, Fintype ((game N c).strategy j) := fun _ => inferInstanceAs (Fintype (Fin (n + 1)))
  refine ((game N c).iConvexComb_independentProduct_deviate (fun _ => x) i a).symm.trans ?_
  let g (j : N) (b : Fin (n + 1)) : ℝ := if j = i then 1 else if b < a then 1 else 0
  have hpay (p : N → Fin (n + 1)) : (game N c).payoff (deviate (G := game N c) p i a) i =
      ∏ j, g j (p j) + -c a := by
    rw [payoff_deviate, ← sub_eq_add_neg]
    congr 1
    split_ifs with h
    · exact (Finset.prod_eq_one fun j _ => by
        by_cases hj : j = i
        · simp [g, hj]
        · simp [g, hj, h j hj]).symm
    · push Not at h
      obtain ⟨j, hj, h⟩ := h
      exact (Finset.prod_eq_zero (Finset.mem_univ j) (by simp [g, hj, h])).symm
  refine (iConvexComb_congr fun p _ => hpay p).trans ?_
  change (independentProduct fun _ : N => x).iConvexComb (fun p => ∏ j, g j (p j) + -c a) = _
  rw [iConvexComb_add_const, population, ← sub_eq_add_neg]
  congr 1
  rw [iConvexComb_eq_univ_sum]
  change ∑ p : N → Fin (n + 1), (∏ j, x.weights (p j)) * ∏ j, g j (p j) = _
  simp_rw [← Finset.prod_mul_distrib]
  rw [← Fintype.piFinset_univ,
    ← Finset.prod_univ_sum (fun _ => Finset.univ) fun j b => x.weights b * g j b,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  have h₁ : ∑ b, x.weights b * g i b = 1 := by simp [g, StdSimplex.total_of_fintype]
  have h₂ (j : N) (hj : j ∈ Finset.univ.erase i) : ∑ b, x.weights b * g j b = below x a := by
    simp only [g, ite_eq_right (Finset.ne_of_mem_erase hj), mul_ite, mul_one, mul_zero]
    rw [← Finset.sum_filter, below]
    exact Finset.sum_congr (by ext; simp) fun _ _ => rfl
  rw [h₁, one_mul, Finset.prod_congr rfl h₂, Finset.prod_const, Finset.card_erase_of_mem
    (Finset.mem_univ i), Finset.card_univ]

/-- **Symmetric equilibria of the game with finitely many mobiles** are the equilibria of the
population. -/
theorem isNashEquilibrium_mixedExtension_iff [Nonempty N] :
    (game N c).mixedExtension.IsNashEquilibrium (fun _ => x) ↔
      (population (Fintype.card N - 1) c).IsNashEquilibrium x := by
  have h (i : N) (q : StdSimplex ℝ (Fin (n + 1))) :
      (game N c).expectedPayoff (deviate (G := (game N c).mixedExtension) (fun _ => x) i q) i =
        (population (Fintype.card N - 1) c).groupPayoff q x := by
    exact (iConvexComb_payoff_toClassGame (G := game N c) (fun _ => x) i q).symm.trans
      (iConvexComb_congr fun a _ => expectedPayoff_deviate c x i a)
  have h₀ (i : N) : (game N c).expectedPayoff (fun _ => x) i =
      (population (Fintype.card N - 1) c).groupPayoff x x := by
    rw [← h i x]
    exact congrArg (fun μ => (game N c).expectedPayoff μ i)
      (deviate_eq_self (G := (game N c).mixedExtension) (fun _ => x) i).symm
  constructor
  · intro hx y
    obtain ⟨i⟩ := (inferInstance : Nonempty N)
    exact (h i y).symm.trans_le ((hx i y).trans_eq (h₀ i))
  · exact fun hx i y => (h i y).trans_le ((hx y).trans_eq (h₀ i).symm)

/-- **No gain.** In a symmetric equilibrium with costs, the expected payoff of each mobile is
zero. -/
theorem expectedPayoff_eq_zero [Nontrivial N] (hc : StrictMono c) (hc₀ : c 0 = 0)
    (hc₁ : c (Fin.last n) < 1)
    (h : (game N c).mixedExtension.IsNashEquilibrium (fun _ => x)) (i : N) :
    (game N c).expectedPayoff (fun _ => x) i = 0 := by
  have hk : Fintype.card N - 1 ≠ 0 := (Nat.sub_pos_of_lt Fintype.one_lt_card).ne'
  have h₁ := isNashEquilibrium_mixedExtension_iff.1 h
  rw [← groupPayoff_eq_zero hk hc hc₀ hc₁ h₁]
  have h₂ := iConvexComb_payoff_toClassGame (G := game N c) (fun _ => x) i x
  refine Eq.trans ?_ (h₂.symm.trans (iConvexComb_congr fun a _ => expectedPayoff_deviate c x i a))
  exact congrArg (fun μ => (game N c).expectedPayoff μ i)
    (deviate_eq_self (G := (game N c).mixedExtension) (fun _ => x) i).symm

end Finite

/-! ### Evolution -/

/-- The share of the levels below the number `i`. -/
private def cum (x : StdSimplex ℝ (Fin (n + 1))) (i : ℕ) : ℝ :=
  ∑ b : Fin (n + 1), if b.val < i then x.weights b else 0

private theorem cum_eq_below (x : StdSimplex ℝ (Fin (n + 1))) (a : Fin (n + 1)) :
    cum x a = below x a := by
  rw [cum, below, ← Finset.sum_filter]
  exact Finset.sum_congr (by ext; simp) fun _ _ => rfl

private theorem cum_zero (x : StdSimplex ℝ (Fin (n + 1))) : cum x 0 = 0 := by simp [cum]

private theorem cum_last (x : StdSimplex ℝ (Fin (n + 1))) : cum x (n + 1) = 1 := by
  simp only [cum, Fin.is_lt, ite_true]
  exact StdSimplex.total_of_fintype x

private theorem cum_mono (x : StdSimplex ℝ (Fin (n + 1))) : Monotone (cum x) := by
  refine fun i j h => Finset.sum_le_sum fun b _ => ?_
  split_ifs with h₁ h₂
  · rfl
  · exact absurd (h₁.trans_le h) h₂
  · exact x.weights_nonneg b
  · rfl

private theorem cum_succ_sub (x : StdSimplex ℝ (Fin (n + 1))) (a : Fin (n + 1)) :
    cum x (a + 1) - cum x a = x.weights a := by
  rw [cum, cum, ← Finset.sum_sub_distrib, Finset.sum_eq_single a]
  · simp
  · intro b _ hb
    have : b.val ≠ a.val := fun h => hb (Fin.ext h)
    by_cases h : b.val < a.val
    · simp [h, h.trans (Nat.lt_succ_self _)]
    · rw [ite_eq_right h, ite_eq_right (by omega), sub_self]
  · simp

/-- Two sequences `p` and `q` grow from `0` to the same number. If the moves `d` of their difference
are weighted with the difference of the powers, then the sum is negative. -/
private theorem sum_mul_pow_sub_neg {p q : ℕ → ℝ} {m : ℕ} (hk : k ≠ 0) (hp : Monotone p)
    (hq : Monotone q) (hp₀ : p 0 = 0) (hq₀ : q 0 = 0) (hm : p m = q m)
    (hne : ∃ i ≤ m, p i ≠ q i) :
    ∑ i ∈ Finset.range m, (p (i + 1) - q (i + 1) - (p i - q i)) * (p i ^ k - q i ^ k) < 0 := by
  have hp' (i : ℕ) : 0 ≤ p i := hp₀ ▸ hp i.zero_le
  have hq' (i : ℕ) : 0 ≤ q i := hq₀ ▸ hq i.zero_le
  -- The slope `h i` of the power between `q i` and `p i` grows with `i`.
  let h (i : ℕ) : ℝ := ∑ l ∈ Finset.range k, p i ^ l * q i ^ (k - 1 - l)
  have hh (i : ℕ) : h i * (p i - q i) = p i ^ k - q i ^ k := geom_sum₂_mul _ _ _
  have hh₀ (i : ℕ) : 0 ≤ h i :=
    Finset.sum_nonneg fun l _ => mul_nonneg (pow_nonneg (hp' i) _) (pow_nonneg (hq' i) _)
  have hmono (i : ℕ) : h i ≤ h (i + 1) := Finset.sum_le_sum fun l _ =>
    mul_le_mul (pow_le_pow_left₀ (hp' i) (hp i.le_succ) _)
      (pow_le_pow_left₀ (hq' i) (hq i.le_succ) _) (pow_nonneg (hq' i) _) (pow_nonneg (hp' _) _)
  let T (i : ℕ) : ℝ := h i * (p i - q i) ^ 2 / 2
  let r (i : ℕ) : ℝ := h i * (p (i + 1) - q (i + 1) - (p i - q i)) ^ 2 / 2 +
    (h (i + 1) - h i) * (p (i + 1) - q (i + 1)) ^ 2 / 2
  have hr (i : ℕ) : 0 ≤ r i := by
    have h₁ := hh₀ i
    have h₂ := sub_nonneg.2 (hmono i)
    positivity
  have hterm (i : ℕ) : (p (i + 1) - q (i + 1) - (p i - q i)) * (p i ^ k - q i ^ k) =
      T (i + 1) - T i - r i := by
    rw [← hh]
    simp only [T, r]
    ring
  rw [Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_sub_distrib, Finset.sum_range_sub]
  have hT₀ : T 0 = 0 := by simp [T, hp₀, hq₀]
  have hTm : T m = 0 := by simp [T, hm]
  rw [hT₀, hTm, sub_zero, zero_sub, neg_lt_zero]
  refine lt_of_le_of_ne (Finset.sum_nonneg fun i _ => hr i) fun h₀ => ?_
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hr i).1 h₀.symm
  obtain ⟨i, him, hi⟩ := hne
  refine hi ?_
  -- If the sum were zero, then the sequences would be equal, one number after the other.
  induction i with
  | zero => rw [hp₀, hq₀]
  | succ i ih =>
    have heq : p i = q i := by
      by_contra hc
      exact hc (ih (by omega) hc)
    have h₁ := hzero i (Finset.mem_range.2 (by omega))
    have h₂ := hh₀ i
    have h₃ := sub_nonneg.2 (hmono i)
    have h₄ : h (i + 1) * (p (i + 1) - q (i + 1)) ^ 2 = 0 := by
      simp only [r, heq, sub_self, sub_zero] at h₁
      linarith
    rcases mul_eq_zero.1 h₄ with h₅ | h₅
    · -- Then both numbers are zero.
      have h₆ := (Finset.sum_eq_zero_iff_of_nonneg fun l _ =>
        mul_nonneg (pow_nonneg (hp' (i + 1)) _) (pow_nonneg (hq' (i + 1)) _)).1 h₅
      have h₇ := h₆ (k - 1) (Finset.mem_range.2 (by omega))
      have h₈ := h₆ 0 (Finset.mem_range.2 (by omega))
      simp only [Nat.sub_self, pow_zero, mul_one, one_mul, Nat.sub_zero] at h₇ h₈
      rw [eq_zero_of_pow_eq_zero h₇, eq_zero_of_pow_eq_zero h₈]
    · exact sub_eq_zero.1 (eq_zero_of_pow_eq_zero h₅)

/-- **Each move becomes less attractive after the move.** This holds for any number `k ≥ 1` of other
mobiles and for all costs. -/
theorem isStrictlyContractive_population (hk : k ≠ 0) (c : Fin (n + 1) → ℝ) :
    (population k c).IsStrictlyContractive := by
  intro x y hxy
  have h₁ : (population k c).groupPayoff y y - (population k c).groupPayoff x y -
      ((population k c).groupPayoff y x - (population k c).groupPayoff x x) =
        ∑ i ∈ Finset.range (n + 1), (cum y (i + 1) - cum x (i + 1) - (cum y i - cum x i)) *
          (cum y i ^ k - cum x i ^ k) := by
    rw [← Fin.sum_univ_eq_sum_range (fun i => (cum y (i + 1) - cum x (i + 1) -
      (cum y i - cum x i)) * (cum y i ^ k - cum x i ^ k))]
    simp only [PopulationGame.groupPayoff_eq_sum, population, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← cum_succ_sub y, ← cum_succ_sub x, cum_eq_below, cum_eq_below]
    ring
  rw [← sub_neg, h₁]
  refine sum_mul_pow_sub_neg hk (cum_mono y) (cum_mono x) (cum_zero y) (cum_zero x)
    ((cum_last y).trans (cum_last x).symm) ?_
  by_contra! h
  refine hxy (StdSimplex.weights_inj.1 (Finsupp.ext fun a => ?_))
  rw [← cum_succ_sub, ← cum_succ_sub, h _ (by omega), h _ (by omega)]

private theorem continuous_payoff (c : Fin (n + 1) → ℝ) (a : Fin (n + 1)) :
    Continuous fun x => (population k c).payoff x a :=
  ((continuous_finsetSum _ fun b _ => StdSimplex.continuous_weights_apply ℝ b).pow k).sub
    continuous_const

/-- **The replicator dynamics find the equilibrium.** Each mobile meets `k ≥ 1` other mobiles at
random. The only equilibrium state is globally evolutionarily stable, and each path that uses all
levels at the start converges to it. This holds for all costs. -/
theorem exists_forall_tendsto (hk : k ≠ 0) (c : Fin (n + 1) → ℝ) :
    ∃ p, (∀ x, (population k c).IsNashEquilibrium x ↔ x = p) ∧
      (population k c).IsGloballyEvolutionarilyStable p ∧
      ∀ x, (population k c).IsReplicatorSolution x → (∀ a, 0 < (x 0).weights a) →
        Tendsto x atTop (𝓝 p) := by
  have h := isStrictlyContractive_population hk c
  obtain ⟨p, hp, hlim⟩ := h.exists_forall_tendsto (continuous_payoff c)
  obtain ⟨q, _, hq⟩ := h.existsUnique_isNashEquilibrium (continuous_payoff c)
  exact ⟨p, fun x => ⟨fun hx => (hq x hx).trans (hq p hp).symm, fun hx => hx ▸ hp⟩,
    h.isGloballyEvolutionarilyStable hp, hlim⟩

/-! ### Two mobiles that meet at random -/

/-- The payoff of the level `a` against the level `b`. -/
@[expose] def duel (c : Fin (n + 1) → ℝ) (a b : Fin (n + 1)) : ℝ := (if b < a then 1 else 0) - c a

/-- If two mobiles meet at random, then this is the population game with `k = 1`. -/
theorem matching_duel (c : Fin (n + 1) → ℝ) :
    PopulationGame.matching (duel c) = population 1 c := by
  simp only [PopulationGame.matching, population, PopulationGame.mk.injEq]
  funext x a
  rw [iConvexComb_eq_univ_sum]
  simp only [duel, mul_sub, mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib, pow_one, below]
  rw [← Finset.sum_mul, StdSimplex.total_of_fintype, one_mul, ← Finset.sum_filter]
  congr 1
  exact Finset.sum_congr (by ext; simp) fun _ _ => rfl

end

end GameTheoryLib.Examples.PowerCapture
