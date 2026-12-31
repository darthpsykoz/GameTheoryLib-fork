module

public import GameTheoryLib.MathlibExtras.Mixture
public import GameTheoryLib.MathlibExtras.StdSimplex
public import GameTheoryLib.NormalForm.WeaklyAcyclic

import GameTheoryLib.MathlibExtras.DriftBound
import GameTheoryLib.MathlibExtras.EmpiricalLaw
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Data.Fintype.Lattice
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Learning by experiments

Each player remembers an action and a payoff. In each step, a player mostly repeats this action, but
sometimes tries another one. If this gives more than the remembered payoff, then the player
remembers the new action. The players need not know the game or see the actions of the others.

Let the game be finite and weakly acyclic, and let `ε` be the probability of an experiment. We show
that the players play a pure Nash equilibrium in a share of at least `1 - K * (ε + 1 / (ε * T))` of
the first `T` steps on average. The number `K` depends only on the game.

The proof uses a function that goes down on average until the players are at an equilibrium. One
experiment can bring them closer to an equilibrium. But to leave an equilibrium, they need two
experiments in the same step or in two steps in a row.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), §6.3.
-/

namespace GameTheoryLib.StrategicGame

public section

open Convexity MathlibExtras

variable {N : Type*} [DecidableEq N] {G : StrategicGame N ℝ}

section Defs

variable (G)

/-- The profile in a step: the player `i` tries the action `a` if `e i = some a`, and repeats the
remembered action if `e i = none`. -/
@[expose] def tryOut {G : StrategicGame N ℝ} (σ : G.Profile) (e : ∀ i, Option (G.strategy i)) :
    G.Profile := fun i => (e i).getD (σ i)

/-- What the players remember after a step with the experiments `e`. A player takes the new action
if it gives more than the remembered payoff. A player without an experiment remembers the new
payoff. All other players do not change what they remember. -/
@[expose] noncomputable def remember (e : ∀ i, Option (G.strategy i))
    (x : G.Profile × (N → ℝ)) : G.Profile × (N → ℝ) :=
  open Classical in
  (fun i => if x.2 i < G.payoff (tryOut x.1 e) i then tryOut x.1 e i else x.1 i,
    fun i => if e i = none ∨ x.2 i < G.payoff (tryOut x.1 e) i then G.payoff (tryOut x.1 e) i
      else x.2 i)

variable [Fintype N]

/-- One player makes an experiment with the probability `ε`. Then all actions have the same
probability. The number `ε` has to be between zero and one. -/
@[expose] noncomputable def uniformExperiment (A : Type*) [Fintype A] [Nonempty A] (ε : ℝ) :
    StdSimplex ℝ (Option A) :=
  mix (.single none) (StdSimplex.barycenter.map some) ε

/-- The law of what the players remember after `t` steps. In each step, the laws `q i` draw the
experiments of the players independently. -/
@[expose] noncomputable def experimentLaw (q : ∀ i, StdSimplex ℝ (Option (G.strategy i)))
    (x : G.Profile × (N → ℝ)) (t : ℕ) : StdSimplex ℝ (G.Profile × (N → ℝ)) :=
  (fun p : StdSimplex ℝ (G.Profile × (N → ℝ)) =>
    p.iConvexComb fun y => (independentProduct q).map fun e => G.remember e y)^[t] (.single x)

/-- The probability that the profile in the step after `t` steps is a pure Nash equilibrium. -/
@[expose] noncomputable def equilibriumChance (q : ∀ i, StdSimplex ℝ (Option (G.strategy i)))
    (x : G.Profile × (N → ℝ)) (t : ℕ) : ℝ :=
  (G.experimentLaw q x t).iConvexComb fun y =>
    eventWeight (independentProduct q) {e | G.IsNashEquilibrium (tryOut y.1 e)}

end Defs

/-- After `n` improvements, the players can be at an equilibrium. -/
private def Reaches (G : StrategicGame N ℝ) : ℕ → G.Profile → Prop
  | 0 => G.IsNashEquilibrium
  | n + 1 => fun σ => ∃ τ, G.Improves σ τ ∧ Reaches G n τ

/-- In a finite weakly acyclic game, each profile has a number of steps to an equilibrium. -/
private theorem IsWeaklyAcyclic.exists_rank [Finite G.Profile] (h : G.IsWeaklyAcyclic) :
    ∃ (ρ : G.Profile → ℕ) (R : ℕ), (∀ σ, ρ σ = 0 → G.IsNashEquilibrium σ) ∧ (∀ σ, ρ σ ≤ R) ∧
      ∀ σ, ρ σ ≠ 0 → ∃ τ, G.Improves σ τ ∧ ρ τ < ρ σ := by
  classical
  have hS (σ : G.Profile) : ∃ n, Reaches G n σ := by
    obtain ⟨τ, hτ, hp⟩ := h σ
    induction hp using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨0, hτ⟩
    | head h₁ _ ih =>
      obtain ⟨n, hn⟩ := ih
      exact ⟨n + 1, _, h₁, hn⟩
  let ρ (σ : G.Profile) : ℕ := Nat.find (hS σ)
  obtain ⟨R, hR⟩ := (Set.finite_range ρ).bddAbove
  refine ⟨ρ, R, fun σ hσ => ?_, fun σ => hR ⟨σ, rfl⟩, fun σ hσ => ?_⟩
  · have hs : Reaches G (ρ σ) σ := Nat.find_spec (hS σ)
    rwa [hσ] at hs
  · have hs : Reaches G (ρ σ) σ := Nat.find_spec (hS σ)
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hσ
    rw [hn] at hs
    obtain ⟨τ, h₁, hτ⟩ := hs
    exact ⟨τ, h₁, hn ▸ Nat.lt_succ_of_le (Nat.find_min' (hS τ) hτ)⟩

section Experiments

variable {σ : G.Profile} {v : N → ℝ} {e : ∀ i, Option (G.strategy i)}

omit [DecidableEq N] in
private theorem tryOut_of_none (h : ∀ i, e i = none) : tryOut σ e = σ := by
  funext i
  simp [tryOut, h]

omit [DecidableEq N] in
/-- Without experiments, only the remembered payoffs change. -/
private theorem remember_of_none (h : ∀ i, e i = none) :
    G.remember e (σ, v) = (σ, G.payoff σ) := by
  simp [remember, tryOut_of_none h, h]

private theorem tryOut_of_one {i : N} (h : ∀ j ≠ i, e j = none) :
    tryOut σ e = deviate σ i ((e i).getD (σ i)) := by
  funext j
  rcases eq_or_ne j i with rfl | hj
  · simp [tryOut]
  · simp [tryOut, h j hj, deviate, hj]

/-- At an equilibrium with correct memories, one experiment does not change the actions. -/
private theorem remember_fst_of_one (hσ : G.IsNashEquilibrium σ) {i : N}
    (h : ∀ j ≠ i, e j = none) : (G.remember e (σ, G.payoff σ)).1 = σ := by
  funext j
  rcases eq_or_ne j i with rfl | hj
  · have := hσ j ((e j).getD (σ j))
    simp [remember, tryOut_of_one h, this.not_gt]
  · simp [remember, tryOut, h j hj]

/-- A successful experiment of one player. -/
private theorem remember_of_improves {i : N} {a : G.strategy i} (hi : e i = some a)
    (h : ∀ j ≠ i, e j = none) (ha : G.payoff σ i < G.payoff (deviate σ i a) i) :
    G.remember e (σ, G.payoff σ) = (deviate σ i a, G.payoff (deviate σ i a)) := by
  have ht : tryOut σ e = deviate σ i a := by rw [tryOut_of_one h, hi, Option.getD_some]
  refine Prod.ext (funext fun j => ?_) (funext fun j => ?_)
  · rcases eq_or_ne j i with rfl | hj
    · simp [remember, ht, ha]
    · simp [remember, ht, deviate, hj]
  · rcases eq_or_ne j i with rfl | hj
    · simp [remember, ht, ha]
    · simp [remember, ht, h j hj]

variable [Fintype N] {q : ∀ i, StdSimplex ℝ (Option (G.strategy i))} {ε : ℝ}

private theorem eventWeight_le_one {ι : Type*} (p : StdSimplex ℝ ι) (s : Set ι) :
    eventWeight p s ≤ 1 := by
  refine (iConvexComb_mono (g := fun _ => 1) fun i _ => ?_).trans_eq (iConvexComb_const _ _)
  exact Set.indicator_le_self' (fun _ _ => zero_le_one) i

omit [DecidableEq N] [Fintype N] in
private theorem ite_none_le {i : N} (h : 1 - ε ≤ (q i).weights none) :
    ((q i).iConvexComb fun o => if o = none then (0 : ℝ) else 1) ≤ ε := by
  classical
  have h₁ : ((q i).iConvexComb fun o => (if o = none then (0 : ℝ) else 1)) =
      1 - (q i).iConvexComb fun o => if o = none then (1 : ℝ) else 0 := by
    rw [← iConvexComb_const (q i) (1 : ℝ), ← iConvexComb_sub]
    exact iConvexComb_congr fun o _ => by split_ifs <;> simp
  rw [h₁, iConvexComb_ite]
  linarith

/-- The probability of at least one experiment is at most `n * ε`. -/
private theorem some_le (hq : ∀ i, 1 - ε ≤ (q i).weights none) :
    ((independentProduct q).iConvexComb fun e => if ∀ i, e i = none then (0 : ℝ) else 1) ≤
      Fintype.card N * ε := by
  classical
  let f (i : N) (o : Option (G.strategy i)) : ℝ := if o = none then 0 else 1
  have h₀ (i : N) (o : Option (G.strategy i)) : 0 ≤ f i o := by simp only [f]; split_ifs <;> simp
  calc _ ≤ (independentProduct q).iConvexComb fun e => ∑ i, f i (e i) := by
        refine iConvexComb_mono fun e _ => ?_
        split_ifs with h
        · exact Finset.sum_nonneg fun i _ => h₀ i _
        · push Not at h
          obtain ⟨i, hi⟩ := h
          have h₁ : f i (e i) = 1 := by simp [f, hi]
          rw [← h₁]
          exact Finset.single_le_sum (f := fun i => f i (e i)) (fun i _ => h₀ i _)
            (Finset.mem_univ i)
    _ = ∑ i, (q i).iConvexComb (f i) := by
        rw [iConvexComb_finsetSum (independentProduct q) Finset.univ fun i e => f i (e i)]
        exact Finset.sum_congr rfl fun i _ => iConvexComb_independentProduct_apply q i (f i)
    _ ≤ ∑ _i : N, ε := Finset.sum_le_sum fun i _ => ite_none_le (hq i)
    _ = Fintype.card N * ε := by simp

/-- The probability of at least two experiments is at most `(n * ε) ^ 2`. -/
private theorem two_le (hε : 0 ≤ ε) (hq : ∀ i, 1 - ε ≤ (q i).weights none) :
    ((independentProduct q).iConvexComb fun e =>
      if ∃ i j, i ≠ j ∧ e i ≠ none ∧ e j ≠ none then (1 : ℝ) else 0) ≤
      (Fintype.card N * ε) ^ 2 := by
  classical
  let f (i : N) (o : Option (G.strategy i)) : ℝ := if o = none then 0 else 1
  have h₀ (i : N) (o : Option (G.strategy i)) : 0 ≤ f i o := by simp only [f]; split_ifs <;> simp
  let g (e : ∀ i, Option (G.strategy i)) (i j : N) : ℝ :=
    if i = j then 0 else f i (e i) * f j (e j)
  have hg (e) (i j : N) : 0 ≤ g e i j := by
    simp only [g]
    split_ifs
    exacts [le_rfl, mul_nonneg (h₀ _ _) (h₀ _ _)]
  calc _ ≤ (independentProduct q).iConvexComb fun e => ∑ i, ∑ j, g e i j := by
        refine iConvexComb_mono fun e _ => ?_
        split_ifs with h
        · obtain ⟨i, j, hij, hi, hj⟩ := h
          have h₁ : g e i j = 1 := by simp [g, f, hij, hi, hj]
          rw [← h₁]
          exact (Finset.single_le_sum (fun j _ => hg e i j) (Finset.mem_univ j)).trans
            (Finset.single_le_sum (f := fun i => ∑ j, g e i j)
              (fun i _ => Finset.sum_nonneg fun j _ => hg e i j) (Finset.mem_univ i))
        · exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hg e i j
    _ = ∑ i, ∑ j, (independentProduct q).iConvexComb fun e => g e i j := by
        rw [iConvexComb_finsetSum (independentProduct q) Finset.univ fun i e => ∑ j, g e i j]
        exact Finset.sum_congr rfl fun i _ =>
          iConvexComb_finsetSum (independentProduct q) Finset.univ fun j e => g e i j
    _ ≤ ∑ _i : N, ∑ _j : N, ε * ε := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        by_cases hij : i = j
        · simp only [g, hij, ite_true, iConvexComb_const]
          positivity
        · simp only [g, hij, ite_false]
          rw [iConvexComb_independentProduct_pair q (Ne.symm hij) fun a b => f i a * f j b]
          simp only [iConvexComb_const_mul]
          simp only [mul_comm (f _ _), iConvexComb_const_mul]
          exact mul_le_mul (ite_none_le (hq j)) (ite_none_le (hq i))
            ((iConvexComb_const (q i) (0 : ℝ)).symm.trans_le
              (iConvexComb_mono fun o _ => h₀ i o)) hε
    _ = (Fintype.card N * ε) ^ 2 := by simp; ring

/-- The probability that only the player `i` makes an experiment, with the action `a`. -/
private theorem le_only {c : ℝ} (hε : 0 ≤ ε) (hε₁ : ε ≤ 1)
    (hε₂ : Fintype.card N * ε ≤ 1 / 2) (hq : ∀ i, 1 - ε ≤ (q i).weights none) {i : N}
    {a : G.strategy i} (hi : c * ε ≤ (q i).weights (some a)) :
    c * ε / 2 ≤ (independentProduct q).weights (Function.update (fun _ => none) i (some a)) := by
  rw [independentProduct_weights, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    Function.update_self]
  have h₁ : (1 - ε) ^ Fintype.card N ≤ ∏ j ∈ Finset.univ.erase i,
      (q j).weights (Function.update (fun _ => none) i (some a) j) := by
    calc (1 - ε) ^ Fintype.card N ≤ (1 - ε) ^ (Finset.univ.erase i).card :=
          pow_le_pow_of_le_one (by linarith) (by linarith) (Finset.card_le_univ _)
      _ = ∏ _j ∈ Finset.univ.erase i, (1 - ε) := by simp
      _ ≤ _ := by
          refine Finset.prod_le_prod₀ (fun _ _ => by linarith) fun j hj => ?_
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
          exact hq j
  have h₂ : 1 / 2 ≤ (1 - ε) ^ Fintype.card N := by
    have := one_add_mul_le_pow (a := -ε) (by linarith) (Fintype.card N)
    rw [← sub_eq_add_neg] at this
    linarith
  calc c * ε / 2 = c * ε * (1 / 2) := by ring
    _ ≤ _ := mul_le_mul hi (h₂.trans h₁) (by norm_num) ((q i).weights_nonneg _)

end Experiments

section Main

variable [Fintype N] [∀ i, Finite (G.strategy i)]

private theorem exists_drift (h : G.IsWeaklyAcyclic) {c : ℝ} (hc : 0 < c) :
    ∃ L κ C : ℝ, 0 ≤ L ∧ 0 < κ ∧ 0 ≤ C ∧ ∀ (q : ∀ i, StdSimplex ℝ (Option (G.strategy i))) (ε : ℝ),
      0 < ε → ε ≤ 1 → Fintype.card N * ε ≤ 1 / 2 → (∀ i, 1 - ε ≤ (q i).weights none) →
      (∀ i a, c * ε ≤ (q i).weights (some a)) →
      ∃ V : G.Profile × (N → ℝ) → ℝ, (∀ x, 0 ≤ V x ∧ V x ≤ L) ∧
        ∀ x, ((independentProduct q).map fun e => G.remember e x).iConvexComb V +
          (open Classical in if x.2 = G.payoff x.1 ∧ G.IsNashEquilibrium x.1 then 0 else κ * ε) ≤
          V x + C * ε ^ 2 := by
  classical
  obtain ⟨ρ, R, hρ₀, hρR, hρ⟩ := h.exists_rank
  let n : ℝ := Fintype.card N
  have hn : 0 ≤ n := Nat.cast_nonneg _
  let β : ℝ := c / 2 / (2 * (c / 2 + n))
  have hβ₀ : 0 < β := by positivity
  have hβ : β * (2 * (c / 2 + n)) = c / 2 := div_mul_cancel₀ _ (by positivity)
  have hβ₁ : β ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  let L : ℝ := 2 * (n + 1)
  refine ⟨1 + L, min 1 (β ^ R * (c / 4)), L * n + n ^ 2, by positivity, by positivity,
    by positivity, fun q ε hε hε₁ hε₂ hq hq' => ?_⟩
  let g (σ : G.Profile) : ℝ := 1 - β ^ ρ σ
  have hg₀ (σ : G.Profile) : 0 ≤ g σ := sub_nonneg.2 (pow_le_one₀ hβ₀.le hβ₁)
  have hg₁ (σ : G.Profile) : g σ ≤ 1 := sub_le_self _ (pow_nonneg hβ₀.le _)
  let V (x : G.Profile × (N → ℝ)) : ℝ := g x.1 + if x.2 = G.payoff x.1 then 0 else L * ε
  have hLε : 0 ≤ L * ε := by positivity
  have hV₀ (x) : 0 ≤ V x := by
    simp only [V]
    split_ifs <;> linarith [hg₀ x.1]
  have hV₁ (x) : V x ≤ 1 + L * ε := by
    simp only [V]
    split_ifs <;> linarith [hg₁ x.1]
  refine ⟨V, fun x => ⟨hV₀ x, (hV₁ x).trans ?_⟩, ?_⟩
  · have : L * ε ≤ L * 1 := mul_le_mul_of_nonneg_left hε₁ (by positivity)
    linarith
  rintro ⟨σ, v⟩
  rw [iConvexComb_map]
  have hsome := some_le hq
  have hκ₁ : min 1 (β ^ R * (c / 4)) * ε ≤ ε := by
    simpa using mul_le_mul_of_nonneg_right (min_le_left 1 (β ^ R * (c / 4))) hε.le
  change _ ≤ n * ε at hsome
  change n * ε ≤ 1 / 2 at hε₂
  by_cases hv : v = G.payoff σ
  · subst hv
    have hVσ : V (σ, G.payoff σ) = g σ := by simp [V]
    by_cases hσ : G.IsNashEquilibrium σ
    · -- At an equilibrium, only two experiments can change the actions.
      have hbound (e : ∀ i, Option (G.strategy i)) : V (G.remember e (σ, G.payoff σ)) ≤
          g σ + (L * ε * (if ∀ i, e i = none then (0 : ℝ) else 1) +
            if ∃ i j, i ≠ j ∧ e i ≠ none ∧ e j ≠ none then (1 : ℝ) else 0) := by
        by_cases h₀ : ∀ i, e i = none
        · rw [remember_of_none h₀, hVσ, ite_eq_left h₀]
          split_ifs <;> simp
        · rw [ite_eq_right h₀, mul_one]
          split_ifs with h₂
          · linarith [hV₁ (G.remember e (σ, G.payoff σ)), hg₀ σ]
          · push Not at h₀ h₂
            obtain ⟨i, hi⟩ := h₀
            have h₁ := remember_fst_of_one hσ (e := e) (i := i) fun j hj => h₂ i j hj.symm hi
            simp only [V, h₁]
            split_ifs <;> linarith
      have hE := iConvexComb_mono (p := independentProduct q) fun e _ => hbound e
      simp only [iConvexComb_add, iConvexComb_const, iConvexComb_const_mul] at hE
      have htwo := two_le hε.le hq
      change _ ≤ (n * ε) ^ 2 at htwo
      have := mul_le_mul_of_nonneg_left hsome hLε
      rw [ite_eq_left ⟨rfl, hσ⟩, hVσ]
      linarith [show L * ε * (n * ε) + (n * ε) ^ 2 = (L * n + n ^ 2) * ε ^ 2 by ring]
    · -- One experiment brings the players closer to an equilibrium.
      obtain ⟨_, ⟨i, a, rfl, ha⟩, hlt⟩ := hρ σ fun h₀ => hσ (hρ₀ σ h₀)
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt hlt)
      let e₀ : ∀ i, Option (G.strategy i) := Function.update (fun _ => none) i (some a)
      have hgσ : g σ = 1 - β ^ k * β := by simp only [g, hk, pow_succ]
      have hgτ : g (deviate σ i a) ≤ 1 - β ^ k :=
        sub_le_sub_left (pow_le_pow_of_le_one hβ₀.le hβ₁ (by omega)) _
      have hβk : 0 < β ^ k := pow_pos hβ₀ k
      have hbound (e : ∀ i, Option (G.strategy i)) : V (G.remember e (σ, G.payoff σ)) ≤
          g σ + ((β ^ k * β + L * ε) * (if ∀ i, e i = none then (0 : ℝ) else 1) +
            if e = e₀ then -(β ^ k * (1 - β)) else 0) := by
        by_cases h₀ : ∀ i, e i = none
        · have hne : e ≠ e₀ := fun h => by
            have := h₀ i
            simp [h, e₀] at this
          rw [remember_of_none h₀, hVσ, ite_eq_left h₀, ite_eq_right hne]
          simp
        · rw [ite_eq_right h₀, mul_one]
          split_ifs with h₁
          · have : G.remember e (σ, G.payoff σ) = (deviate σ i a, G.payoff (deviate σ i a)) := by
              refine remember_of_improves ?_ (fun j hj => ?_) ha
              · simp [h₁, e₀]
              · simp [h₁, e₀, hj]
            have hVτ : V (deviate σ i a, G.payoff (deviate σ i a)) = g (deviate σ i a) := by
              simp [V]
            rw [this, hVτ, hgσ]
            nlinarith
          · rw [hgσ]
            linarith [hV₁ (G.remember e (σ, G.payoff σ))]
      have hE := iConvexComb_mono (p := independentProduct q) fun e _ => hbound e
      simp only [iConvexComb_add, iConvexComb_const, iConvexComb_const_mul, iConvexComb_ite] at hE
      have hone := le_only hε.le hε₁ hε₂ hq (hq' i a)
      have h₁ := mul_le_mul_of_nonneg_left hsome (show 0 ≤ β ^ k * β + L * ε by positivity)
      have h₂ := mul_le_mul_of_nonneg_right hone
        (show 0 ≤ β ^ k * (1 - β) from mul_nonneg hβk.le (sub_nonneg.2 hβ₁))
      have h₃ : min 1 (β ^ R * (c / 4)) * ε ≤ β ^ k * (c / 4) * ε := by
        refine mul_le_mul_of_nonneg_right ((min_le_right _ _).trans ?_) hε.le
        exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hβ₀.le hβ₁
          (by have := hρR σ; omega)) (by positivity)
      have h₄ : c * ε / 2 * (β ^ k * (1 - β)) - β ^ k * β * (n * ε) = β ^ k * (c / 4) * ε := by
        linear_combination (-(β ^ k * ε / 2)) * hβ
      rw [ite_eq_right fun h => hσ h.2, hVσ]
      have h₅ : 0 ≤ n ^ 2 * ε ^ 2 := by positivity
      linarith [show L * ε * (n * ε) = L * n * ε ^ 2 by ring,
        show (L * n + n ^ 2) * ε ^ 2 = L * n * ε ^ 2 + n ^ 2 * ε ^ 2 by ring]
  · -- Wrong memories are corrected in a step without experiments.
    have hbound (e : ∀ i, Option (G.strategy i)) : V (G.remember e (σ, v)) ≤
        g σ + (1 + L * ε) * (if ∀ i, e i = none then (0 : ℝ) else 1) := by
      split_ifs with h₀
      · rw [remember_of_none h₀]
        simp [V]
      · linarith [hV₁ (G.remember e (σ, v)), hg₀ σ]
    have hE := iConvexComb_mono (p := independentProduct q) fun e _ => hbound e
    simp only [iConvexComb_add, iConvexComb_const, iConvexComb_const_mul] at hE
    have h₁ := mul_le_mul_of_nonneg_left hsome (show 0 ≤ 1 + L * ε by positivity)
    have hVσ : V (σ, v) = g σ + L * ε := by simp [V, hv]
    rw [ite_eq_right fun h => hv h.1, hVσ]
    have h₂ : 0 ≤ n ^ 2 * ε ^ 2 := by positivity
    linarith [show (1 + L * ε) * (n * ε) = n * ε + L * n * ε ^ 2 by ring,
      show (L * n + n ^ 2) * ε ^ 2 = L * n * ε ^ 2 + n ^ 2 * ε ^ 2 by ring,
      show L * ε = 2 * (n * ε) + 2 * ε by ring, mul_nonneg hn hε.le]

omit [∀ i, Finite (G.strategy i)] in
/-- At a step after an equilibrium with correct memories, the players play an equilibrium unless
somebody makes an experiment. -/
private theorem le_equilibriumChance {q : ∀ i, StdSimplex ℝ (Option (G.strategy i))} {ε : ℝ}
    (hq : ∀ i, 1 - ε ≤ (q i).weights none) (x : G.Profile × (N → ℝ)) (t : ℕ) :
    1 - Fintype.card N * ε - (G.experimentLaw q x t).iConvexComb (fun y => open Classical in
      if y.2 = G.payoff y.1 ∧ G.IsNashEquilibrium y.1 then 0 else 1) ≤
      G.equilibriumChance q x t := by
  classical
  rw [equilibriumChance, ← iConvexComb_const (G.experimentLaw q x t) (1 - Fintype.card N * ε),
    ← iConvexComb_sub]
  refine iConvexComb_mono fun y _ => ?_
  have hsome := some_le hq
  have h₀ : 0 ≤ Fintype.card N * ε := by
    refine le_trans ?_ hsome
    refine (iConvexComb_const _ (0 : ℝ)).symm.trans_le (iConvexComb_mono fun e _ => ?_)
    split_ifs <;> simp
  split_ifs with h
  · have h₁ : 1 - (independentProduct q).iConvexComb (fun e =>
        if ∀ i, e i = none then (0 : ℝ) else 1) ≤
        eventWeight (independentProduct q) {e | G.IsNashEquilibrium (tryOut y.1 e)} := by
      have h₂ := iConvexComb_sub (independentProduct q) (fun _ => (1 : ℝ)) fun e =>
        if ∀ i, e i = none then (0 : ℝ) else 1
      rw [iConvexComb_const] at h₂
      rw [← h₂, eventWeight]
      refine iConvexComb_mono fun e _ => ?_
      split_ifs with he
      · rw [Set.indicator_of_mem (by simpa [tryOut_of_none he] using h.2), sub_zero]
      · rw [sub_self]
        exact Set.indicator_nonneg (fun _ _ => zero_le_one) _
    linarith
  · have : 0 ≤ eventWeight (independentProduct q) {e | G.IsNashEquilibrium (tryOut y.1 e)} :=
      (iConvexComb_const _ (0 : ℝ)).symm.trans_le
        (iConvexComb_mono fun e _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _)
    linarith

/-- **Rare experiments lead to equilibria.** In a finite weakly acyclic game, let each player make
an experiment with a probability of at most `ε`, and try each action with a probability of at least
`c * ε`. Then the expected number of steps without a pure Nash equilibrium in the first `T` steps is
at most `K * (ε * T + 1 / ε)`. The number `K` depends only on the game and on `c`.

Compare Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), Theorem 161,
where the share of the other steps is at most `ε`. This is false in general, see
`GameTheoryLib.Examples.NormalForm.KeepTrying`. -/
theorem IsWeaklyAcyclic.exists_le_sum_equilibriumChance (h : G.IsWeaklyAcyclic) {c : ℝ}
    (hc : 0 < c) : ∃ K, ∀ (q : ∀ i, StdSimplex ℝ (Option (G.strategy i))) (ε : ℝ), 0 < ε → ε ≤ 1 →
      (∀ i, 1 - ε ≤ (q i).weights none) → (∀ i a, c * ε ≤ (q i).weights (some a)) →
      ∀ x (T : ℕ), T - K * (ε * T + 1 / ε) ≤ ∑ t ∈ Finset.range T, G.equilibriumChance q x t := by
  classical
  obtain ⟨L, κ, C, hL, hκ, hC, hdrift⟩ := exists_drift h hc
  refine ⟨2 * Fintype.card N + (L + C) / κ, fun q ε hε hε₁ hq hq' x T => ?_⟩
  have hn : (0 : ℝ) ≤ Fintype.card N := Nat.cast_nonneg _
  have hT : (0 : ℝ) ≤ T := Nat.cast_nonneg _
  have h₁ : 0 ≤ (L + C) / κ * (ε * T + 1 / ε) := by positivity
  have h₂ : 0 ≤ 2 * Fintype.card N * (1 / ε) := by positivity
  by_cases hε₂ : Fintype.card N * ε ≤ 1 / 2
  · obtain ⟨V, hV, hdrift⟩ := hdrift q ε hε hε₁ hε₂ hq hq'
    let b (y : G.Profile × (N → ℝ)) : ℝ :=
      if y.2 = G.payoff y.1 ∧ G.IsNashEquilibrium y.1 then 0 else 1
    have hsum := sum_iterate_iConvexComb_le (b := fun y => κ * ε * b y) (fun y => (hV y).1)
      (fun y => by simpa only [b, mul_ite, mul_zero, mul_one] using hdrift y) (.single x) T
    simp only [iConvexComb_const_mul, ← Finset.mul_sum, iConvexComb_single] at hsum
    change κ * ε * ∑ t ∈ Finset.range T, (G.experimentLaw q x t).iConvexComb b ≤ _ at hsum
    have hle : ∑ t ∈ Finset.range T, (G.experimentLaw q x t).iConvexComb b ≤
        (L + C) / κ * (ε * T + 1 / ε) := by
      refine le_of_mul_le_mul_left (hsum.trans ?_) (mul_pos hκ hε)
      have h₃ : κ * ε * ((L + C) / κ * (ε * T + 1 / ε)) =
          L + T * (C * ε ^ 2) + (L * (ε ^ 2 * T) + C) := by field_simp; ring
      rw [h₃]
      have : 0 ≤ L * (ε ^ 2 * T) + C := by positivity
      linarith [(hV x).2]
    have hge := Finset.sum_le_sum fun t (_ : t ∈ Finset.range T) => le_equilibriumChance hq x t
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hge
    change _ - ∑ t ∈ Finset.range T, (G.experimentLaw q x t).iConvexComb b ≤ _ at hge
    have h₄ : 0 ≤ Fintype.card N * ε * T := by positivity
    linarith
  · have h₅ : 0 ≤ ∑ t ∈ Finset.range T, G.equilibriumChance q x t :=
      Finset.sum_nonneg fun t _ => (iConvexComb_const _ (0 : ℝ)).symm.trans_le
        (iConvexComb_mono fun y _ => (iConvexComb_const _ (0 : ℝ)).symm.trans_le
          (iConvexComb_mono fun e _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _))
    have h₆ := mul_le_mul_of_nonneg_right (not_le.1 hε₂).le hT
    linarith

end Main

section Uniform

/-- The probability of no experiment. -/
theorem uniformExperiment_none {A : Type*} [Fintype A] [Nonempty A] {ε : ℝ}
    (hε : ε ∈ Set.Icc (0 : ℝ) 1) : (uniformExperiment A ε).weights none = 1 - ε := by
  rw [uniformExperiment, weights_mix _ _ hε, StdSimplex.weights_map,
    Finsupp.mapDomain_of_notMem_range _ _ (by simp)]
  simp

/-- The probability to try the action `a`. -/
theorem uniformExperiment_some {A : Type*} [Fintype A] [Nonempty A] {ε : ℝ}
    (hε : ε ∈ Set.Icc (0 : ℝ) 1) (a : A) :
    (uniformExperiment A ε).weights (some a) = ε / Fintype.card A := by
  rw [uniformExperiment, weights_mix _ _ hε, StdSimplex.weights_map,
    Finsupp.mapDomain_apply_of_injective (Option.some_injective _)]
  simp [div_eq_mul_inv, StdSimplex.weights_barycenter_apply]

variable [Fintype N] [∀ i, Fintype (G.strategy i)] [∀ i, Nonempty (G.strategy i)]

/-- **Uniform experiments.** In a finite weakly acyclic game, let each player make an experiment
with the probability `ε`, and then choose each action with the same probability. Then the expected
number of steps without a pure Nash equilibrium in the first `T` steps is at most
`K * (ε * T + 1 / ε)`. -/
theorem IsWeaklyAcyclic.exists_le_sum_equilibriumChance_uniform (h : G.IsWeaklyAcyclic) :
    ∃ K, ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ x (T : ℕ), T - K * (ε * T + 1 / ε) ≤
      ∑ t ∈ Finset.range T,
        G.equilibriumChance (fun i => uniformExperiment (G.strategy i) ε) x t := by
  let m : ℝ := ∑ i, (Fintype.card (G.strategy i) : ℝ) + 1
  have hm₀ : 0 ≤ ∑ i, (Fintype.card (G.strategy i) : ℝ) :=
    Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hm : 0 < m := by positivity
  obtain ⟨K, hK⟩ := h.exists_le_sum_equilibriumChance (c := 1 / m) (by positivity)
  refine ⟨K, fun ε hε hε₁ => hK _ ε hε hε₁ (fun i => ?_) fun i a => ?_⟩
  · rw [uniformExperiment_none ⟨hε.le, hε₁⟩]
  · rw [uniformExperiment_some ⟨hε.le, hε₁⟩, one_div, inv_mul_eq_div]
    have hi : (0 : ℝ) < Fintype.card (G.strategy i) := Nat.cast_pos.2 Fintype.card_pos
    have : (Fintype.card (G.strategy i) : ℝ) ≤ m :=
      (Finset.single_le_sum (f := fun i => (Fintype.card (G.strategy i) : ℝ))
        (fun _ _ => Nat.cast_nonneg _) (Finset.mem_univ i)).trans
          (le_add_of_nonneg_right zero_le_one)
    exact div_le_div_of_nonneg_left hε.le hi this

/-- **The share of the equilibria is almost one.** In a finite weakly acyclic game, let `δ > 0`. If
the probability `ε` of an experiment is small enough, then the expected share of the steps with a
pure Nash equilibrium is at least `1 - δ` in the long run.

This corrects Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), Theorem
161, where `δ = ε`. -/
theorem IsWeaklyAcyclic.exists_forall_share_le (h : G.IsWeaklyAcyclic) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∃ T₀ : ℕ, ∀ T ≥ T₀, ∀ x, (1 - δ) * T ≤
      ∑ t ∈ Finset.range T,
        G.equilibriumChance (fun i => uniformExperiment (G.strategy i) ε) x t := by
  obtain ⟨K, hK⟩ := h.exists_le_sum_equilibriumChance_uniform
  have hK₀ : 0 < max K 1 := zero_lt_one.trans_le (le_max_right _ _)
  refine ⟨min 1 (δ / (2 * max K 1)), by positivity, fun ε hε hε₀ => ?_⟩
  obtain ⟨T₀, hT₀⟩ := exists_nat_ge (2 * max K 1 / (ε * δ))
  refine ⟨T₀, fun T hT x => le_trans ?_ (hK ε hε (hε₀.trans (min_le_left _ _)) x T)⟩
  have h₁ : ε * (2 * max K 1) ≤ δ :=
    (le_div_iff₀ (by positivity)).1 (hε₀.trans (min_le_right _ _))
  have h₂ : 2 * max K 1 / ε ≤ δ * T := by
    have h₃ := hT₀.trans (Nat.cast_le.2 hT)
    rw [← div_div, div_le_iff₀ hδ] at h₃
    linarith
  have h₄ : K * (ε * T + 1 / ε) ≤ max K 1 * (ε * T + 1 / ε) :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  have h₅ := mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg (α := ℝ) T)
  have h₆ : max K 1 * (ε * T + 1 / ε) = (ε * (2 * max K 1) * T + 2 * max K 1 / ε) / 2 := by ring
  linarith

end Uniform

end

end GameTheoryLib.StrategicGame
