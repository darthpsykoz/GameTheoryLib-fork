module

public import GameTheoryLib.Repeated.IncompleteInformation.Reputation

import GameTheoryLib.MathlibExtras.StdSimplex
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# An honest shop

A shop meets a new customer at each date. The shop chooses between good work (`true`) and bad work
(`false`), and the customer chooses between a large order (`true`) and a small order (`false`) at
the same time. Good work costs the shop `1`, and a large order brings it `2`. A customer only wants
a large order if good work has the probability `1 / 2` or more.

* If the customers know that the shop only wants a large payoff, then there is an equilibrium with
  bad work and small orders at each date. The shop gets `1`, for any discount factor
  (`isNashEquilibrium_bad`).
* If the shop may be honest and always do good work, with any positive probability, then a patient
  shop gets almost `2` in each equilibrium (`le_longPayoff`), as if it could promise good work.
* There is an equilibrium with good work and large orders at each date, if the discount factor is at
  least `1 / 2` (`isNashEquilibrium_good`). Then the shop gets exactly `2`.

This is the product-choice game.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), Figure 15.1.1 and
Example 15.3.1.
-/

namespace GameTheoryLib.Examples.HonestShop

public section

open Convexity MathlibExtras VectorGame ReputationGame

/-- The payoffs of the shop and of the customers. The set `Ω` has the types of the shop. -/
@[expose] def game {Ω : Type*} (p : StdSimplex ℝ Ω) : ReputationGame Ω Bool Bool where
  payoff u w := (if w then 2 else 0) + if u then 0 else 1
  shortPayoff u w := if u then (if w then 3 else 2) else if w then 0 else 1
  prior := p

private theorem total_bool (α : StdSimplex ℝ Bool) : α.weights true + α.weights false = 1 := by
  have := α.total
  rwa [Finsupp.sum_fintype _ _ fun _ => rfl, Fintype.sum_bool] at this

private theorem abs_le_three {Ω : Type*} (p : StdSimplex ℝ Ω) {δ : ℝ} (hδ : 0 ≤ δ) (hδ' : δ < 1)
    (a : Bool × Bool) : |(1 - δ) * (game p).payoff a.1 a.2| ≤ 3 := by
  rw [abs_le]
  rcases a with ⟨_ | _, _ | _⟩ <;> simp [game] <;> constructor <;> linarith

/-- If good work has a probability of more than `1 / 2`, then the customer wants a large order. -/
theorem eq_true_of_isBestReply {Ω : Type*} {p : StdSimplex ℝ Ω} {α : StdSimplex ℝ Bool}
    (hα : 1 / 2 < α.weights true) {w : Bool} (hw : (game p).IsBestReply α w) : w = true := by
  by_contra h
  rw [Bool.not_eq_true] at h
  subst h
  have h₁ := hw true
  simp only [iConvexComb_eq_univ_sum, Fintype.sum_bool, game] at h₁
  norm_num at h₁
  linarith [total_bool α]

/-- **The reputation of the shop.** Let the shop be honest with the probability `μ > 0`. In each
equilibrium, a shop that only wants a large payoff gets at least `2 * δ ^ k`, where `k` is the
logarithm of `1 / μ` to the base `2`. The shop can have any other types.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), Proposition 15.3.1 and
Example 15.3.1. -/
theorem le_longPayoff {Ω : Type*} {p : StdSimplex ℝ Ω} {ω₀ ω : Ω} (hp : 0 < p.weights ω) {δ : ℝ}
    (hδ : 0 < δ) (hδ' : δ < 1) {σ : Ω → Strategy Bool Bool Bool} {τ : Strategy Bool Bool Bool}
    (hω : σ ω = always true) (hE : (game p).IsNashEquilibrium δ ω₀ σ τ) :
    2 * δ ^ (Real.log (1 / p.weights ω) / Real.log 2) ≤ (game p).longPayoff δ (σ ω₀) τ := by
  have h := (game p).le_longPayoff_always hδ hδ' hω hp hE.1 (ζ := 1 / 2) (by norm_num)
    (by norm_num) (v := 2) (m := 0) (by norm_num)
    (fun α hα w hw => by simp [eq_true_of_isBestReply hα hw, game])
    (fun w => by cases w <;> simp [game])
  have hk : Real.log ((game p).prior.weights ω) / Real.log (1 / 2) =
      Real.log (1 / p.weights ω) / Real.log 2 := by
    simp [game, Real.log_inv, div_neg, neg_div]
  rw [hk] at h
  linarith [hE.2 (always true)]

/-- **Without honest shops**, bad work and small orders at each date are an equilibrium, and the
shop only gets `1`.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), Example 15.3.1. -/
theorem isNashEquilibrium_bad (p : StdSimplex ℝ Unit) {δ : ℝ} (hδ : 0 ≤ δ) (hδ' : δ < 1) :
    (game p).IsNashEquilibrium δ () (fun _ => always false) (always false) ∧
      (game p).longPayoff δ (always false) (always false) = 1 := by
  have hpay : (game p).longPayoff δ (always false) (always false) = 1 := by
    refine Trajectory.expectedSum_eq _ (W := fun _ _ => 1) (R := 3) (B := 1) hδ hδ'
      (fun _ _ a => abs_le_three p hδ hδ' a) (by simp) fun t h => ?_
    rw [playDist_average]
    simp [always, game]
  refine ⟨⟨fun t h _ w hw w' => ?_, fun ρ => ?_⟩, hpay⟩
  · have hw : w = false := by
      by_contra h₁
      exact hw (by simp [always, Ne.symm h₁])
    subst hw
    refine iConvexComb_mono fun _ _ => mul_le_mul_of_nonneg_left ?_ (likelihood_nonneg _ h)
    cases w' <;> simp [always, game]
  · rw [hpay]
    refine Trajectory.expectedSum_le _ (W := fun _ _ => 1) (R := 3) (B := 1) hδ hδ'
      (fun _ _ a => abs_le_three p hδ hδ' a) (by simp) fun t h => ?_
    rw [playDist_average]
    refine (iConvexComb_mono (g := fun _ => 1) fun u _ => ?_).trans_eq (iConvexComb_const _ _)
    cases u <;> simp [always, game]
    linarith

/-! ### An equilibrium with good work -/

/-- All earlier work was good, and all earlier orders were large. -/
@[expose] def Trust {t : ℕ} (h : Fin t → Bool × Bool) : Prop := ∀ i, h i = (true, true)

open Classical in
/-- Choose `true` as long as both sides did so. -/
@[expose] noncomputable def grim : Strategy Bool Bool Bool :=
  fun _ h => .single (if Trust h then true else false)

private theorem trust_snoc {t : ℕ} (h : Fin t → Bool × Bool) (a : Bool × Bool) :
    Trust (Fin.snoc h a : Fin (t + 1) → Bool × Bool) ↔ Trust h ∧ a = (true, true) := by
  simp [Trust, Fin.forall_fin_succ']

/-- If the customers trust the shop and the work was always good, then all orders were large. -/
private theorem trust_of_reached :
    ∀ {t : ℕ} {h : Fin t → Bool × Bool}, Reached grim h → (∀ i, (h i).1 = true) → Trust h
  | 0, _, _, _ => fun i => i.elim0
  | t + 1, h, hr, hu => by
    obtain ⟨hr, h₁⟩ := hr
    have ht : Trust (Fin.init h) := trust_of_reached hr fun i => hu (Fin.castSucc i)
    have h₂ : (h (Fin.last t)).2 = true := by
      by_contra h₃
      exact h₁ (by simp [grim, ht, h₃])
    rw [← Fin.snoc_init_self h, trust_snoc]
    exact ⟨ht, Prod.ext (hu _) h₂⟩

private theorem likelihood_always_eq_zero :
    ∀ {t : ℕ} {h : Fin t → Bool × Bool}, ¬ (∀ i, (h i).1 = true) → likelihood (always true) h = 0
  | 0, _, hu => (hu fun i => i.elim0).elim
  | t + 1, h, hu => by
    rw [Fin.forall_fin_succ', not_and_or] at hu
    rcases hu with hu | hu
    · have h₁ : likelihood (always true) (Fin.init h) = 0 := likelihood_always_eq_zero hu
      simp [likelihood, h₁]
    · simp [likelihood, always, hu]

/-- The honest shop (`true`) always does good work, and the normal shop (`false`) does good work
as long as the customers place large orders. -/
@[expose] noncomputable def shop (ω : Bool) : Strategy Bool Bool Bool :=
  if ω then always true else grim

/-- **Good work and large orders** at each date are an equilibrium, if the discount factor is at
least `1 / 2`. The shop gets `2`, for any probability of an honest shop.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), Example 15.3.1. -/
theorem isNashEquilibrium_good (p : StdSimplex ℝ Bool) {δ : ℝ} (hδ : 1 / 2 ≤ δ) (hδ' : δ < 1) :
    (game p).IsNashEquilibrium δ false shop grim ∧
      (game p).longPayoff δ (shop false) grim = 2 := by
  classical
  have hδ₀ : 0 ≤ δ := by linarith
  let V (t : ℕ) (h : Fin t → Bool × Bool) : ℝ := if Trust h then 2 else 1
  have hV (t : ℕ) (h : Fin t → Bool × Bool) : |V t h| ≤ 2 := by
    simp only [V]
    split_ifs <;> norm_num
  have hV₀ : V 0 Fin.elim0 = 2 := ite_eq_left fun i => i.elim0
  have hpay : (game p).longPayoff δ (shop false) grim = 2 := by
    rw [← hV₀]
    refine Trajectory.expectedSum_eq _ (R := 3) (B := 2) hδ₀ hδ'
      (fun _ _ a => abs_le_three p hδ₀ hδ' a) hV fun t h => ?_
    rw [playDist_average]
    by_cases ht : Trust h <;> simp [shop, grim, V, game, trust_snoc, ht]; ring
  refine ⟨⟨fun t h hr w hw w' => ?_, fun ρ => ?_⟩, hpay⟩
  · have hw : w = if Trust h then true else false := by
      by_contra h₁
      exact hw (by simp only [grim, StdSimplex.weights_single, Finsupp.single_apply]
                   exact ite_eq_right (Ne.symm h₁))
    by_cases ht : Trust h
    · rw [ite_eq_left ht] at hw
      subst hw
      refine iConvexComb_mono fun ω _ => mul_le_mul_of_nonneg_left ?_ (likelihood_nonneg _ h)
      cases ω <;> cases w' <;> simp [shop, always, grim, ht, game] <;> norm_num
    · rw [ite_eq_right ht] at hw
      subst hw
      refine iConvexComb_mono fun ω _ => ?_
      cases ω
      · refine mul_le_mul_of_nonneg_left ?_ (likelihood_nonneg _ h)
        cases w' <;> simp [shop, grim, ht, game]
      · have h₁ : likelihood (shop true) h = 0 :=
          likelihood_always_eq_zero fun hu => ht (trust_of_reached hr hu)
        simp [h₁]
  · rw [hpay, ← hV₀]
    refine Trajectory.expectedSum_le _ (R := 3) (B := 2) hδ₀ hδ'
      (fun _ _ a => abs_le_three p hδ₀ hδ' a) hV fun t h => ?_
    rw [playDist_average]
    refine (iConvexComb_mono (g := fun _ => V t h) fun u _ => ?_).trans_eq (iConvexComb_const _ _)
    by_cases ht : Trust h <;> cases u <;> simp [grim, V, game, trust_snoc, ht] <;> linarith

end

end GameTheoryLib.Examples.HonestShop
