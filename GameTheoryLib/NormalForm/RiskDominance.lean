module

public import GameTheoryLib.NormalForm.BestResponseEquivalence
public import Mathlib.Basic.Sign.Defs
public import Mathlib.Basic.Real.Basic

import GameTheoryLib.NormalForm.MixedStrategy
import Mathlib.Basic.Sign.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Which of two equilibria is less risky?

Two players have two actions each. Both pairs of equal actions are strict equilibria. Which one do
the players choose, if they are not sure about each other? Harsanyi and Selten compare the losses
of the players who leave an equilibrium alone. The equilibrium with the larger product of losses
risk-dominates the other one.

We prove that this is the same as a comparison of probabilities: how sure must the players be that
the other one follows, before they follow too? We also prove that three axioms determine the order.
-/

namespace GameTheoryLib

public section

open Convexity MathlibExtras

namespace TwoPlayerGame

open StrategicGame TwoPlayer

/-- The loss of the first player who leaves the equilibrium `(e, e)` alone. -/
@[expose] def loss₁ (G : TwoPlayerGame Bool Bool ℝ) (e : Bool) : ℝ :=
  G.payoff₁ e e - G.payoff₁ (!e) e

/-- The loss of the second player who leaves the equilibrium `(e, e)` alone. -/
@[expose] def loss₂ (G : TwoPlayerGame Bool Bool ℝ) (e : Bool) : ℝ :=
  G.payoff₂ e e - G.payoff₂ e (!e)

/-- Both pairs of equal actions are strict equilibria. -/
@[expose] def IsCoordination (G : TwoPlayerGame Bool Bool ℝ) : Prop :=
  ∀ e, 0 < G.loss₁ e ∧ 0 < G.loss₂ e

/-- The equilibrium `(e, e)` **risk-dominates** the other one: the product of the losses is larger.

Reference: van Damme, *Strategic Equilibrium* (2002), equation (5.5). -/
@[expose] def RiskDominates (G : TwoPlayerGame Bool Bool ℝ) (e : Bool) : Prop :=
  G.loss₁ (!e) * G.loss₂ (!e) < G.loss₁ e * G.loss₂ e

/-- The first player follows the equilibrium `(e, e)` if they believe with at least this
probability that the second player follows it.

Reference: van Damme, *Strategic Equilibrium* (2002), equation (5.3). -/
@[expose] noncomputable def threshold₁ (G : TwoPlayerGame Bool Bool ℝ) (e : Bool) : ℝ :=
  G.loss₁ (!e) / (G.loss₁ e + G.loss₁ (!e))

/-- The second player follows the equilibrium `(e, e)` if they believe with at least this
probability that the first player follows it. -/
@[expose] noncomputable def threshold₂ (G : TwoPlayerGame Bool Bool ℝ) (e : Bool) : ℝ :=
  G.loss₂ (!e) / (G.loss₂ e + G.loss₂ (!e))

/-- The game stays the same if the players change their roles and both actions change their names.
The battle of the sexes is an example. -/
@[expose] def IsSymmetric (G : TwoPlayerGame Bool Bool ℝ) : Prop :=
  ∀ a b, G.payoff₁ a b = G.payoff₂ (!b) (!a)

/-- The first equilibrium `(true, true)` gets better by `c` for one player. -/
@[expose] def improve (G : TwoPlayerGame Bool Bool ℝ) (i : TwoPlayer) (c : ℝ) :
    TwoPlayerGame Bool Bool ℝ where
  payoff₁ a b := G.payoff₁ a b + if i = .row ∧ a = true ∧ b = true then c else 0
  payoff₂ a b := G.payoff₂ a b + if i = .col ∧ a = true ∧ b = true then c else 0

/-- The order of Harsanyi and Selten. It is `1` if `(true, true)` risk-dominates, `-1` if
`(false, false)` risk-dominates, and `0` otherwise. -/
@[expose] noncomputable def riskOrder (G : TwoPlayerGame Bool Bool ℝ) : SignType :=
  SignType.sign (G.loss₁ true * G.loss₂ true - G.loss₁ false * G.loss₂ false)

/-- The axioms for a risk order `R`. The value `1` means that `(true, true)` dominates, `-1` means
that `(false, false)` dominates, and `0` means that none of them dominates.

* In a symmetric game in which the players prefer different equilibria, none of them dominates.
* If two games have the same mixed best responses, then the order is the same.
* If `(true, true)` gets better for one player, and was not dominated before, then it dominates.

Reference: van Damme, *Strategic Equilibrium* (2002), Section 5.2. -/
structure IsRiskOrder (R : TwoPlayerGame Bool Bool ℝ → SignType) : Prop where
  /-- No order in symmetric games with a conflict. -/
  symmetric : ∀ G, G.IsCoordination → G.IsSymmetric →
    G.payoff₁ true true ≠ G.payoff₁ false false → R G = 0
  /-- Only the best responses matter. -/
  invariant : ∀ G H, G.IsCoordination → H.IsCoordination →
    G.toStrategicGame.IsMixedBestResponseEquiv H.toStrategicGame.payoff → R G = R H
  /-- A better equilibrium is less risky. -/
  monotone : ∀ G i c, G.IsCoordination → 0 < c → 0 ≤ R G → R (G.improve i c) = 1

variable {G H : TwoPlayerGame Bool Bool ℝ} {e : Bool}

/-- The losses are positive if and only if both pairs of equal actions are strict equilibria. -/
theorem isCoordination_iff : G.IsCoordination ↔
    ∀ e, G.toStrategicGame.IsStrictNashEquilibrium (G.profile e e) := by
  refine forall_congr' fun e => ⟨fun h i a ha => ?_, fun h => ⟨?_, ?_⟩⟩
  · cases i with
    | row =>
      obtain rfl : a = !e := Bool.eq_not_of_ne ha
      rw [deviate_row]
      exact sub_pos.1 h.1
    | col =>
      obtain rfl : a = !e := Bool.eq_not_of_ne ha
      rw [deviate_col]
      exact sub_pos.1 h.2
  · have := h .row (!e) (Bool.not_ne_self e)
    rw [deviate_row] at this
    exact sub_pos.2 this
  · have := h .col (!e) (Bool.not_ne_self e)
    rw [deviate_col] at this
    exact sub_pos.2 this

private theorem iConvexComb_bool (q : StdSimplex ℝ Bool) (f : Bool → ℝ) :
    q.iConvexComb f = q.weights true * f true + q.weights false * f false := by
  rw [iConvexComb_eq_univ_sum, Fintype.sum_bool]

private theorem weights_bool (q : StdSimplex ℝ Bool) (e : Bool) :
    q.weights e + q.weights (!e) = 1 := by
  have h := q.total_of_fintype
  rw [Fintype.sum_bool] at h
  cases e
  · simpa [add_comm] using h
  · simpa using h

/-- If the second player follows `(e, e)` with at least the threshold probability, then it is best
for the first player to follow.

Reference: van Damme, *Strategic Equilibrium* (2002), Section 5.2. -/
theorem IsCoordination.le_threshold₁_iff (h : G.IsCoordination) (q : StdSimplex ℝ Bool) :
    G.threshold₁ e ≤ q.weights e ↔
      q.iConvexComb (G.payoff₁ (!e)) ≤ q.iConvexComb (G.payoff₁ e) := by
  have h₁ := (h e).1
  have h₂ := (h (!e)).1
  have hq := weights_bool q e
  rw [threshold₁, div_le_iff₀ (add_pos h₁ h₂), iConvexComb_bool, iConvexComb_bool]
  cases e <;> simp only [loss₁, Bool.not_true, Bool.not_false] at * <;>
    constructor <;> intro h' <;> nlinarith

/-- If the first player follows `(e, e)` with at least the threshold probability, then it is best
for the second player to follow. -/
theorem IsCoordination.le_threshold₂_iff (h : G.IsCoordination) (q : StdSimplex ℝ Bool) :
    G.threshold₂ e ≤ q.weights e ↔
      (q.iConvexComb fun a => G.payoff₂ a (!e)) ≤ q.iConvexComb fun a => G.payoff₂ a e := by
  have h₁ := (h e).2
  have h₂ := (h (!e)).2
  have hq := weights_bool q e
  rw [threshold₂, div_le_iff₀ (add_pos h₁ h₂), iConvexComb_bool, iConvexComb_bool]
  cases e <;> simp only [loss₂, Bool.not_true, Bool.not_false] at * <;>
    constructor <;> intro h' <;> nlinarith

/-- **Risk dominance compares probabilities.** The equilibrium `(e, e)` risk-dominates if and only
if the two thresholds have a sum below one.

Reference: van Damme, *Strategic Equilibrium* (2002), equations (5.4) and (5.5). -/
theorem IsCoordination.riskDominates_iff (h : G.IsCoordination) :
    G.RiskDominates e ↔ G.threshold₁ e + G.threshold₂ e < 1 := by
  have h₁ := (h e).1
  have h₂ := (h (!e)).1
  have h₃ := (h e).2
  have h₄ := (h (!e)).2
  rw [RiskDominates, threshold₁, threshold₂, div_add_div _ _ (by positivity) (by positivity),
    div_lt_one (by positivity)]
  constructor <;> intro h <;> nlinarith

theorem riskOrder_eq_one_iff : G.riskOrder = 1 ↔ G.RiskDominates true := by
  rw [riskOrder, sign_eq_one_iff, sub_pos, RiskDominates, Bool.not_true]

theorem riskOrder_eq_neg_one_iff : G.riskOrder = -1 ↔ G.RiskDominates false := by
  rw [riskOrder, sign_eq_neg_one_iff, sub_neg, RiskDominates, Bool.not_false]

theorem riskOrder_eq_zero_iff :
    G.riskOrder = 0 ↔ G.loss₁ true * G.loss₂ true = G.loss₁ false * G.loss₂ false := by
  rw [riskOrder, sign_eq_zero_iff, sub_eq_zero]

private theorem isBestResponse_single_iff {N : Type*} [Fintype N] [DecidableEq N]
    (G : StrategicGame N ℝ) (μ : G.mixedExtension.Profile) (i : N) (a : G.strategy i) :
    G.mixedExtension.IsBestResponse μ i (.single a) ↔
      ∀ b : G.strategy i, G.expectedPayoff (deviate μ i (.single b)) i ≤
        G.expectedPayoff (deviate μ i (.single a)) i := by
  classical
  rw [isBestResponse_mixedExtension_iff]
  refine ⟨fun h => h a (by simp), fun h c hc => ?_⟩
  obtain rfl : c = a := by
    by_contra h'
    exact (Finsupp.mem_support_iff.1 hc) (by simp [Ne.symm h'])
  exact h

/-- The same mixed action for both players. -/
private def both (G : TwoPlayerGame Bool Bool ℝ) (q : StdSimplex ℝ Bool) :
    G.toStrategicGame.mixedExtension.Profile
  | .row => q
  | .col => q

private theorem forall_bool_le (f : Bool → ℝ) (e : Bool) : (∀ b, f b ≤ f e) ↔ f (!e) ≤ f e :=
  ⟨fun h => h _, fun h b => by
    rcases eq_or_ne b e with rfl | hb
    · rfl
    · rwa [Bool.eq_not_of_ne hb]⟩

private theorem IsCoordination.isBestResponse_row_iff (h : G.IsCoordination)
    (q : StdSimplex ℝ Bool) :
    G.toStrategicGame.mixedExtension.IsBestResponse (G.both q) .row (.single e) ↔
      G.threshold₁ e ≤ q.weights e := by
  rw [h.le_threshold₁_iff]
  refine (isBestResponse_single_iff _ _ _ _).trans (Iff.trans (forall_congr' fun b => ?_)
    (forall_bool_le (fun b => q.iConvexComb (G.payoff₁ b)) e))
  exact iff_of_eq (congrArg₂ (· ≤ ·) (G.expectedPayoff_deviate_row (G.both q) b)
    (G.expectedPayoff_deviate_row (G.both q) e))

private theorem IsCoordination.isBestResponse_col_iff (h : G.IsCoordination)
    (q : StdSimplex ℝ Bool) :
    G.toStrategicGame.mixedExtension.IsBestResponse (G.both q) .col (.single e) ↔
      G.threshold₂ e ≤ q.weights e := by
  rw [h.le_threshold₂_iff]
  refine (isBestResponse_single_iff _ _ _ _).trans (Iff.trans (forall_congr' fun b => ?_)
    (forall_bool_le (fun b => q.iConvexComb fun a => G.payoff₂ a b) e))
  exact iff_of_eq (congrArg₂ (· ≤ ·) (G.expectedPayoff_deviate_col (G.both q) b)
    (G.expectedPayoff_deviate_col (G.both q) e))

private theorem div_mem {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : 0 ≤ y / (x + y) ∧ y / (x + y) ≤ 1 :=
  ⟨by positivity, (div_le_one (by positivity)).2 (by linarith)⟩

private theorem eq_of_forall_le_iff {s t : ℝ} (hs : 0 ≤ s ∧ s ≤ 1) (ht : 0 ≤ t ∧ t ≤ 1)
    (h : ∀ q : StdSimplex ℝ Bool, s ≤ q.weights true ↔ t ≤ q.weights true) : s = t := by
  have key (x : ℝ) (hx : 0 ≤ x ∧ x ≤ 1) : ∃ q : StdSimplex ℝ Bool, q.weights true = x :=
    ⟨.duple true false hx.1 (sub_nonneg.2 hx.2) (add_sub_cancel _ _), by simp⟩
  obtain ⟨q, hq⟩ := key s hs
  obtain ⟨r, hr⟩ := key t ht
  exact ((h r).2 hr.ge |>.trans hr.le).antisymm ((h q).1 hq.ge |>.trans hq.le)

/-- **The best responses of the mixed game determine the thresholds**, and the other way round.

Reference: van Damme, *Strategic Equilibrium* (2002), Section 5.2, observation (i). -/
theorem IsCoordination.isMixedBestResponseEquiv_iff (hG : G.IsCoordination)
    (hH : H.IsCoordination) :
    G.toStrategicGame.IsMixedBestResponseEquiv H.toStrategicGame.payoff ↔
      G.threshold₁ true = H.threshold₁ true ∧ G.threshold₂ true = H.threshold₂ true := by
  constructor
  · refine fun h => ⟨eq_of_forall_le_iff (div_mem (hG true).1 (hG false).1)
      (div_mem (hH true).1 (hH false).1) fun q => ?_, eq_of_forall_le_iff
      (div_mem (hG true).2 (hG false).2) (div_mem (hH true).2 (hH false).2) fun q => ?_⟩
    · rw [← hG.isBestResponse_row_iff, ← hH.isBestResponse_row_iff]
      exact h (G.both q) .row (.single true)
    · rw [← hG.isBestResponse_col_iff, ← hH.isBestResponse_col_iff]
      exact h (G.both q) .col (.single true)
  · rintro ⟨h₁, h₂⟩
    have hG₁ := (hG true).1
    have hG₂ := (hG false).1
    have hG₃ := (hG true).2
    have hG₄ := (hG false).2
    have hH₁ := (hH true).1
    have hH₂ := (hH false).1
    have hH₃ := (hH true).2
    have hH₄ := (hH false).2
    rw [threshold₁, threshold₁, Bool.not_true, div_eq_div_iff (by positivity) (by positivity)] at h₁
    rw [threshold₂, threshold₂, Bool.not_true, div_eq_div_iff (by positivity) (by positivity)] at h₂
    have hc₁ : 0 < G.loss₁ false / H.loss₁ false := by positivity
    have hc₂ : 0 < G.loss₂ false / H.loss₂ false := by positivity
    have e₁ : G.loss₁ false = G.loss₁ false / H.loss₁ false * H.loss₁ false := by field_simp
    have e₂ : G.loss₁ true = G.loss₁ false / H.loss₁ false * H.loss₁ true := by
      field_simp
      linarith
    have e₃ : G.loss₂ false = G.loss₂ false / H.loss₂ false * H.loss₂ false := by field_simp
    have e₄ : G.loss₂ true = G.loss₂ false / H.loss₂ false * H.loss₂ true := by
      field_simp
      linarith
    generalize G.loss₁ false / H.loss₁ false = c₁ at *
    generalize G.loss₂ false / H.loss₂ false = c₂ at *
    simp only [loss₁, loss₂, Bool.not_true, Bool.not_false] at e₁ e₂ e₃ e₄
    refine isMixedBestResponseEquiv_of_affine G H hc₁ hc₂
      (fun b => G.payoff₁ false b - c₁ * H.payoff₁ false b)
      (fun a => G.payoff₂ a false - c₂ * H.payoff₂ a false) ?_ ?_
    · rintro (_ | _) (_ | _) <;> linarith
    · rintro (_ | _) (_ | _) <;> linarith

private theorem IsCoordination.riskOrder_eq (h : G.IsCoordination) :
    G.riskOrder = SignType.sign (1 - (G.threshold₁ true + G.threshold₂ true)) := by
  have h₁ := (h true).1
  have h₂ := (h false).1
  have h₃ := (h true).2
  have h₄ := (h false).2
  have : 1 - (G.threshold₁ true + G.threshold₂ true) =
      (G.loss₁ true * G.loss₂ true - G.loss₁ false * G.loss₂ false) *
        ((G.loss₁ true + G.loss₁ false) * (G.loss₂ true + G.loss₂ false))⁻¹ := by
    rw [threshold₁, threshold₂, Bool.not_true]
    field_simp
    ring
  rw [riskOrder, this, sign_mul, sign_pos (inv_pos.2 (by positivity)),
    mul_one]

private theorem loss_improve (G : TwoPlayerGame Bool Bool ℝ) (i : TwoPlayer) (c : ℝ) :
    (G.improve i c).loss₁ true = G.loss₁ true + (if i = .row then c else 0) ∧
    (G.improve i c).loss₂ true = G.loss₂ true + (if i = .col then c else 0) ∧
    (G.improve i c).loss₁ false = G.loss₁ false ∧
    (G.improve i c).loss₂ false = G.loss₂ false := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [loss₁, loss₂, improve] <;> ring

/-- The order of Harsanyi and Selten satisfies the axioms.

Reference: van Damme, *Strategic Equilibrium* (2002), Section 5.2. -/
theorem isRiskOrder_riskOrder : IsRiskOrder riskOrder where
  symmetric G _ hs _ := by
    rw [riskOrder_eq_zero_iff, loss₁, loss₁, hs, hs, hs, hs]
    simp only [loss₂, Bool.not_true, Bool.not_false]
    ring
  invariant G H hG hH h := by
    rw [hG.riskOrder_eq, hH.riskOrder_eq, ((hG.isMixedBestResponseEquiv_iff hH).1 h).1,
      ((hG.isMixedBestResponseEquiv_iff hH).1 h).2]
  monotone G i c hG hc h := by
    have h₁ := (hG true).1
    have h₃ := (hG true).2
    obtain ⟨e₁, e₂, e₃, e₄⟩ := G.loss_improve i c
    rw [riskOrder, sign_nonneg_iff] at h
    rw [riskOrder, sign_eq_one_iff, e₁, e₂, e₃, e₄]
    cases i <;> simp only [reduceCtorEq, ite_true, ite_false] <;>
      nlinarith [mul_pos hc h₁, mul_pos hc h₃]

/-- A symmetric game with a conflict and the threshold `t` for the first player. -/
private def conflict (t : ℝ) : TwoPlayerGame Bool Bool ℝ where
  payoff₁ a b := if a then (if b then 2 - t else 0) else if b then 1 else t
  payoff₂ a b := if b then (if a then t else 1) else if a then 0 else 2 - t

/-- Equal products of losses: the symmetry axiom decides. -/
private theorem IsRiskOrder.eq_zero {R : TwoPlayerGame Bool Bool ℝ → SignType}
    (hR : IsRiskOrder R) (hG : G.IsCoordination)
    (h : G.loss₁ true * G.loss₂ true = G.loss₁ false * G.loss₂ false) : R G = 0 := by
  have h₁ := (hG true).1
  have h₂ := (hG false).1
  have h₃ := (hG true).2
  have h₄ := (hG false).2
  have ht : 0 < G.threshold₁ true := div_pos h₂ (add_pos h₁ h₂)
  have ht' : G.threshold₁ true < 1 := (div_lt_one (add_pos h₁ h₂)).2 (lt_add_of_pos_left _ h₁)
  have hsum : G.threshold₂ true = 1 - G.threshold₁ true := by
    rw [threshold₁, threshold₂, Bool.not_true]
    field_simp
    linarith
  generalize h₀ : G.threshold₁ true = t at *
  have hl : (conflict t).loss₁ true = 1 - t ∧ (conflict t).loss₁ false = t ∧
      (conflict t).loss₂ true = t ∧ (conflict t).loss₂ false = 1 - t := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [conflict, loss₁, loss₂] <;> ring
  have hC : (conflict t).IsCoordination := by
    rintro (_ | _)
    · rw [hl.2.1, hl.2.2.2]
      exact ⟨ht, sub_pos.2 ht'⟩
    · rw [hl.1, hl.2.2.1]
      exact ⟨sub_pos.2 ht', ht⟩
  rw [hR.invariant G (conflict t) hG hC ((hG.isMixedBestResponseEquiv_iff hC).2 ⟨?_, ?_⟩)]
  · refine hR.symmetric _ hC ?_ ?_
    · rintro (_ | _) (_ | _) <;> simp [conflict]
    · simp only [conflict, ite_true, Bool.false_eq_true, ite_false]
      linarith
  · rw [h₀, threshold₁, Bool.not_true, hl.1, hl.2.1, sub_add_cancel, div_one]
  · rw [hsum, threshold₂, Bool.not_true, hl.2.2.1, hl.2.2.2, add_sub_cancel, div_one]

/-- Change the first equilibrium for the first player until the products are equal. -/
private theorem IsRiskOrder.improve_eq_zero {R : TwoPlayerGame Bool Bool ℝ → SignType}
    (hR : IsRiskOrder R) (hG : G.IsCoordination) :
    (G.improve .row (G.loss₁ false * G.loss₂ false / G.loss₂ true - G.loss₁ true)).IsCoordination ∧
    R (G.improve .row (G.loss₁ false * G.loss₂ false / G.loss₂ true - G.loss₁ true)) = 0 := by
  have h₂ := (hG false).1
  have h₃ := (hG true).2
  have h₄ := (hG false).2
  obtain ⟨e₁, e₂, e₃, e₄⟩ := G.loss_improve .row
    (G.loss₁ false * G.loss₂ false / G.loss₂ true - G.loss₁ true)
  simp only [reduceCtorEq, ite_true, ite_false, add_zero, add_sub_cancel] at e₁ e₂
  have hC : (G.improve .row
      (G.loss₁ false * G.loss₂ false / G.loss₂ true - G.loss₁ true)).IsCoordination := by
    rintro (_ | _)
    · rw [e₃, e₄]
      exact ⟨h₂, h₄⟩
    · rw [e₁, e₂]
      exact ⟨by positivity, h₃⟩
  refine ⟨hC, hR.eq_zero hC ?_⟩
  rw [e₁, e₂, e₃, e₄, div_mul_cancel₀ _ h₃.ne']

/-- **Three axioms determine risk dominance.** Each rule that satisfies the axioms compares the
products of the losses.

Reference: van Damme, *Strategic Equilibrium* (2002), Section 5.2. -/
theorem IsRiskOrder.eq_riskOrder {R : TwoPlayerGame Bool Bool ℝ → SignType}
    (hR : IsRiskOrder R) (hG : G.IsCoordination) : R G = G.riskOrder := by
  have h₃ := (hG true).2
  obtain ⟨hC, h0⟩ := hR.improve_eq_zero hG
  rcases lt_trichotomy (G.loss₁ true * G.loss₂ true) (G.loss₁ false * G.loss₂ false) with
    h | h | h
  · have hδ : 0 < G.loss₁ false * G.loss₂ false / G.loss₂ true - G.loss₁ true :=
      sub_pos.2 ((lt_div_iff₀ h₃).2 h)
    rw [riskOrder_eq_neg_one_iff.2 h]
    have hn : ¬ 0 ≤ R G := fun h' => by
      have := hR.monotone G .row _ hG hδ h'
      rw [h0] at this
      exact absurd this (by decide)
    revert hn
    generalize R G = r
    revert r
    decide
  · rw [hR.eq_zero hG h, riskOrder_eq_zero_iff.2 h]
  · have hδ : 0 < G.loss₁ true - G.loss₁ false * G.loss₂ false / G.loss₂ true :=
      sub_pos.2 ((div_lt_iff₀ h₃).2 h)
    have := hR.monotone _ .row _ hC hδ h0.ge
    rw [riskOrder_eq_one_iff.2 h, ← this]
    congr 1
    refine TwoPlayerGame.ext ?_ ?_ <;> funext a b <;> cases a <;> cases b <;>
      simp [improve, add_assoc]

end TwoPlayerGame

end

end GameTheoryLib
