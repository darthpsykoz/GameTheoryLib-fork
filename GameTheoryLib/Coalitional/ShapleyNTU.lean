module

public import GameTheoryLib.Coalitional.Bargaining.Nash
public import GameTheoryLib.Coalitional.Egalitarian
public import GameTheoryLib.Coalitional.ShapleyConsistency

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Group.Pointwise
import Mathlib.Topology.Order.Compact

/-!
# The Shapley value without transferable utility

The players cannot pay each other. Shapley (1969) compares their payoffs with weights. For given
weights, suppose for a moment that payoffs could be transferred. Then the worth of a coalition is
the largest weighted sum that it can reach, and the Shapley value of this game is a fair share. If
the players can reach these shares without transfers, then they are a *Shapley payoff*.

Different weights are possible, so a game can have no such payoff, or several. But there is exactly
one in two cases.

* With transferable utility, it is the Shapley value (`isShapleyPayoff_toNTUGame_iff`).
* If only all players together can gain something, then it is the Nash solution of the bargaining
  problem (`BargainingGame.isShapleyPayoff_toNTUGame_iff`).
-/

namespace GameTheoryLib

open Finset
open scoped Pointwise

@[expose] public section

namespace NTUGame

variable {N : Type*}

/-- The worth of each coalition if payoffs could be transferred with the weights `w`: the largest
weighted sum that the coalition can reach. This is only useful if `IsBoundedFor` holds. -/
noncomputable def weightedGame (V : NTUGame N) (w : N → ℝ) : CoalitionalGame N ℝ where
  worth S := sSup ((fun x => ∑ i ∈ S, w i * x i) '' V.feasible S)
  worth_empty := by
    simp only [sum_empty]
    rcases (V.feasible ∅).eq_empty_or_nonempty with h | h
    · rw [h, Set.image_empty, Real.sSup_empty]
    · rw [h.image_const, csSup_singleton]

/-- No coalition can reach arbitrarily large weighted sums. -/
def IsBoundedFor (V : NTUGame N) (w : N → ℝ) : Prop :=
  ∀ S : Finset N, S.Nonempty → BddAbove ((fun x => ∑ i ∈ S, w i * x i) '' V.feasible S)

/-- Every player changes the unit of the payoffs. -/
def scale (V : NTUGame N) (c : N → ℝ) (hc : ∀ i, 0 < c i) : NTUGame N where
  feasible S := {x | (fun i => x i / c i) ∈ V.feasible S}
  isClosed_feasible S := (V.isClosed_feasible S).preimage
    (continuous_pi fun i => (continuous_apply i).div_const _)
  mem_of_le S _ hx _ h := V.mem_of_le S _ hx _ fun i hi =>
    div_le_div_of_nonneg_right (h i hi) (hc i).le

variable [Fintype N] [DecidableEq N]

/-- The payoffs `x` are a **Shapley payoff**, and the positive weights `w` show it: after
multiplication with the weights, they are the Shapley value of the weighted game.

Reference: McLean, *Values of Non-Transferable Utility Games*, in: Handbook of Game Theory 3 (2002),
Definition 3.1.1, after Shapley (1969). -/
structure IsShapleyPayoffFor (V : NTUGame N) (w x : N → ℝ) : Prop where
  pos : ∀ i, 0 < w i
  mem : x ∈ V.feasible univ
  bounded : V.IsBoundedFor w
  eq : ∀ i, w i * x i = (V.weightedGame w).shapleyValue i

/-- The **Shapley payoffs** of a game without transferable utility, for some positive weights.

Reference: McLean, *Values of Non-Transferable Utility Games*, in: Handbook of Game Theory 3 (2002),
Definition 3.1.1, after Shapley (1969). -/
def IsShapleyPayoff (V : NTUGame N) (x : N → ℝ) : Prop := ∃ w, V.IsShapleyPayoffFor w x

end NTUGame

/-- A bargaining problem as a game without transferable utility. All players together can reach each
agreement, and everything that is not better for anybody. Other coalitions only reach the
disagreement point. -/
def BargainingGame.toNTUGame {N : Type*} [Fintype N] [DecidableEq N] (G : BargainingGame N) :
    NTUGame N where
  feasible S := if S = univ then {x | ∃ a ∈ G.alternatives, x ≤ a}
    else {x | ∀ i ∈ S, x i ≤ G.disagreement i}
  isClosed_feasible S := by
    split_ifs
    · have h : {x | ∃ a ∈ G.alternatives, x ≤ a} = G.alternatives + Set.Iic (0 : N → ℝ) := by
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_add, Set.mem_Iic]
        exact ⟨fun ⟨a, ha, hx⟩ => ⟨a, ha, x - a, sub_nonpos.2 hx, add_sub_cancel _ _⟩,
          fun ⟨a, ha, b, hb, e⟩ => ⟨a, ha, e ▸ add_le_of_nonpos_right hb⟩⟩
      rw [h]
      exact isClosed_Iic.add_left_of_isCompact G.isCompact
    · simp only [Set.ofPred_forall]
      exact isClosed_iInter fun i => isClosed_iInter fun _ =>
        isClosed_le (continuous_apply i) continuous_const
  mem_of_le S x hx y h := by
    split_ifs at hx ⊢ with hS
    · obtain ⟨a, ha, hxa⟩ := hx
      exact ⟨a, ha, fun i => (h i (hS ▸ mem_univ i)).trans (hxa i)⟩
    · exact fun i hi => (h i hi).trans (hx i hi)

end

variable {N : Type*} [Fintype N] [DecidableEq N]

/-- The Shapley value of a multiple of a game. -/
public theorem CoalitionalGame.shapleyValue_of_mul {G H : CoalitionalGame N ℝ} {c : ℝ}
    (h : ∀ S, H.worth S = c * G.worth S) (i : N) : H.shapleyValue i = c * G.shapleyValue i := by
  simp only [CoalitionalGame.shapleyValue, CoalitionalGame.shapleyValueOn, h, mul_sum]
  exact sum_congr rfl fun S _ => by ring

/-- If exactly the members of `T` are needed for one unit, then they share it equally. -/
public theorem CoalitionalGame.shapleyValue_unanimityGame {T : Finset N} (hT : T.Nonempty) :
    (CoalitionalGame.unanimityGame T : CoalitionalGame N ℝ).shapleyValue =
      fun i => if i ∈ T then 1 / (T.card : ℝ) else 0 := by
  funext i
  rw [CoalitionalGame.shapleyValue, CoalitionalGame.shapleyValueOn_eq_sum_dividend,
    powerset_univ, sum_filter]
  simp only [CoalitionalGame.dividend_unanimityGame hT, ite_div, zero_div]
  rw [sum_eq_single T (fun S _ hS => by rw [ite_eq_right hS, ite_self])
    fun h => absurd (mem_univ T) h, ite_eq_left rfl]

/-- If only all players together add something, then they share it equally. -/
public theorem CoalitionalGame.shapleyValue_eq_of_forall_ne_univ [Nonempty N]
    {G : CoalitionalGame N ℝ} {a : N → ℝ} (h : ∀ S, S ≠ univ → G.worth S = ∑ i ∈ S, a i) (i : N) :
    G.shapleyValue i = a i + (G.worth univ - ∑ j, a j) / Fintype.card N := by
  let ψ (S : Finset N) (j : N) : ℝ :=
    if S = univ then a j + (G.worth univ - ∑ j, a j) / Fintype.card N else a j
  have hc : (Fintype.card N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have herase (S : Finset N) (j : N) (k : N) : ψ (S.erase j) k = a k :=
    ite_eq_right fun h' => notMem_erase j S (by rw [h']; exact mem_univ j)
  refine (CoalitionalGame.eq_shapleyValueOn_of_balanced (ψ := ψ) (fun S => ?_)
    (fun S j _ k _ _ => ?_) (mem_univ i)).symm.trans (ite_eq_left rfl)
  · by_cases hS : S = univ
    · subst hS
      simp only [ψ, ite_eq_left, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]
      field_simp
      ring
    · simp only [ψ, ite_eq_right hS, h S hS]
  · rw [herase, herase]
    by_cases hS : S = univ <;> simp [ψ, hS]

namespace NTUGame

variable {V W : NTUGame N} {w x : N → ℝ} {S : Finset N}

omit [Fintype N] [DecidableEq N] in
/-- A coalition cannot reach a larger weighted sum than its worth. -/
public theorem IsBoundedFor.le_worth (h : V.IsBoundedFor w) (hS : S.Nonempty)
    (hx : x ∈ V.feasible S) : ∑ i ∈ S, w i * x i ≤ (V.weightedGame w).worth S :=
  le_csSup (h S hS) ⟨x, hx, rfl⟩

omit [Fintype N] [DecidableEq N] in
/-- A largest weighted sum is the worth. -/
public theorem worth_weightedGame_eq (hx : x ∈ V.feasible S)
    (h : ∀ y ∈ V.feasible S, ∑ i ∈ S, w i * y i ≤ ∑ i ∈ S, w i * x i) :
    (V.weightedGame w).worth S = ∑ i ∈ S, w i * x i :=
  IsGreatest.csSup_eq ⟨⟨x, hx, rfl⟩, by
    rintro _ ⟨y, hy, rfl⟩
    exact h y hy⟩

/-- **The weights are a normal direction.** A Shapley payoff maximizes the weighted sum. -/
public theorem IsShapleyPayoffFor.sum_le [Nonempty N] (h : V.IsShapleyPayoffFor w x) {y : N → ℝ}
    (hy : y ∈ V.feasible univ) : ∑ i, w i * y i ≤ ∑ i, w i * x i := by
  rw [sum_congr rfl fun i _ => h.eq i, CoalitionalGame.sum_shapleyValue]
  exact h.bounded.le_worth univ_nonempty hy

/-- Shapley payoffs are efficient. -/
public theorem IsShapleyPayoff.isBoundaryPayoff [Nonempty N] (h : V.IsShapleyPayoff x) :
    V.IsBoundaryPayoff univ x := by
  obtain ⟨w, h⟩ := h
  refine ⟨h.mem, fun y hy => ?_⟩
  by_contra! hlt
  exact (sum_lt_sum_of_nonempty univ_nonempty fun i hi =>
    mul_lt_mul_of_pos_left (hlt i hi) (h.pos i)).not_ge (h.sum_le hy)

/-- The same factor in all weights does not matter. -/
public theorem IsShapleyPayoffFor.smul (h : V.IsShapleyPayoffFor w x) {c : ℝ} (hc : 0 < c) :
    V.IsShapleyPayoffFor (fun i => c * w i) x := by
  have hs (S : Finset N) : (fun x : N → ℝ => ∑ i ∈ S, c * w i * x i) '' V.feasible S =
      (fun t => c * t) '' ((fun x => ∑ i ∈ S, w i * x i) '' V.feasible S) := by
    rw [Set.image_image]
    exact Set.image_congr fun x _ => by simp only [mul_sum, mul_assoc]
  refine ⟨fun i => mul_pos hc (h.pos i), h.mem, fun S hS => ?_, fun i => ?_⟩
  · obtain ⟨b, hb⟩ := h.bounded S hS
    refine ⟨c * b, ?_⟩
    rw [hs]
    rintro _ ⟨t, ht, rfl⟩
    exact mul_le_mul_of_nonneg_left (hb ht) hc.le
  · rw [mul_assoc, h.eq i]
    refine (CoalitionalGame.shapleyValue_of_mul (fun S => ?_) i).symm
    change sSup _ = c * sSup _
    rw [hs]
    exact (Real.sSup_smul_of_nonneg hc.le _)

/-! ### Change of the units -/

omit [DecidableEq N] in
/-- Efficient payoffs stay efficient in the new units. -/
public theorem isBoundaryPayoff_scale {c : N → ℝ} {hc : ∀ i, 0 < c i} :
    (V.scale c hc).IsBoundaryPayoff univ x ↔
      V.IsBoundaryPayoff univ fun i => x i / c i := by
  refine and_congr Iff.rfl ⟨fun h y hy => ?_, fun h y hy => ?_⟩
  · obtain ⟨i, hi, hle⟩ := h (fun i => y i * c i) (by
      change (fun i => y i * c i / c i) ∈ V.feasible univ
      simpa only [mul_div_cancel_right₀ _ (hc _).ne'] using hy)
    exact ⟨i, hi, (le_div_iff₀ (hc i)).2 hle⟩
  · obtain ⟨i, hi, hle⟩ := h _ hy
    exact ⟨i, hi, (div_le_div_iff_of_pos_right (hc i)).1 hle⟩

omit [Fintype N] [DecidableEq N] in
/-- A change of the units also changes the weights. -/
public theorem sum_scale_eq {c : N → ℝ} (hc : ∀ i, 0 < c i) (w x : N → ℝ) (S : Finset N) :
    ∑ i ∈ S, w i * x i = ∑ i ∈ S, w i * c i * (x i / c i) :=
  sum_congr rfl fun i _ => by
    have := (hc i).ne'
    field_simp

omit [Fintype N] [DecidableEq N] in
/-- The weighted sums in the new units. -/
public theorem image_scale {c : N → ℝ} {hc : ∀ i, 0 < c i} (S : Finset N) :
    (fun x => ∑ i ∈ S, w i * x i) '' (V.scale c hc).feasible S =
      (fun x => ∑ i ∈ S, w i * c i * x i) '' V.feasible S := by
  ext t
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨_, hx, (sum_scale_eq hc w x S).symm⟩
  · rintro ⟨x, hx, rfl⟩
    refine ⟨fun i => x i * c i, ?_, sum_congr rfl fun i _ => by ring⟩
    change (fun i => x i * c i / c i) ∈ V.feasible S
    simpa only [mul_div_cancel_right₀ _ (hc _).ne'] using hx

/-- The weights change with the units. -/
public theorem isShapleyPayoffFor_scale {c : N → ℝ} {hc : ∀ i, 0 < c i} :
    (V.scale c hc).IsShapleyPayoffFor w x ↔
      V.IsShapleyPayoffFor (fun i => w i * c i) fun i => x i / c i := by
  have hG : (V.scale c hc).weightedGame w = V.weightedGame fun i => w i * c i :=
    CoalitionalGame.ext fun S => congrArg sSup (image_scale S)
  have hx (i : N) : w i * c i * (x i / c i) = w i * x i := by
    have := (hc i).ne'
    field_simp
  constructor
  · intro h
    exact ⟨fun i => mul_pos (h.pos i) (hc i), h.mem, fun S hS => by
      rw [← image_scale (hc := hc)]; exact h.bounded S hS, fun i => by rw [hx, ← hG, h.eq i]⟩
  · intro h
    exact ⟨fun i => pos_of_mul_pos_left (h.pos i) (hc i).le, h.mem, fun S hS => by
      rw [image_scale]; exact h.bounded S hS, fun i => by rw [hG, ← h.eq i, hx]⟩

/-- **The units do not matter.** Shapley payoffs stay Shapley payoffs in the new units. -/
public theorem isShapleyPayoff_scale {c : N → ℝ} {hc : ∀ i, 0 < c i} :
    (V.scale c hc).IsShapleyPayoff x ↔ V.IsShapleyPayoff fun i => x i / c i := by
  constructor
  · rintro ⟨w, h⟩
    exact ⟨_, isShapleyPayoffFor_scale.1 h⟩
  · rintro ⟨w, h⟩
    refine ⟨fun i => w i / c i, isShapleyPayoffFor_scale.2 ?_⟩
    simpa only [div_mul_cancel₀ _ (hc _).ne'] using h

/-! ### Two special cases -/

omit [DecidableEq N] in
/-- If the payoffs only need a small sum, then an efficient payoff vector has the largest sum. -/
public theorem IsBoundaryPayoff.sum_eq [Nonempty N] {a : ℝ}
    (hV : V.feasible univ = {x | ∑ i, x i ≤ a}) (h : V.IsBoundaryPayoff univ x) :
    ∑ i, x i = a := by
  have hc : (0 : ℝ) < Fintype.card N := Nat.cast_pos.2 Fintype.card_pos
  have hx := h.1
  rw [hV] at hx
  refine le_antisymm hx ?_
  obtain ⟨i, -, hi⟩ := h.2 (fun i => x i + (a - ∑ i, x i) / Fintype.card N) (by
    rw [hV]
    change ∑ i, (x i + _) ≤ _
    rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, mul_div_cancel₀ _ hc.ne']
    linarith)
  have := (add_le_iff_nonpos_right _).1 hi
  rw [div_le_iff₀ hc] at this
  linarith

omit [DecidableEq N] in
/-- In a game with transferable utility, only equal weights are possible. -/
public theorem eq_of_forall_sum_le {a : ℝ} (hx : ∑ i, x i = a)
    (h : ∀ y : N → ℝ, ∑ i, y i ≤ a → ∑ i, w i * y i ≤ ∑ i, w i * x i) (i j : N) : w i = w j := by
  classical
  have key (i j : N) : w j ≤ w i := by
    have := h (x + Pi.single j 1 - Pi.single i 1) (by
      simp [sum_add_distrib, sum_sub_distrib, hx])
    simp only [Pi.add_apply, Pi.sub_apply, mul_add, mul_sub, sum_add_distrib,
      sum_sub_distrib] at this
    simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ,
      ite_true] at this
    linarith
  exact le_antisymm (key j i) (key i j)

/-- **With transferable utility, the Shapley value is the only Shapley payoff.**

Reference: McLean, *Values of Non-Transferable Utility Games*, in: Handbook of Game Theory 3 (2002),
§3.1. -/
public theorem isShapleyPayoff_toNTUGame_iff [Nonempty N] {G : CoalitionalGame N ℝ} :
    G.toNTUGame.IsShapleyPayoff x ↔ x = G.shapleyValue := by
  have hone : G.toNTUGame.weightedGame (fun _ => 1) = G := by
    refine CoalitionalGame.ext fun S => ?_
    rcases S.eq_empty_or_nonempty with rfl | hS
    · rw [CoalitionalGame.worth_empty, CoalitionalGame.worth_empty]
    have hc : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hS.card_ne_zero
    have hsum : ∑ _ ∈ S, G.worth S / S.card = G.worth S := by
      rw [sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hc]
    refine (worth_weightedGame_eq (x := fun _ => G.worth S / S.card) hsum.le fun y hy => ?_).trans
      (by simpa only [one_mul] using hsum)
    simp only [one_mul, hsum]
    change ∑ i ∈ S, y i ≤ G.worth S at hy
    exact hy
  have hbdd : G.toNTUGame.IsBoundedFor fun _ => 1 := fun S _ => ⟨G.worth S, by
    rintro _ ⟨y, hy, rfl⟩
    change ∑ i ∈ S, y i ≤ G.worth S at hy
    simpa only [one_mul] using hy⟩
  constructor
  · rintro ⟨w, h⟩
    have hx : ∑ i, x i = G.worth univ := IsBoundaryPayoff.sum_eq (V := G.toNTUGame) rfl
      (IsShapleyPayoff.isBoundaryPayoff ⟨w, h⟩)
    have i₀ : N := Classical.arbitrary N
    have hw := eq_of_forall_sum_le hx fun y hy => h.sum_le hy
    have h₁ := h.smul (inv_pos.2 (h.pos i₀))
    rw [show (fun i => (w i₀)⁻¹ * w i) = fun _ => 1 from funext fun i => by
      rw [hw i i₀, inv_mul_cancel₀ (h.pos i₀).ne']] at h₁
    exact funext fun i => by simpa only [one_mul, hone] using h₁.eq i
  · rintro rfl
    exact ⟨fun _ => 1, fun _ => one_pos, G.sum_shapleyValue.le, hbdd, fun i => by
      rw [hone, one_mul]⟩

end NTUGame

/-- **In a bargaining problem, the Nash solution is the only Shapley payoff.**

Reference: McLean, *Values of Non-Transferable Utility Games*, in: Handbook of Game Theory 3 (2002),
Proposition 3.1.3. -/
public theorem BargainingGame.isShapleyPayoff_toNTUGame_iff [Nonempty N] {G : BargainingGame N}
    {x : N → ℝ} : G.toNTUGame.IsShapleyPayoff x ↔ x = G.nashSolution := by
  have hN : G.toNTUGame.feasible univ = {x | ∃ a ∈ G.alternatives, x ≤ a} := ite_eq_left rfl
  have hS {S : Finset N} (h : S ≠ univ) :
      G.toNTUGame.feasible S = {x | ∀ i ∈ S, x i ≤ G.disagreement i} := ite_eq_right h
  have hc : (0 : ℝ) < Fintype.card N := Nat.cast_pos.2 Fintype.card_pos
  have hle {w : N → ℝ} (hw : ∀ i, 0 < w i) {S : Finset N} (h : S ≠ univ) :
      ∀ y ∈ G.toNTUGame.feasible S, ∑ i ∈ S, w i * y i ≤ ∑ i ∈ S, w i * G.disagreement i := by
    intro y hy
    rw [hS h] at hy
    exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hy i hi) (hw i).le
  have hworth {w : N → ℝ} (hw : ∀ i, 0 < w i) (S : Finset N) (h : S ≠ univ) :
      (G.toNTUGame.weightedGame w).worth S = ∑ i ∈ S, w i * G.disagreement i :=
    NTUGame.worth_weightedGame_eq (by rw [hS h]; exact fun _ _ => le_rfl) (hle hw h)
  rw [← BargainingGame.isNashSolution_iff_eq]
  constructor
  · rintro ⟨w, h⟩
    set s := ((G.toNTUGame.weightedGame w).worth univ - ∑ i, w i * G.disagreement i) /
      Fintype.card N with hs
    have hx (i : N) : w i * (x i - G.disagreement i) = s := by
      have := h.eq i
      rw [CoalitionalGame.shapleyValue_eq_of_forall_ne_univ (hworth h.pos)] at this
      rw [mul_sub, this, add_sub_cancel_left]
    have hspos : 0 < s := by
      obtain ⟨y, hy, hlt⟩ := G.exists_lt
      refine div_pos (sub_pos.2 ?_) hc
      refine (sum_lt_sum_of_nonempty univ_nonempty fun i _ =>
        mul_lt_mul_of_pos_left (hlt i) (h.pos i)).trans_le
        (h.bounded.le_worth univ_nonempty (by rw [hN]; exact ⟨y, hy, le_rfl⟩))
    have hgain (i : N) : 0 < x i - G.disagreement i :=
      pos_of_mul_pos_right ((hx i).symm ▸ hspos) (h.pos i).le
    have hmem : x ∈ G.alternatives := by
      have := h.mem
      rw [hN] at this
      obtain ⟨a, ha, hxa⟩ := this
      have hsum := h.sum_le (y := a) (by rw [hN]; exact ⟨a, ha, le_rfl⟩)
      have := (sum_eq_sum_iff_of_le fun i _ =>
        mul_le_mul_of_nonneg_left (hxa i) (h.pos i).le).1
          (le_antisymm (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hxa i) (h.pos i).le) hsum)
      rwa [show x = a from funext fun i => mul_left_cancel₀ (h.pos i).ne' (this i (mem_univ i))]
    refine (BargainingGame.isNashSolution_iff_sum_div_le hmem fun i => sub_pos.1 (hgain i)).2
      fun y hy => ?_
    have hterm (i : N) : (y i - G.disagreement i) / (x i - G.disagreement i) =
        (w i * y i - w i * G.disagreement i) / s := by
      rw [← hx i, ← mul_sub, mul_div_mul_left _ _ (h.pos i).ne']
    have hsum := h.bounded.le_worth univ_nonempty (x := y) (by rw [hN]; exact ⟨y, hy, le_rfl⟩)
    rw [sum_congr rfl fun i _ => hterm i, ← sum_div, sum_sub_distrib, div_le_iff₀ hspos, hs,
      mul_div_cancel₀ _ hc.ne']
    linarith
  · intro h
    have hgain (i : N) : 0 < x i - G.disagreement i := sub_pos.2 (h.lt i)
    have hw (i : N) : 0 < (x i - G.disagreement i)⁻¹ := inv_pos.2 (hgain i)
    have hmax : ∀ y ∈ G.toNTUGame.feasible univ,
        ∑ i, (x i - G.disagreement i)⁻¹ * y i ≤ ∑ i, (x i - G.disagreement i)⁻¹ * x i := by
      intro y hy
      rw [hN] at hy
      obtain ⟨a, ha, hya⟩ := hy
      refine (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hya i) (hw i).le).trans ?_
      have h₁ := h.sum_div_le ha
      have h₂ : ∑ i, (x i - G.disagreement i) / (x i - G.disagreement i) = Fintype.card N := by
        rw [sum_congr rfl fun i _ => div_self (hgain i).ne', sum_const, card_univ, nsmul_eq_mul,
          mul_one]
      rw [← h₂] at h₁
      simp only [sub_div, sum_sub_distrib] at h₁
      simp only [inv_mul_eq_div]
      linarith
    have hxN : x ∈ G.toNTUGame.feasible univ := by
      rw [hN]
      exact ⟨x, h.1, le_rfl⟩
    refine ⟨fun i => (x i - G.disagreement i)⁻¹, hw, hxN, fun S hne => ?_, fun i => ?_⟩
    · by_cases hS' : S = univ
      · subst hS'
        exact ⟨_, by rintro _ ⟨y, hy, rfl⟩; exact hmax y hy⟩
      · exact ⟨_, by rintro _ ⟨y, hy, rfl⟩; exact hle hw hS' y hy⟩
    · rw [CoalitionalGame.shapleyValue_eq_of_forall_ne_univ (hworth hw),
        NTUGame.worth_weightedGame_eq hxN hmax, ← sum_sub_distrib,
        sum_congr rfl fun j _ => by rw [← mul_sub, inv_mul_cancel₀ (hgain j).ne'], sum_const,
        card_univ, nsmul_eq_mul, mul_one, div_self hc.ne', ← inv_mul_cancel₀ (hgain i).ne']
      ring

end GameTheoryLib
