module

public import GameTheoryLib.Coalitional.NTU
public import GameTheoryLib.Coalitional.WeightedShapley

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The egalitarian value of games without transferable utility

Each coalition gives the same gain to all of its members, on top of what they get from smaller
coalitions. The gain is as large as the coalition can reach. With weights, the gains are
proportional to the weights.

* There is exactly one potential: a number for each coalition such that the contributions of the
  members, times their weights, are payoffs on the boundary of what the coalition can reach
  (`IsPotential.eq_potential`, `isPotential_potential`).
* The payoffs from the potential are exactly the egalitarian solution of Kalai and Samet
  (`isEgalitarianSolution_iff`).
* With transferable utility, the value is the weighted Shapley value
  (`egalitarianValue_toNTUGame`). If only all players together can gain something, then it is the
  proportional solution of the bargaining problem (`egalitarianValue_of_bargaining`).
* If a coalition can reach more, then its members do not lose (`egalitarianValue_mono`).

Reference: McLean, *Values of Non-Transferable Utility Games*, Handbook of Game Theory 3 (2002),
ch. 55, §§6 and 7.1. The chapter does not prove these facts.
-/

namespace GameTheoryLib.NTUGame

public section

open Finset

variable {N : Type*} {V W : NTUGame N} {w : N → ℝ} {S : Finset N} {x y : N → ℝ}

/-- The coalition `S` can reach the payoffs `x`, and it cannot give more to all of its members. -/
@[expose]
def IsBoundaryPayoff (V : NTUGame N) (S : Finset N) (x : N → ℝ) : Prop :=
  x ∈ V.feasible S ∧ ∀ y ∈ V.feasible S, ∃ i ∈ S, y i ≤ x i

/-- Each coalition can reach some payoffs, but it cannot give more and more to all its members. -/
@[expose]
def HasLimits (V : NTUGame N) : Prop :=
  ∀ S : Finset N, S.Nonempty → (V.feasible S).Nonempty ∧
    ∀ x : N → ℝ, ∃ t : ℝ, (fun i => x i + t) ∉ V.feasible S

theorem isBoundaryPayoff_congr (h : ∀ i ∈ S, x i = y i) :
    V.IsBoundaryPayoff S x ↔ V.IsBoundaryPayoff S y := by
  refine and_congr ⟨fun hx => V.mem_of_le S x hx y fun i hi => (h i hi).ge,
    fun hy => V.mem_of_le S y hy x fun i hi => (h i hi).le⟩ (forall₂_congr fun z _ => ?_)
  exact exists_congr fun i => and_congr_right fun hi => by rw [h i hi]

/-- There is a largest common gain. -/
private theorem exists_gain (hV : V.HasLimits) (hw : ∀ i, 0 < w i) (hS : S.Nonempty) (q : N → ℝ) :
    V.IsBoundaryPayoff S fun i => w i * (sSup {t | (fun i => w i * (t - q i)) ∈ V.feasible S} -
      q i) := by
  obtain ⟨⟨x, hx⟩, hlim⟩ := hV S hS
  set A : Set ℝ := {t | (fun i => w i * (t - q i)) ∈ V.feasible S}
  have hmem {y : N → ℝ} (hy : y ∈ V.feasible S) : S.inf' hS (fun i => q i + y i / w i) ∈ A := by
    refine V.mem_of_le S y hy _ fun i hi => ?_
    have h₁ : S.inf' hS (fun i => q i + y i / w i) ≤ q i + y i / w i :=
      inf'_le (fun i => q i + y i / w i) hi
    rw [← le_div_iff₀' (hw i)]
    linarith
  have hclosed : IsClosed A := (V.isClosed_feasible S).preimage (by fun_prop)
  have hbdd : BddAbove A := by
    obtain ⟨K, hK⟩ := hlim fun i => -(w i * q i)
    refine ⟨∑ i ∈ S, |K| / w i, fun t ht => ?_⟩
    obtain ⟨i, hi, hlt⟩ : ∃ i ∈ S, w i * (t - q i) < -(w i * q i) + K := by
      by_contra! h
      exact hK (V.mem_of_le S _ ht _ h)
    have h₁ : t ≤ |K| / w i := by
      rw [le_div_iff₀ (hw i)]
      linarith [le_abs_self K]
    exact h₁.trans (single_le_sum (f := fun i => |K| / w i)
      (fun i _ => div_nonneg (abs_nonneg K) (hw i).le) hi)
  refine ⟨hclosed.csSup_mem ⟨_, hmem hx⟩ hbdd, fun y hy => ?_⟩
  obtain ⟨i, hi, h⟩ := exists_mem_eq_inf' hS fun i => q i + y i / w i
  refine ⟨i, hi, ?_⟩
  have h₁ := le_csSup hbdd (hmem hy)
  rw [h] at h₁
  rw [← div_le_iff₀' (hw i)]
  linarith

variable [DecidableEq N]

/-- A potential for the weights `w` gives a number to each coalition. The contribution of each
member to this number, times the weight of the member, is a payoff. These payoffs must be on the
boundary of what the coalition can reach.

Reference: McLean, *Values of Non-Transferable Utility Games* (2002), §7.1, after Hart & Mas-Colell
(1989). -/
@[expose]
def IsPotential (V : NTUGame N) (w : N → ℝ) (P : Finset N → ℝ) : Prop :=
  P ∅ = 0 ∧ ∀ S : Finset N, S.Nonempty →
    V.IsBoundaryPayoff S fun i => w i * (P S - P (S.erase i))

/-- The potential of a coalition. It is the largest number that the coalition can reach, given the
potentials of the smaller coalitions. -/
noncomputable def potential (V : NTUGame N) (w : N → ℝ) (S : Finset N) : ℝ :=
  if S = ∅ then 0 else sSup {t | (fun i => w i * (t - if i ∈ S then
    potential V w (S.erase i) else 0)) ∈ V.feasible S}
termination_by S.card
decreasing_by exact card_erase_lt_of_mem ‹_›

/-- **The potential exists.** -/
theorem isPotential_potential (hV : V.HasLimits) (hw : ∀ i, 0 < w i) :
    V.IsPotential w (V.potential w) := by
  refine ⟨by rw [potential]; simp, fun S hS => ?_⟩
  have h := exists_gain hV hw hS fun i => if i ∈ S then V.potential w (S.erase i) else 0
  have h₁ : V.potential w S = sSup {t | (fun i => w i * (t - if i ∈ S then
      V.potential w (S.erase i) else 0)) ∈ V.feasible S} := by
    rw [potential, ite_eq_right hS.ne_empty]
  rw [← h₁] at h
  refine (isBoundaryPayoff_congr fun i hi => ?_).1 h
  rw [ite_eq_left hi]

/-- If each coalition can reach at least as much in `W` as in `V`, then the potentials in `W` are at
least as large. -/
theorem IsPotential.mono {P Q : Finset N → ℝ} (hP : V.IsPotential w P) (hQ : W.IsPotential w Q)
    (hw : ∀ i, 0 < w i) (h : ∀ S, V.feasible S ⊆ W.feasible S) (S : Finset N) : P S ≤ Q S := by
  induction S using Finset.strongInduction with
  | H S ih =>
    rcases S.eq_empty_or_nonempty with rfl | hS
    · rw [hP.1, hQ.1]
    · obtain ⟨i, hi, hle⟩ := (hQ.2 S hS).2 _ (h S (hP.2 S hS).1)
      have h₁ := le_of_mul_le_mul_left hle (hw i)
      linarith [ih _ (erase_ssubset hi)]

/-- **The potential is unique.**

Reference: McLean, *Values of Non-Transferable Utility Games* (2002), Theorem 7.1.2. -/
theorem IsPotential.eq_potential {P : Finset N → ℝ} (hP : V.IsPotential w P) (hV : V.HasLimits)
    (hw : ∀ i, 0 < w i) : P = V.potential w :=
  have h := isPotential_potential hV hw
  funext fun S => (hP.mono h hw (fun _ => subset_rfl) S).antisymm
    (h.mono hP hw (fun _ => subset_rfl) S)

/-- The payoffs `x S` of the members of each coalition `S` are an egalitarian solution if they are
on the boundary of what `S` can reach, and if each coalition `T` has a dividend `α T` such that each
player collects the dividends of their own coalitions, times the own weight.

Reference: McLean, *Values of Non-Transferable Utility Games* (2002), Definition 6.1.1, after
Kalai & Samet (1985). -/
@[expose]
def IsEgalitarianSolution (V : NTUGame N) (w : N → ℝ) (x : Finset N → N → ℝ) : Prop :=
  (∀ S : Finset N, S.Nonempty → V.IsBoundaryPayoff S (x S)) ∧
    ∃ α : Finset N → ℝ, ∀ S, ∀ i ∈ S, x S i = w i * ∑ T ∈ S.powerset with i ∈ T, α T

private theorem sum_sub_sum_erase (α : Finset N → ℝ) (S : Finset N) (i : N) :
    ∑ T ∈ S.powerset, α T - ∑ T ∈ (S.erase i).powerset, α T =
      ∑ T ∈ S.powerset with i ∈ T, α T := by
  have h : (S.erase i).powerset = {T ∈ S.powerset | i ∉ T} := by
    ext T
    simp [subset_erase]
  rw [sub_eq_iff_eq_add, h, sum_filter_add_sum_filter_not]

/-- **There is exactly one egalitarian solution.** It comes from the potential.

Reference: McLean, *Values of Non-Transferable Utility Games* (2002), Remark 6.1.4 and Theorem
7.1.2. -/
theorem isEgalitarianSolution_iff (hV : V.HasLimits) (hw : ∀ i, 0 < w i) {x : Finset N → N → ℝ} :
    V.IsEgalitarianSolution w x ↔
      ∀ S, ∀ i ∈ S, x S i = w i * (V.potential w S - V.potential w (S.erase i)) := by
  constructor
  · rintro ⟨h₁, α, h₂⟩ S i hi
    have hP : V.IsPotential w fun S => ∑ T ∈ S.powerset, α T - α ∅ := by
      refine ⟨by simp, fun S hS => (isBoundaryPayoff_congr fun i hi => ?_).1 (h₁ S hS)⟩
      rw [h₂ S i hi, sub_sub_sub_cancel_right, sum_sub_sum_erase]
    rw [← hP.eq_potential hV hw, sub_sub_sub_cancel_right, sum_sub_sum_erase, h₂ S i hi]
  · intro h
    have hP := isPotential_potential hV hw
    refine ⟨fun S hS => (isBoundaryPayoff_congr (h S)).2 (hP.2 S hS), ?_⟩
    let G : CoalitionalGame N ℝ := ⟨V.potential w, hP.1⟩
    refine ⟨G.dividend, fun S i hi => ?_⟩
    rw [h S i hi, ← sum_sub_sum_erase, G.sum_powerset_dividend, G.sum_powerset_dividend]

variable [Fintype N]

/-- The egalitarian value for the weights `w`: what the players get if all of them work together.

Reference: McLean, *Values of Non-Transferable Utility Games* (2002), Definition 6.1.2. -/
@[expose]
noncomputable def egalitarianValue (V : NTUGame N) (w : N → ℝ) (i : N) : ℝ :=
  w i * (V.potential w univ - V.potential w (univ.erase i))

/-- **Efficiency.** All players together can reach the value, and they cannot give more to all. -/
theorem isBoundaryPayoff_egalitarianValue [Nonempty N] (hV : V.HasLimits) (hw : ∀ i, 0 < w i) :
    V.IsBoundaryPayoff univ (V.egalitarianValue w) :=
  (isPotential_potential hV hw).2 univ univ_nonempty

/-- **Monotonicity.** If a coalition `T` can reach more, and all others can reach the same as
before, then no member of `T` loses.

Reference: McLean, *Values of Non-Transferable Utility Games* (2002), §6.2, Axiom E4. -/
theorem egalitarianValue_mono (hV : V.HasLimits) (hW : W.HasLimits) (hw : ∀ i, 0 < w i)
    {T : Finset N} (hT : V.feasible T ⊆ W.feasible T)
    (h : ∀ S, S ≠ T → V.feasible S = W.feasible S) {i : N} (hi : i ∈ T) :
    V.egalitarianValue w i ≤ W.egalitarianValue w i := by
  have hP := isPotential_potential hV hw
  have hQ := isPotential_potential hW hw
  have hsub (S : Finset N) : V.feasible S ⊆ W.feasible S := by
    rcases eq_or_ne S T with rfl | hS
    · exact hT
    · exact (h S hS).subset
  -- The coalitions without `i` have the same potential in both games.
  have hsame (S : Finset N) (hS : i ∉ S) : V.potential w S = W.potential w S := by
    induction S using Finset.strongInduction with
    | H S ih =>
      rcases S.eq_empty_or_nonempty with rfl | hne
      · rw [hP.1, hQ.1]
      · refine (hP.mono hQ hw hsub S).antisymm ?_
        have h₁ := (hQ.2 S hne).1
        rw [← h S fun hST => hS (hST ▸ hi)] at h₁
        obtain ⟨j, hj, hle⟩ := (hP.2 S hne).2 _ h₁
        have h₂ := le_of_mul_le_mul_left hle (hw j)
        linarith [ih _ (erase_ssubset hj) fun h' => hS (mem_of_mem_erase h')]
  rw [egalitarianValue, egalitarianValue, hsame _ (notMem_erase i univ)]
  have := hP.mono hQ hw hsub univ
  exact mul_le_mul_of_nonneg_left (by linarith) (hw i).le

/-- **Individual rationality.** Let `d i` be what player `i` can reach alone. Suppose that a player
who joins a coalition does no harm: if the coalition can reach payoffs with at least `d j` for each
member, then it can still reach them with the new player, who gets `d i`. Then each player gets at
least `d i`.

Reference: McLean, *Values of Non-Transferable Utility Games* (2002), §6.2, Axiom E1. -/
theorem le_egalitarianValue (hV : V.HasLimits) (hw : ∀ i, 0 < w i) {d : N → ℝ}
    (hd : ∀ i, d ∈ V.feasible {i})
    (h : ∀ (S : Finset N) (i : N), i ∉ S → ∀ x ∈ V.feasible S, (∀ j ∈ S, d j ≤ x j) → x i = d i →
      S.Nonempty → x ∈ V.feasible (insert i S)) (i : N) : d i ≤ V.egalitarianValue w i := by
  have hP := isPotential_potential hV hw
  have key (S : Finset N) : ∀ i ∈ S, d i ≤ w i * (V.potential w S - V.potential w (S.erase i)) := by
    induction S using Finset.strongInduction with
    | H S ih =>
      intro i hi
      rcases (S.erase i).eq_empty_or_nonempty with he | hne
      · obtain rfl : S = {i} := by
          rw [← insert_erase hi, he]
          rfl
        obtain ⟨j, hj, hle⟩ := (hP.2 {i} (singleton_nonempty i)).2 d (hd i)
        obtain rfl := mem_singleton.1 hj
        exact hle
      · -- The others keep what they have without player `i`.
        let x : N → ℝ := fun j => if j = i then d i else
          w j * (V.potential w (S.erase i) - V.potential w ((S.erase i).erase j))
        have hxj {j : N} (hj : j ∈ S.erase i) : x j =
            w j * (V.potential w (S.erase i) - V.potential w ((S.erase i).erase j)) :=
          ite_eq_right (ne_of_mem_erase hj)
        have hx : x ∈ V.feasible S := by
          have h₁ := h (S.erase i) i (notMem_erase i S) x
            (V.mem_of_le _ _ (hP.2 _ hne).1 _ fun j hj => (hxj hj).le)
            (fun j hj => (ih _ (erase_ssubset hi) j hj).trans (hxj hj).ge) (ite_eq_left rfl) hne
          rwa [insert_erase hi] at h₁
        obtain ⟨j, hj, hle⟩ := (hP.2 S ⟨i, hi⟩).2 x hx
        by_cases hji : j = i
        · subst hji
          exact (show x j = d j from ite_eq_left rfl) ▸ hle
        · rw [hxj (mem_erase.2 ⟨hji, hj⟩)] at hle
          have h₁ := le_of_mul_le_mul_left hle (hw j)
          have h₂ := ih _ (erase_ssubset hj) i (mem_erase.2 ⟨Ne.symm hji, hi⟩)
          rw [erase_right_comm] at h₂
          refine h₂.trans (mul_le_mul_of_nonneg_left ?_ (hw i).le)
          linarith
  exact key univ i (mem_univ i)

/-! ### Two special cases -/

omit [DecidableEq N] [Fintype N] in
private theorem isBoundaryPayoff_toNTUGame (G : CoalitionalGame N ℝ) (hS : S.Nonempty)
    (h : ∑ i ∈ S, x i = G.worth S) : G.toNTUGame.IsBoundaryPayoff S x := by
  refine ⟨h.le, fun y hy => ?_⟩
  by_contra! hlt
  exact absurd ((sum_lt_sum_of_nonempty hS hlt).trans_le hy) (h ▸ lt_irrefl _)

omit [DecidableEq N] [Fintype N] in
/-- A game with transferable utility has limits. -/
theorem hasLimits_toNTUGame (G : CoalitionalGame N ℝ) : G.toNTUGame.HasLimits := by
  refine fun S hS => ⟨⟨fun _ => G.worth S / #S, ?_⟩, fun x => ?_⟩
  · have : (#S : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hS.card_ne_zero
    change ∑ _ ∈ S, G.worth S / #S ≤ G.worth S
    rw [sum_const, nsmul_eq_mul, mul_div_cancel₀ _ this]
  · have hcard : (0 : ℝ) < #S := Nat.cast_pos.2 hS.card_pos
    refine ⟨(G.worth S - ∑ i ∈ S, x i + 1) / #S, fun h => ?_⟩
    change ∑ i ∈ S, (x i + (G.worth S - ∑ k ∈ S, x k + 1) / #S) ≤ G.worth S at h
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hcard.ne'] at h
    linarith

/-- **With transferable utility, this is the weighted Shapley value.**

Reference: McLean, *Values of Non-Transferable Utility Games* (2002), §6.1. -/
theorem egalitarianValue_toNTUGame (G : CoalitionalGame N ℝ) (hw : ∀ i, 0 < w i) :
    G.toNTUGame.egalitarianValue w = G.weightedShapleyValue w := by
  have hP : G.toNTUGame.IsPotential w (G.weightedPotential w) := by
    refine ⟨by simp [CoalitionalGame.weightedPotential], fun S hS => ?_⟩
    exact isBoundaryPayoff_toNTUGame G hS (G.sum_mul_weightedPotential_sub hw S)
  ext i
  rw [egalitarianValue, ← hP.eq_potential (hasLimits_toNTUGame G) hw,
    G.weightedShapleyValue_eq_weightedPotential_sub]

/-- **If smaller coalitions cannot gain anything, then this is the proportional solution.** All
players get `d i` and the same gain, times their weights.

Reference: McLean, *Values of Non-Transferable Utility Games* (2002), §6.1. -/
theorem egalitarianValue_of_bargaining (hV : V.HasLimits) (hw : ∀ i, 0 < w i)
    {d : N → ℝ} (h : ∀ S : Finset N, S ≠ univ → V.feasible S = {x | ∀ i ∈ S, x i ≤ d i}) :
    ∃ t : ℝ, V.egalitarianValue w = fun i => d i + t * w i := by
  have hP := isPotential_potential hV hw
  have key (S : Finset N) (hS : S ≠ univ) : V.potential w S = ∑ i ∈ S, d i / w i := by
    induction S using Finset.strongInduction with
    | H S ih =>
      rcases S.eq_empty_or_nonempty with rfl | hne
      · rw [hP.1, sum_empty]
      · have hsum (i : N) (hi : i ∈ S) : V.potential w (S.erase i) + d i / w i =
            ∑ i ∈ S, d i / w i := by
          rw [ih _ (erase_ssubset hi) fun h' => notMem_erase i S (h' ▸ mem_univ i),
            sum_erase_add _ _ hi]
        have h₁ := hP.2 S hne
        rw [IsBoundaryPayoff, h S hS] at h₁
        refine le_antisymm ?_ ?_
        · obtain ⟨i, hi⟩ := hne
          have h₂ := h₁.1 i hi
          rw [← le_div_iff₀' (hw i)] at h₂
          linarith [hsum i hi]
        · obtain ⟨i, hi, h₂⟩ := h₁.2 d fun i _ => le_rfl
          rw [← div_le_iff₀' (hw i)] at h₂
          linarith [hsum i hi]
  refine ⟨V.potential w univ - ∑ i, d i / w i, funext fun i => ?_⟩
  have h' : univ.erase i ≠ univ := fun h' => notMem_erase i univ (by rw [h']; exact mem_univ i)
  rw [egalitarianValue, key _ h', ← sum_erase_add _ _ (mem_univ i)]
  have := (hw i).ne'
  field_simp
  ring

end

end GameTheoryLib.NTUGame
