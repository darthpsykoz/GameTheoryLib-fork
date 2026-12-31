module

public import GameTheoryLib.Coalitional.Nucleolus
public import GameTheoryLib.Coalitional.VotingGame
public import Mathlib.Order.Minimal

import GameTheoryLib.Coalitional.Kohlberg
import GameTheoryLib.Coalitional.LeastCore
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Lattice
import Mathlib.Order.WellFounded
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Weighted majority games

In a weighted majority game, every player has a weight, and a coalition wins if the sum of its
weights reaches a quota. Different weights can give the same game. So which weights describe the
players best?

Let exactly one of two complementary coalitions win. If the game has any weights, then the nucleolus
is such a vector of weights, and it gives the largest quota. If there are weights such that all
minimal winning coalitions have the same weight, then the nucleolus has this property too. It is the
only vector of this kind with sum one in which players without influence have the weight zero.
-/

namespace GameTheoryLib.CoalitionalGame

public section

variable {N : Type*}

/-- A winning coalition that needs all of its members.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Definition 21.40. -/
@[expose]
def IsMinimalWinning (G : CoalitionalGame N ℝ) (S : Finset N) : Prop :=
  Minimal (fun S => G.worth S = 1) S

/-- A coalition wins if and only if its members have at least the weight `q` together.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Definition 21.43. -/
structure IsRepresentation (G : CoalitionalGame N ℝ) (q : ℝ) (w : N → ℝ) : Prop where
  /-- The weights are not negative. -/
  nonneg : ∀ i, 0 ≤ w i
  /-- The quota decides who wins. -/
  worth_eq_one_iff : ∀ S, G.worth S = 1 ↔ q ≤ ∑ i ∈ S, w i

/-- All minimal winning coalitions have the same weight.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Definition 21.45. -/
@[expose]
def IsHomogeneous (G : CoalitionalGame N ℝ) (w : N → ℝ) : Prop :=
  ∀ S T, G.IsMinimalWinning S → G.IsMinimalWinning T → ∑ i ∈ S, w i = ∑ i ∈ T, w i

/-- The smallest weight of a minimal winning coalition.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Definition 21.49. -/
@[expose]
noncomputable def quota (G : CoalitionalGame N ℝ) (w : N → ℝ) : ℝ :=
  ⨅ S : {S // G.IsMinimalWinning S}, ∑ i ∈ S.1, w i

/-- A voting game in which exactly one of two complementary coalitions wins. So there are no ties.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Definition 21.42. -/
structure IsStrongVotingGame [Fintype N] [DecidableEq N] (G : CoalitionalGame N ℝ) : Prop
    extends G.IsVotingGame where
  /-- One of the coalitions wins, and the other one loses. -/
  worth_add_worth_compl : ∀ S, G.worth S + G.worth Sᶜ = 1

section Majority

/-- The game in which a coalition wins if it has at least `q` of the votes.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Definition 21.43. -/
@[expose]
noncomputable def majorityGame (q : ℕ) (hq : 0 < q) (votes : N → ℕ) : CoalitionalGame N ℝ where
  worth S := if q ≤ ∑ i ∈ S, votes i then 1 else 0
  worth_empty := by simp [hq.ne']

/-- The votes are weights for their game. -/
theorem isRepresentation_majorityGame {q : ℕ} (hq : 0 < q) (votes : N → ℕ) :
    (majorityGame q hq votes).IsRepresentation q fun i => votes i where
  nonneg i := Nat.cast_nonneg _
  worth_eq_one_iff S := by
    rw [← Nat.cast_sum, Nat.cast_le]
    simp [majorityGame]

/-- If the total number of votes is odd and more than half of them are needed, then exactly one of
two complementary coalitions wins. -/
theorem isStrongVotingGame_majorityGame [Fintype N] [DecidableEq N] {q : ℕ} (hq : 0 < q)
    {votes : N → ℕ} (h : ∑ i, votes i + 1 = 2 * q) :
    (majorityGame q hq votes).IsStrongVotingGame where
  eq_zero_or_eq_one S := by
    simp only [majorityGame]
    split_ifs <;> simp
  worth_eq_one_of_subset {S T} hST hS := by
    simp only [majorityGame] at hS ⊢
    split_ifs at hS with h'
    · exact ite_eq_left (h'.trans (Finset.sum_le_sum_of_subset hST))
    · exact absurd hS zero_ne_one
  worth_add_worth_compl S := by
    have := Finset.sum_add_sum_compl S votes
    simp only [majorityGame]
    split_ifs <;> first | omega | simp

end Majority

variable {G : CoalitionalGame N ℝ} {S T : Finset N} {w x y z : N → ℝ} {q : ℝ} {i : N}

section Quota

/-- Each winning coalition contains a minimal one. -/
theorem exists_isMinimalWinning_subset (hS : G.worth S = 1) : ∃ T ⊆ S, G.IsMinimalWinning T :=
  exists_minimal_le_of_wellFoundedLT (fun S => G.worth S = 1) S hS

/-- A coalition that wins contains a player. -/
theorem IsMinimalWinning.nonempty (hS : G.IsMinimalWinning S) : S.Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  rintro rfl
  simpa using hS.prop

/-- A minimal winning coalition has no null players. -/
theorem IsMinimalWinning.not_isNullPlayer [DecidableEq N] (hS : G.IsMinimalWinning S) (hi : i ∈ S) :
    ¬ G.IsNullPlayer i := by
  intro h
  have h₁ : G.worth (S.erase i) = 1 := by
    rw [← h, Finset.insert_erase hi]
    exact hS.prop
  exact Finset.notMem_erase i S (hS.le_of_le h₁ (Finset.erase_subset i S) hi)

section Finite

variable [Finite N]

/-- The quota is at most the weight of any winning coalition. -/
theorem quota_le (hw : ∀ i, 0 ≤ w i) (hS : G.worth S = 1) : G.quota w ≤ ∑ i ∈ S, w i := by
  obtain ⟨T, hTS, hT⟩ := exists_isMinimalWinning_subset hS
  have := Fintype.ofFinite N
  exact (ciInf_le (Set.finite_range _).bddBelow (⟨T, hT⟩ : {S // G.IsMinimalWinning S})).trans
    (Finset.sum_le_sum_of_subset_of_nonneg hTS fun i _ _ => hw i)

/-- Some minimal winning coalition has the weight `G.quota w`. -/
theorem exists_sum_eq_quota (h : G.worth T = 1) (w : N → ℝ) :
    ∃ S, G.IsMinimalWinning S ∧ ∑ i ∈ S, w i = G.quota w := by
  obtain ⟨T, -, hT⟩ := exists_isMinimalWinning_subset h
  have := Fintype.ofFinite N
  have : Nonempty {S // G.IsMinimalWinning S} := ⟨⟨T, hT⟩⟩
  obtain ⟨S, hS⟩ := exists_eq_ciInf_of_finite (f := fun S : {S // G.IsMinimalWinning S} =>
    ∑ i ∈ S.1, w i)
  exact ⟨S, S.2, hS⟩

/-- The quota is the largest number that all minimal winning coalitions reach. -/
theorem le_quota (h : G.worth T = 1)
    (hq : ∀ S, G.IsMinimalWinning S → q ≤ ∑ i ∈ S, w i) : q ≤ G.quota w := by
  obtain ⟨S, hS, h⟩ := exists_sum_eq_quota h w
  exact h ▸ hq S hS

/-- If all minimal winning coalitions have the same weight, then it is the quota. -/
theorem IsHomogeneous.sum_eq_quota (hw : G.IsHomogeneous w) (hS : G.IsMinimalWinning S) :
    ∑ i ∈ S, w i = G.quota w := by
  obtain ⟨T, hT, h⟩ := exists_sum_eq_quota hS.prop w
  exact (hw S T hS hT).trans h

/-- Every quota can be replaced by the largest one.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Exercise 21.43. -/
theorem IsRepresentation.quota (h : G.IsRepresentation q w) (h₁ : G.worth T = 1) :
    G.IsRepresentation (G.quota w) w where
  nonneg := h.nonneg
  worth_eq_one_iff S := ⟨quota_le h.nonneg, fun hS => (h.worth_eq_one_iff S).mpr
    ((le_quota h₁ fun T hT => (h.worth_eq_one_iff T).mp hT.prop).trans hS)⟩

end Finite

/-- The weights can be given in another unit. -/
theorem IsRepresentation.const_mul (h : G.IsRepresentation q w) {c : ℝ} (hc : 0 < c) :
    G.IsRepresentation (c * q) fun i => c * w i where
  nonneg i := mul_nonneg hc.le (h.nonneg i)
  worth_eq_one_iff S := by
    rw [h.worth_eq_one_iff, ← Finset.mul_sum, mul_le_mul_iff_right₀ hc]

/-- The empty coalition loses, so the quota is positive. -/
theorem IsRepresentation.quota_pos (h : G.IsRepresentation q w) : 0 < q := by
  by_contra! hq
  have := (h.worth_eq_one_iff ∅).mpr (by simpa using hq)
  simp at this

/-- Null players do not matter for the worth of a coalition. -/
private theorem worth_filter_not_isNullPlayer [DecidableEq N] [DecidablePred G.IsNullPlayer]
    (S : Finset N) : G.worth {i ∈ S | ¬ G.IsNullPlayer i} = G.worth S := by
  have h (T : Finset N) (hT : ∀ i ∈ T, G.IsNullPlayer i) (R : Finset N) :
      G.worth (T ∪ R) = G.worth R := by
    induction T using Finset.induction_on with
    | empty => simp
    | insert i T _ ih =>
      rw [Finset.insert_union, hT i (by simp), ih fun j hj => hT j (by simp [hj])]
  conv_rhs => rw [← Finset.filter_union_filter_not_eq (p := G.IsNullPlayer) S]
  exact (h _ (fun i hi => (Finset.mem_filter.mp hi).2) _).symm

/-- **Null players do not need a weight.** If all minimal winning coalitions have the same weight,
then this and the description of the game remain true if all null players get the weight zero.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Theorem 21.53. -/
theorem IsRepresentation.exists_isHomogeneous [DecidableEq N] (h : G.IsRepresentation q w)
    (hw : G.IsHomogeneous w) : ∃ y, G.IsRepresentation q y ∧ G.IsHomogeneous y ∧
      ∀ i, G.IsNullPlayer i → y i = 0 := by
  classical
  have hsum (S : Finset N) : ∑ i ∈ S, (if G.IsNullPlayer i then 0 else w i) =
      ∑ i ∈ S with ¬ G.IsNullPlayer i, w i := by
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun i _ => (ite_not _ _ _).symm
  refine ⟨fun i => if G.IsNullPlayer i then 0 else w i, ⟨fun i => ?_, fun S => ?_⟩,
    fun S T hS hT => ?_, fun i hi => ite_eq_left hi⟩
  · split_ifs
    exacts [le_rfl, h.nonneg i]
  · rw [hsum, ← h.worth_eq_one_iff, worth_filter_not_isNullPlayer]
  · rw [hsum, hsum, Finset.filter_true_of_mem fun i hi => hS.not_isNullPlayer hi,
      Finset.filter_true_of_mem fun i hi => hT.not_isNullPlayer hi]
    exact hw S T hS hT

end Quota

namespace IsStrongVotingGame

variable [Fintype N] [DecidableEq N] (hG : G.IsStrongVotingGame)
include hG

/-- The coalition of all players wins. -/
theorem worth_univ : G.worth Finset.univ = 1 := by
  simpa using hG.worth_add_worth_compl Finset.univ

/-- If a coalition does not win, then the others win. -/
theorem worth_compl_eq_one (hS : G.worth S ≠ 1) : G.worth Sᶜ = 1 := by
  have := hG.worth_add_worth_compl S
  rwa [(hG.eq_zero_or_eq_one S).resolve_right hS, zero_add] at this

/-- If a coalition wins, then the others do not win. -/
theorem worth_compl_ne_one (hS : G.worth S = 1) : G.worth Sᶜ ≠ 1 := fun h => by
  have := hG.worth_add_worth_compl S
  rw [hS, h] at this
  norm_num at this

/-- **Weights with sum one describe the game if and only if every winning coalition has more than
half of the weight.**

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Theorem 21.50, for imputations. -/
theorem isRepresentation_quota_iff (hw : ∀ i, 0 ≤ w i) (hw₁ : ∑ i, w i = 1) :
    G.IsRepresentation (G.quota w) w ↔ 1 / 2 < G.quota w := by
  constructor
  · intro h
    obtain ⟨S, hS, hq⟩ := exists_sum_eq_quota hG.worth_univ w
    have h₁ := (h.worth_eq_one_iff Sᶜ).not.mp (hG.worth_compl_ne_one hS.prop)
    have h₂ := Finset.sum_add_sum_compl S w
    linarith
  · refine fun h => ⟨hw, fun S => ⟨quota_le hw, fun hS => by_contra fun hne => ?_⟩⟩
    have h₁ := quota_le hw (hG.worth_compl_eq_one hne)
    have h₂ := Finset.sum_add_sum_compl S w
    linarith

private theorem nonneg_of_mem_imputations (hx : x ∈ G.imputations) (i : N) : 0 ≤ x i := by
  refine le_trans ?_ (hx.2 i)
  rcases hG.eq_zero_or_eq_one {i} with h | h <;> simp [h]

/-- If a player wins alone, then every winning coalition needs this player. -/
private theorem mem_of_worth_singleton (hi : G.worth {i} = 1) (hS : G.worth S = 1) : i ∈ S := by
  by_contra h
  exact hG.worth_compl_ne_one hS (hG.worth_eq_one_of_subset (by simpa using h) hi)

/-- There is exactly one nucleolus. -/
theorem existsUnique_mem_nucleolus : ∃! x, x ∈ G.nucleolus := by
  refine CoalitionalGame.existsUnique_mem_nucleolus ?_
  suffices ∃ i, ∀ j, j ≠ i → G.worth {j} = 0 by
    obtain ⟨i, hi⟩ := this
    refine ⟨Pi.single i 1, by simp [hG.worth_univ], fun j => ?_⟩
    rcases eq_or_ne j i with rfl | hj
    · rcases hG.eq_zero_or_eq_one {j} with h | h <;> simp [h]
    · simp [hi j hj, hj]
  by_cases h : ∃ i, G.worth {i} = 1
  · obtain ⟨i, hi⟩ := h
    exact ⟨i, fun j hj => (hG.eq_zero_or_eq_one {j}).resolve_right fun hj' =>
      hj (Finset.mem_singleton.mp (hG.mem_of_worth_singleton hi hj')).symm⟩
  · obtain ⟨T, -, hT⟩ := exists_isMinimalWinning_subset hG.worth_univ
    obtain ⟨i, -⟩ := hT.nonempty
    exact ⟨i, fun j _ => (hG.eq_zero_or_eq_one {j}).resolve_right fun hj => h ⟨j, hj⟩⟩

/-- **The nucleolus gives the largest quota.**

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Theorem 21.51, where `w` is an
imputation. -/
theorem quota_le_quota_of_mem_nucleolus (hx : x ∈ G.nucleolus) (hw : ∀ i, 0 ≤ w i)
    (hw₁ : ∑ i, w i = 1) : G.quota w ≤ G.quota x := by
  have hx₀ := hG.nonneg_of_mem_imputations hx.1
  have hx₁ : ∑ i, x i = 1 := hx.1.1.trans hG.worth_univ
  have hq : G.quota w ≤ 1 := hw₁ ▸ quota_le hw hG.worth_univ
  refine le_quota hG.worth_univ fun S hS => ?_
  by_cases h : ∀ i, G.worth {i} ≤ w i
  · have hmem : x ∈ G.epsilonCore (1 - G.quota w) := by
      refine mem_epsilonCore_of_mem_nucleolus ⟨w, ⟨?_, fun T _ _ => ?_⟩, ?_, h⟩ hx
      · rw [hw₁, hG.worth_univ]
      · rcases hG.eq_zero_or_eq_one T with hT | hT
        · linarith [Finset.sum_nonneg fun i (_ : i ∈ T) => hw i]
        · linarith [quota_le hw hT]
      · rw [hw₁, hG.worth_univ]
    by_cases hS' : S = Finset.univ
    · rwa [hS', hx₁]
    · have := hmem.2 S hS.nonempty hS'
      rw [hS.prop] at this
      linarith
  · push Not at h
    obtain ⟨i, hi⟩ := h
    have hi' : G.worth {i} = 1 :=
      (hG.eq_zero_or_eq_one {i}).resolve_left fun h => (hw i).not_gt (h ▸ hi)
    calc G.quota w ≤ 1 := hq
      _ ≤ x i := hi' ▸ hx.1.2 i
      _ ≤ _ := Finset.single_le_sum (fun j _ => hx₀ j) (hG.mem_of_worth_singleton hi' hS.prop)

/-- Weights for the game can be changed to weights with sum one. -/
private theorem exists_normalized (h : G.IsRepresentation q w) :
    ∃ c, 0 < c ∧ ∑ i, c * w i = 1 := by
  have h₁ : 0 < ∑ i, w i := h.quota_pos.trans_le ((h.worth_eq_one_iff _).mp hG.worth_univ)
  exact ⟨(∑ i, w i)⁻¹, inv_pos.mpr h₁, by rw [← Finset.mul_sum, inv_mul_cancel₀ h₁.ne']⟩

/-- **The nucleolus describes the game**, if there are any weights that describe it.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Theorem 21.52. -/
theorem isRepresentation_of_mem_nucleolus (hx : x ∈ G.nucleolus) (h : G.IsRepresentation q w) :
    G.IsRepresentation (G.quota x) x := by
  obtain ⟨c, hc, hsum⟩ := hG.exists_normalized h
  have h' := (h.const_mul hc).quota hG.worth_univ
  rw [hG.isRepresentation_quota_iff (hG.nonneg_of_mem_imputations hx.1)
    (hx.1.1.trans hG.worth_univ)]
  exact ((hG.isRepresentation_quota_iff h'.nonneg hsum).mp h').trans_le
    (hG.quota_le_quota_of_mem_nucleolus hx h'.nonneg hsum)

/-- If `y` gives all minimal winning coalitions the same weight, more than one half, then no other
vector gives them as much. Otherwise, follow the line from `y` through the other vector `z` until a
player `j` who had a weight in `y` has none. The vector there still gives each winning coalition
more than one half. But `j` has some influence, so there are two winning coalitions that have only
`j` in common. Together they would have a weight of more than one. -/
private theorem eq_of_quota_le (hy : ∀ i, 0 ≤ y i) (hy₁ : ∑ i, y i = 1) (hh : G.IsHomogeneous y)
    (hn : ∀ i, G.IsNullPlayer i → y i = 0) (hq : 1 / 2 < G.quota y) (hz : ∀ i, 0 ≤ z i)
    (hz₁ : ∑ i, z i = 1) (h : G.quota y ≤ G.quota z) : z = y := by
  by_contra hne
  have hex : ∃ i, z i < y i := by
    by_contra! hle
    exact hne (funext fun i => ((Finset.sum_eq_sum_iff_of_le fun i _ => hle i).mp
      (hy₁.trans hz₁.symm) i (Finset.mem_univ i)).symm)
  obtain ⟨j, hj, hmin⟩ := Finset.exists_min_image {i | z i < y i} (fun i => y i / (y i - z i))
    (by simpa [Finset.filter_nonempty_iff] using hex)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj hmin
  have hj₀ : 0 < y j - z j := sub_pos.mpr hj
  obtain ⟨t, ht⟩ : ∃ t, t = y j / (y j - z j) := ⟨_, rfl⟩
  have ht₀ : 0 ≤ t := ht ▸ div_nonneg (hy j) hj₀.le
  have htj : t * (y j - z j) = y j := by rw [ht, div_mul_cancel₀ _ hj₀.ne']
  let v (i : N) : ℝ := y i + t * (z i - y i)
  have hv (i : N) : 0 ≤ v i := by
    rcases lt_or_ge (z i) (y i) with hi | hi
    · have := (le_div_iff₀ (sub_pos.mpr hi)).mp (ht ▸ hmin i hi)
      simp only [v]
      linarith
    · exact add_nonneg (hy i) (mul_nonneg ht₀ (sub_nonneg.mpr hi))
  have hvsum (S : Finset N) : ∑ i ∈ S, v i = ∑ i ∈ S, y i + t * (∑ i ∈ S, z i - ∑ i ∈ S, y i) := by
    simp only [v, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
  have hvq {S : Finset N} (hS : G.worth S = 1) : 1 / 2 < ∑ i ∈ S, v i := by
    refine (hq.trans_le (le_quota hG.worth_univ fun T hT => ?_)).trans_le (quota_le hv hS)
    rw [hvsum, hh.sum_eq_quota hT]
    exact le_add_of_nonneg_right (mul_nonneg ht₀
      (sub_nonneg.mpr (h.trans (quota_le hz hT.prop))))
  have hvj : v j = 0 := by
    simp only [v]
    linarith
  have hnull : ¬ G.IsNullPlayer j := fun h => (hn j h ▸ hj).not_ge (hz j)
  simp only [IsNullPlayer, not_forall] at hnull
  obtain ⟨S, hS⟩ := hnull
  have hS₀ : G.worth S ≠ 1 := fun h =>
    hS ((hG.worth_eq_one_of_subset (Finset.subset_insert j S) h).trans h.symm)
  have hS₁ : G.worth (insert j S) = 1 := (hG.eq_zero_or_eq_one _).resolve_left fun h =>
    hS (h.trans ((hG.eq_zero_or_eq_one S).resolve_right hS₀).symm)
  have hjS : j ∉ S := fun h => hS (by rw [Finset.insert_eq_of_mem h])
  have h₁ := hvq hS₁
  have h₂ := hvq (hG.worth_compl_eq_one hS₀)
  have h₃ := Finset.sum_add_sum_compl S v
  rw [Finset.sum_insert hjS, hvj, zero_add] at h₁
  rw [hvsum Finset.univ, hy₁, hz₁] at h₃
  linarith

/-- **Homogeneous weights are the nucleolus.** Suppose that all minimal winning coalitions have the
same weight, that null players have no weight, and that the sum of the weights is one. Then the
weights are the nucleolus. In particular, there is at most one such vector of weights.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Theorem 21.54. -/
theorem mem_nucleolus_of_isHomogeneous (h : G.IsRepresentation q y) (hh : G.IsHomogeneous y)
    (hn : ∀ i, G.IsNullPlayer i → y i = 0) (hy : ∑ i, y i = 1) : y ∈ G.nucleolus := by
  obtain ⟨x, hx, -⟩ := hG.existsUnique_mem_nucleolus
  rwa [← hG.eq_of_quota_le h.nonneg hy hh hn
    ((hG.isRepresentation_quota_iff h.nonneg hy).mp (h.quota hG.worth_univ))
    (hG.nonneg_of_mem_imputations hx.1) (hx.1.1.trans hG.worth_univ)
    (hG.quota_le_quota_of_mem_nucleolus hx h.nonneg hy)]

/-- If there are weights for the game such that all minimal winning coalitions have the same weight,
then the nucleolus also gives them the same weight.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Theorem 21.54. -/
theorem isHomogeneous_of_mem_nucleolus (hx : x ∈ G.nucleolus) (h : G.IsRepresentation q w)
    (hh : G.IsHomogeneous w) : G.IsHomogeneous x := by
  obtain ⟨y, hy, hhy, hn⟩ := h.exists_isHomogeneous hh
  obtain ⟨c, hc, hsum⟩ := hG.exists_normalized hy
  have hhc : G.IsHomogeneous fun i => c * y i := fun S T hS hT => by
    rw [← Finset.mul_sum, ← Finset.mul_sum, hhy S T hS hT]
  rwa [nucleolus_subsingleton hx (hG.mem_nucleolus_of_isHomogeneous (hy.const_mul hc) hhc
    (fun i hi => by rw [hn i hi, mul_zero]) hsum)]

end IsStrongVotingGame

end

end GameTheoryLib.CoalitionalGame
