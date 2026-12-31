module

public import GameTheoryLib.Coalitional.Balanced
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Topology.Algebra.Monoid
public import Mathlib.Topology.Instances.Real.Lemmas

import GameTheoryLib.MathlibExtras.KKMS
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Order.Compact

/-!
# Coalitional games without transferable utility

Sometimes the members of a coalition cannot transfer utility to each other. Then the coalition does
not have a single worth, but a set of payoffs that it can reach. Payoffs are in the core if all
players together can reach them, and no coalition can give more to all of its members.

* **Scarf's theorem**: the core of a balanced game is not empty.
* A game with transferable utility is a special case. It has the same core, and it is balanced in
  the old sense if and only if it is balanced in the new sense.

The proof of Scarf's theorem starts far below all payoffs, at a point that depends on a point of a
simplex. From there, all payoffs grow at the same speed until no coalition can improve on them. The
coalitions that can reach the last payoffs give a closed cover of the simplex. Then the theorem of
Knaster, Kuratowski, Mazurkiewicz and Shapley gives payoffs that are possible for a balanced
collection of coalitions, and hence for all players together.
-/

namespace GameTheoryLib

public section

open Finset

/-- A game without transferable utility. For each coalition, it gives the payoffs of all players
such that the members of the coalition can reach their own part. The other payoffs do not matter.
The empty coalition has no meaning.

Reference: Kannai, *The Core and Balancedness*, in: *Handbook of Game Theory*, vol. 1 (1992),
equations (5.2) and (5.3). -/
structure NTUGame (N : Type*) where
  /-- The payoffs that a coalition can reach. -/
  feasible : Finset N → Set (N → ℝ)
  /-- The limit of possible payoffs is possible. -/
  isClosed_feasible : ∀ S, IsClosed (feasible S)
  /-- The members of a coalition can also take less. -/
  mem_of_le : ∀ S, ∀ x ∈ feasible S, ∀ y : N → ℝ, (∀ i ∈ S, y i ≤ x i) → y ∈ feasible S

namespace NTUGame

variable {N : Type*} [Fintype N] {V : NTUGame N} {x : N → ℝ}

/-- No coalition can give more to all of its members. -/
@[expose]
def IsUnimprovable (V : NTUGame N) (x : N → ℝ) : Prop :=
  ∀ S : Finset N, S.Nonempty → ∀ z ∈ V.feasible S, ∃ i ∈ S, z i ≤ x i

/-- The core of a game without transferable utility.

Reference: Kannai, *The Core and Balancedness*, in: *Handbook of Game Theory*, vol. 1 (1992),
§5. -/
@[expose]
def core (V : NTUGame N) : Set (N → ℝ) := {x | x ∈ V.feasible univ ∧ V.IsUnimprovable x}

/-- A game is balanced if all players together can reach all payoffs that are possible for each
coalition with a positive weight, for all balanced weights.

Reference: Kannai, *The Core and Balancedness*, in: *Handbook of Game Theory*, vol. 1 (1992),
equation (5.8). -/
@[expose]
def IsBalanced [DecidableEq N] (V : NTUGame N) : Prop :=
  ∀ w : Finset N → ℝ, CoalitionalGame.IsBalancedWeights w → ∀ x : N → ℝ,
    (∀ S : Finset N, S.Nonempty → w S ≠ 0 → x ∈ V.feasible S) → x ∈ V.feasible univ

/-- **Scarf's theorem.** The core of a balanced game is not empty. Here each player `i` can reach
at most `b i` alone, and all players together have only a bounded set of payoffs that give at least
`b i` to each player.

Reference: Kannai, *The Core and Balancedness*, in: *Handbook of Game Theory*, vol. 1 (1992),
Theorem 5.1. -/
theorem IsBalanced.core_nonempty [Nonempty N] [DecidableEq N] (hV : V.IsBalanced) {b : N → ℝ}
    (hb : ∀ i, V.feasible {i} = {x | x i ≤ b i})
    (hbdd : ∃ K, ∀ x ∈ V.feasible univ, (∀ i, b i ≤ x i) → ∀ i, x i ≤ K) : V.core.Nonempty := by
  obtain ⟨K, hK⟩ := hbdd
  -- A bound `M` for all payoffs, and a starting point far below.
  obtain ⟨B, hB⟩ : ∃ B, ∀ i, |b i| ≤ B :=
    ⟨∑ i, |b i|, fun i =>
      single_le_sum (f := fun i => |b i|) (fun i _ => abs_nonneg _) (mem_univ i)⟩
  let M := max K B + 1
  have hKM : K < M := (le_max_left K B).trans_lt (lt_add_one _)
  have hbM (i : N) : b i < M :=
    ((le_abs_self _).trans (hB i)).trans_lt ((le_max_right K B).trans_lt (lt_add_one _))
  have hbB (i : N) : -B ≤ b i := (abs_le.1 (hB i)).1
  let n : ℝ := Fintype.card N
  have hn : 0 < n := Nat.cast_pos.2 Fintype.card_pos
  let L := n * (M + B + 1)
  let F (S : Finset N) : Set (N → ℝ) := {x | x ∈ V.feasible S ∧ ∀ i ∈ S, x i ≤ M}
  have hF (S : Finset N) : IsClosed (F S) := by
    have h : IsClosed {x : N → ℝ | ∀ i ∈ S, x i ≤ M} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun i => isClosed_iInter fun _ =>
        isClosed_le (continuous_apply i) continuous_const
    exact (V.isClosed_feasible S).inter h
  let q (p : (N → ℝ) × ℝ) (i : N) : ℝ := b i - L * p.1 i + p.2
  have hq : Continuous q := by fun_prop
  -- No coalition can improve on `q p`, as long as nobody gets more than `M`.
  let A : Set ((N → ℝ) × ℝ) := {p | ∀ S : Finset N, S.Nonempty → ∀ z ∈ F S, ∃ i ∈ S, z i ≤ q p i}
  have hA : IsClosed A := by
    simp only [A, Set.ofPred_forall]
    refine isClosed_iInter fun S => isClosed_iInter fun _ => isClosed_iInter fun z =>
      isClosed_iInter fun _ => ?_
    have : {p | ∃ i ∈ S, z i ≤ q p i} = ⋃ i ∈ S, {p | z i ≤ q p i} := by ext; simp
    rw [this]
    exact isClosed_biUnion_finset fun i _ =>
      isClosed_le continuous_const ((continuous_apply i).comp hq)
  let T := M + B + L
  let C (S : Finset N) : Set (N → ℝ) :=
    Prod.fst '' ((Set.Icc 0 1 ×ˢ Set.Icc 0 T) ∩ (q ⁻¹' F S ∩ A))
  have hMB : 0 < M + B := by linarith [hbM (Classical.arbitrary N), hbB (Classical.arbitrary N)]
  have hL : 0 ≤ L := by positivity
  have hbF (i : N) : b ∈ F {i} := by
    refine ⟨?_, fun k hk => ?_⟩
    · rw [hb]
      exact le_refl (b i)
    · exact (hbM k).le
  obtain ⟨x, hx₀, hx₁, w, hw₀, hw₁, hw⟩ := MathlibExtras.exists_balanced_mem_of_cover (C := C)
    (fun S => (((isCompact_Icc.prod isCompact_Icc).inter_right
      (((hF S).preimage hq).inter hA)).image continuous_fst).isClosed) fun x hx₀ hx₁ => by
    have hxle (i : N) : x i ≤ 1 := hx₁ ▸ single_le_sum (fun i _ => hx₀ i) (mem_univ i)
    -- Let the payoffs grow until no coalition can reach more.
    let R : Set ℝ := Set.Icc 0 T ∩ {t | ∃ S : Finset N, S.Nonempty ∧ q (x, t) ∈ F S}
    have hR : IsCompact R := by
      refine isCompact_Icc.inter_right ?_
      have : {t | ∃ S : Finset N, S.Nonempty ∧ q (x, t) ∈ F S} =
          ⋃ S ∈ (univ : Finset (Finset N)).filter Finset.Nonempty, {t | q (x, t) ∈ F S} := by
        ext
        simp
      rw [this]
      exact isClosed_biUnion_finset fun S _ => (hF S).preimage (hq.comp (by fun_prop))
    have hRne : R.Nonempty := by
      refine ⟨0, ⟨le_rfl, by positivity⟩, {Classical.arbitrary N}, singleton_nonempty _, ?_, ?_⟩
      · refine V.mem_of_le _ b (hbF _).1 _ fun i _ => ?_
        have := mul_nonneg hL (hx₀ i)
        simp only [q]
        linarith
      · intro i _
        have := mul_nonneg hL (hx₀ i)
        simp only [q]
        linarith [hbM i]
    obtain ⟨t, ⟨ht, S, hS, htS⟩, hmax⟩ := hR.exists_isGreatest hRne
    have hAt : (x, t) ∈ A := by
      intro S' hS' z hz
      by_contra! h
      obtain ⟨j, hj, hjmin⟩ := S'.exists_min_image (fun i => z i - q (x, t) i) hS'
      have hpos := sub_pos.2 (h j hj)
      have hmem : q (x, t + (z j - q (x, t) j)) ∈ F S' := by
        have hle (i : N) (hi : i ∈ S') : q (x, t + (z j - q (x, t) j)) i ≤ z i := by
          have := hjmin i hi
          simp only [q] at this ⊢
          linarith
        exact ⟨V.mem_of_le _ z hz.1 _ hle, fun i hi => (hle i hi).trans (hz.2 i hi)⟩
      have hT : t + (z j - q (x, t) j) ≤ T := by
        have h₁ := hmem.2 j hj
        have h₂ := mul_le_mul_of_nonneg_left (hxle j) hL
        simp only [q, T] at h₁ ⊢
        linarith [hbB j]
      linarith [hmax ⟨⟨by linarith [ht.1], hT⟩, S', hS', hmem⟩]
    refine ⟨S, hS, fun i hi => (hx₀ i).lt_of_ne' fun h => ?_, (x, t),
      ⟨⟨⟨hx₀, hxle⟩, ht⟩, htS, hAt⟩, rfl⟩
    -- Some coordinate is large, so the payoffs grow for a long time.
    obtain ⟨j, -, hj⟩ : ∃ j ∈ univ, 1 / n ≤ x j := by
      refine exists_le_of_sum_le univ_nonempty ?_
      rw [hx₁, sum_const, card_univ, nsmul_eq_mul, mul_one_div, div_self hn.ne']
    obtain ⟨k, hk, hkb⟩ := hAt {j} (singleton_nonempty j) b (hbF j)
    obtain rfl := mem_singleton.1 hk
    have h₁ := mul_le_mul_of_nonneg_left hj hL
    have h₂ : L * (1 / n) = M + B + 1 := by
      simp only [L]
      field_simp
    have h₃ := htS.2 i hi
    simp only [q, h] at hkb h₃
    linarith [hbB i]
  have hw' (S : Finset N) (hS : w S ≠ 0) : S.Nonempty ∧ ∃ t, q (x, t) ∈ F S ∧ (x, t) ∈ A := by
    obtain ⟨hne, ⟨_, t⟩, ⟨-, htS, hAt⟩, rfl⟩ := hw S hS
    exact ⟨hne, t, htS, hAt⟩
  -- All these coalitions reach the same payoffs.
  obtain ⟨S₀, hS₀⟩ : ∃ S, w S ≠ 0 := by
    by_contra! h
    simpa [h] using hw₁ (Classical.arbitrary N)
  obtain ⟨hne₀, t, htS, hAt⟩ := hw' S₀ hS₀
  have hall (S : Finset N) (hS : w S ≠ 0) : q (x, t) ∈ F S := by
    obtain ⟨hne, t', htS', hAt'⟩ := hw' S hS
    obtain ⟨i, -, h₁⟩ := hAt S hne _ htS'
    obtain ⟨j, -, h₂⟩ := hAt' S₀ hne₀ _ htS
    obtain rfl : t = t' := by
      simp only [q] at h₁ h₂
      linarith
    exact htS'
  have hmem : q (x, t) ∈ V.feasible univ := hV w ⟨hw₀, hw₁⟩ _ fun S _ hS => (hall S hS).1
  have hle : ∀ i, q (x, t) i ≤ K := hK _ hmem fun i => by
    obtain ⟨k, hk, hkb⟩ := hAt {i} (singleton_nonempty i) b (hbF i)
    obtain rfl := mem_singleton.1 hk
    exact hkb
  refine ⟨q (x, t), hmem, fun S hS z hz => ?_⟩
  obtain ⟨i, hi, h⟩ := hAt S hS (fun i => min (z i) M)
    ⟨V.mem_of_le _ z hz _ fun i _ => min_le_left _ _, fun i _ => min_le_right _ _⟩
  refine ⟨i, hi, (min_le_iff.1 h).resolve_right fun h' => ?_⟩
  linarith [hle i]

end NTUGame

/-! ### Transferable utility -/

namespace CoalitionalGame

variable {N : Type*}

/-- A game with transferable utility as a game without. A coalition can share its worth in any way.

Reference: Kannai, *The Core and Balancedness*, in: *Handbook of Game Theory*, vol. 1 (1992),
equation (5.4). -/
@[expose]
def toNTUGame (G : CoalitionalGame N ℝ) : NTUGame N where
  feasible S := {x | ∑ i ∈ S, x i ≤ G.worth S}
  isClosed_feasible _ := isClosed_le (continuous_finsetSum _ fun i _ => continuous_apply i)
    continuous_const
  mem_of_le _ _ hx _ h := (sum_le_sum h).trans hx

variable [Fintype N] {G : CoalitionalGame N ℝ}

/-- The core does not change. -/
theorem core_toNTUGame (G : CoalitionalGame N ℝ) : G.toNTUGame.core = G.core := by
  have hS {x : N → ℝ} (h : G.toNTUGame.IsUnimprovable x) (S : Finset N) :
      G.worth S ≤ ∑ i ∈ S, x i := by
    rcases S.eq_empty_or_nonempty with rfl | hne
    · simp
    by_contra! hlt
    -- The members can share the rest equally.
    have hcard : 0 < (#S : ℝ) := Nat.cast_pos.2 hne.card_pos
    obtain ⟨i, -, hi⟩ := h S hne (fun i => x i + (G.worth S - ∑ k ∈ S, x k) / #S) (by
      change ∑ i ∈ S, (x i + (G.worth S - ∑ k ∈ S, x k) / #S) ≤ G.worth S
      rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hcard.ne',
        add_sub_cancel])
    linarith [div_pos (sub_pos.2 hlt) hcard]
  ext x
  constructor
  · exact fun ⟨hx, h⟩ => ⟨le_antisymm hx (hS h univ), hS h⟩
  · rintro ⟨hx, h⟩
    refine ⟨hx.le, fun S hne z hz => ?_⟩
    by_contra! hlt
    exact absurd ((h S).trans_lt (sum_lt_sum_of_nonempty hne hlt)) (not_lt_of_ge hz)

/-- The two notions of a balanced game agree. One direction uses Scarf's theorem. -/
theorem isBalanced_toNTUGame_iff [Nonempty N] [DecidableEq N] :
    G.toNTUGame.IsBalanced ↔ G.IsBalanced := by
  constructor
  · intro h
    refine isBalanced_of_core_nonempty ?_
    rw [← core_toNTUGame]
    refine h.core_nonempty (b := fun i => G.worth {i}) (fun i => ?_)
      ⟨G.worth univ + ∑ i, |G.worth {i}|, fun x hx hxb i => ?_⟩
    · simp [toNTUGame]
    · have h₁ : x i + ∑ k ∈ univ.erase i, x k ≤ G.worth univ :=
        (add_sum_erase _ _ (mem_univ i)).trans_le hx
      have h₂ : ∑ k ∈ univ.erase i, G.worth {k} ≤ ∑ k ∈ univ.erase i, x k :=
        sum_le_sum fun k _ => hxb k
      have h₃ : -∑ k ∈ univ.erase i, |G.worth {k}| ≤ ∑ k ∈ univ.erase i, G.worth {k} := by
        rw [← sum_neg_distrib]
        exact sum_le_sum fun k _ => neg_abs_le _
      have h₄ : ∑ k ∈ univ.erase i, |G.worth {k}| ≤ ∑ k, |G.worth {k}| :=
        sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun k _ _ => abs_nonneg _
      linarith
  · intro h w hw x hx
    refine le_trans (hw.sum_mul_sum x).symm.le (le_trans (sum_le_sum (g := fun S => w S * G.worth S)
      fun S _ => ?_) (h w hw))
    rcases S.eq_empty_or_nonempty with rfl | hne
    · simp
    rcases eq_or_ne (w S) 0 with hS | hS
    · simp [hS]
    · exact mul_le_mul_of_nonneg_left (hx S hne hS) (hw.nonneg S)

end CoalitionalGame

end

end GameTheoryLib
