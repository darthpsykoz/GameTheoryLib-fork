module

public import GameTheoryLib.NormalForm.ZeroSum.MatrixValue
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.Data.Finset.Max
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Zero-sum games in which all actions are needed

A matrix game is completely mixed if every optimal mixture of each player uses all actions. Then
both players have the same number of actions, and each of them has only one optimal mixture. Linear
equations determine these mixtures and the value.

If both players have the same number of actions, it is enough to look at one player: if this player
needs all actions, then the other one does too (Kaplansky).

An important case are matrices in which only the entries on the diagonal can be positive. If the
value is positive, then the game is completely mixed. This holds if and only if the equation
`M * p = s` has a solution `p ≥ 0` for each `s ≥ 0`. In a wireless network, `p` are the powers of
the transmitters, `s` is the noise, and the other entries of `M` describe how much the transmitters
disturb each other.
-/

namespace GameTheoryLib.MatrixGame

public section

open Matrix

variable {U W : Type*} [Fintype U] [Fintype W] {M : Matrix U W ℝ} {v : ℝ}

/-- The mixture `x` of the row player costs at most `v` against every column. If `v` is the value,
then `x` is optimal. -/
@[expose]
def IsOptimalRow (M : Matrix U W ℝ) (v : ℝ) (x : U → ℝ) : Prop :=
  (∀ u, 0 ≤ x u) ∧ ∑ u, x u = 1 ∧ ∀ w, ∑ u, x u * M u w ≤ v

/-- The mixture `y` of the column player yields at least `v` against every row. If `v` is the value,
then `y` is optimal. -/
@[expose]
def IsOptimalColumn (M : Matrix U W ℝ) (v : ℝ) (y : W → ℝ) : Prop :=
  (∀ w, 0 ≤ y w) ∧ ∑ w, y w = 1 ∧ ∀ u, v ≤ ∑ w, M u w * y w

/-- The game has the value `v`, and all optimal mixtures of both players use all actions.

Reference: Raghavan, *Zero-Sum Two-Person Games*, in *Handbook of Game Theory* 2 (1994), p. 745. -/
structure IsCompletelyMixed (M : Matrix U W ℝ) (v : ℝ) : Prop where
  /-- The number `v` is the value. -/
  isValue : IsValue M v
  /-- The row player needs all rows. -/
  row_pos : ∀ {x}, IsOptimalRow M v x → ∀ u, 0 < x u
  /-- The column player needs all columns. -/
  column_pos : ∀ {y}, IsOptimalColumn M v y → ∀ w, 0 < y w

omit [Fintype U] in
/-- Exchanging the players changes the sign of the costs. -/
theorem isOptimalRow_neg_transpose_iff {y : W → ℝ} :
    IsOptimalRow (-Mᵀ) (-v) y ↔ IsOptimalColumn M v y := by
  simp [IsOptimalRow, IsOptimalColumn, mul_comm]

omit [Fintype W] in
/-- Exchanging the players changes the sign of the costs. -/
theorem isOptimalColumn_neg_transpose_iff {x : U → ℝ} :
    IsOptimalColumn (-Mᵀ) (-v) x ↔ IsOptimalRow M v x := by
  simp [IsOptimalRow, IsOptimalColumn, mul_comm]

/-- The game with exchanged players has the value `-v`. -/
theorem IsValue.neg_transpose (h : IsValue M v) : IsValue (-Mᵀ) (-v) := by
  obtain ⟨⟨x, hx⟩, y, hy⟩ := h
  exact ⟨⟨y, isOptimalRow_neg_transpose_iff.2 hy⟩, x, isOptimalColumn_neg_transpose_iff.2 hx⟩

/-- If the game is completely mixed, then this is also true for the game with exchanged players. -/
theorem IsCompletelyMixed.neg_transpose (h : IsCompletelyMixed M v) :
    IsCompletelyMixed (-Mᵀ) (-v) where
  isValue := h.isValue.neg_transpose
  row_pos hy := h.column_pos (isOptimalRow_neg_transpose_iff.1 hy)
  column_pos hx := h.row_pos (isOptimalColumn_neg_transpose_iff.1 hx)

private theorem sum_mul_mulVec (M : Matrix U W ℝ) (x : U → ℝ) (y : W → ℝ) :
    ∑ u, x u * ∑ w, M u w * y w = ∑ w, (∑ u, x u * M u w) * y w := by
  simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

/-- Against an optimal mixture of the row player, all columns that an optimal mixture uses are
equally good. -/
theorem IsOptimalRow.sum_eq {x : U → ℝ} {y : W → ℝ} (hx : IsOptimalRow M v x)
    (hy : IsOptimalColumn M v y) {w : W} (hw : 0 < y w) : ∑ u, x u * M u w = v := by
  have h₁ : v ≤ ∑ w, (∑ u, x u * M u w) * y w := by
    rw [← sum_mul_mulVec]
    calc v = ∑ u, x u * v := by rw [← Finset.sum_mul, hx.2.1, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (hy.2.2 u) (hx.1 u)
  have h₂ : ∑ w, (v - ∑ u, x u * M u w) * y w ≤ 0 := by
    simp only [sub_mul, Finset.sum_sub_distrib]
    rw [← Finset.mul_sum, hy.2.1, mul_one]
    linarith
  have h₃ (w : W) : 0 ≤ (v - ∑ u, x u * M u w) * y w :=
    mul_nonneg (sub_nonneg.2 (hx.2.2 w)) (hy.1 w)
  have h₄ := (Finset.sum_eq_zero_iff_of_nonneg fun w _ => h₃ w).1
    (le_antisymm h₂ (Finset.sum_nonneg fun w _ => h₃ w)) w (Finset.mem_univ w)
  rcases mul_eq_zero.1 h₄ with h | h
  · linarith
  · exact absurd h hw.ne'

/-- Against an optimal mixture of the column player, all rows that an optimal mixture uses are
equally good. -/
theorem IsOptimalColumn.sum_eq {x : U → ℝ} {y : W → ℝ} (hy : IsOptimalColumn M v y)
    (hx : IsOptimalRow M v x) {u : U} (hu : 0 < x u) : ∑ w, M u w * y w = v := by
  have := (isOptimalRow_neg_transpose_iff.2 hy).sum_eq (isOptimalColumn_neg_transpose_iff.2 hx) hu
  simpa [mul_comm] using this

/-- Move from a positive vector in a direction with sum zero until one entry becomes zero. -/
private theorem exists_step {y z : W → ℝ} (hy : ∀ w, 0 < y w) (hz : ∑ w, z w = 0) (hz₀ : z ≠ 0) :
    ∃ t : ℝ, 0 < t ∧ (∀ w, 0 ≤ y w + t * z w) ∧ ∃ w, y w + t * z w = 0 := by
  have hne : ({w | z w < 0} : Finset W).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hempty
    refine hz₀ (funext fun w => ?_)
    exact (Finset.sum_eq_zero_iff_of_nonneg fun w hw => not_lt.1 (hempty hw)).1 hz w
      (Finset.mem_univ w)
  obtain ⟨w, hw, hmin⟩ := Finset.exists_min_image _ (fun w => y w / -z w) hne
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw hmin
  refine ⟨y w / -z w, div_pos (hy w) (neg_pos.2 hw), fun r => ?_, w, ?_⟩
  · rcases lt_or_ge (z r) 0 with hr | hr
    · have := hmin r hr
      rw [le_div_iff₀ (neg_pos.2 hr)] at this
      linarith
    · exact add_nonneg (hy r).le (mul_nonneg (div_pos (hy w) (neg_pos.2 hw)).le hr)
  · have := hw.ne
    field_simp
    ring

omit [Fintype U] in
/-- If the column player needs all columns, then no other mixture is at least as good against every
row. -/
theorem eq_zero_of_mulVec_nonneg (hpos : ∀ {y}, IsOptimalColumn M v y → ∀ w, 0 < y w)
    {y : W → ℝ} (hy : IsOptimalColumn M v y) {z : W → ℝ} (hz : ∑ w, z w = 0)
    (hMz : ∀ u, 0 ≤ ∑ w, M u w * z w) : z = 0 := by
  by_contra hz₀
  obtain ⟨t, ht, hnonneg, w, hw⟩ := exists_step (hpos hy) hz hz₀
  refine (hpos (y := fun w => y w + t * z w) ⟨hnonneg, ?_, fun u => ?_⟩ w).ne' hw
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, hz, hy.2.1, mul_zero, add_zero]
  · have h₁ : ∑ w, M u w * (y w + t * z w) = ∑ w, M u w * y w + t * ∑ w, M u w * z w := by
      simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum, mul_left_comm]
    rw [h₁]
    exact (hy.2.2 u).trans (le_add_of_nonneg_right (mul_nonneg ht.le (hMz u)))

/-- If the column player needs all columns, then the matrix with the value one after adding a
constant has independent columns. -/
private theorem injective_shift (hpos : ∀ {y}, IsOptimalColumn M v y → ∀ w, 0 < y w)
    (h : IsValue M v) : Function.Injective (Matrix.of fun u w => M u w + (1 - v)).mulVec := by
  obtain ⟨⟨x, hx⟩, y, hy⟩ := h
  have hx : IsOptimalRow M v x := hx
  rw [← Matrix.coe_mulVecLin, injective_iff_map_eq_zero]
  intro z hz
  have hz' (u : U) : ∑ w, M u w * z w + (1 - v) * ∑ w, z w = 0 := by
    have := congrFun hz u
    simpa [Matrix.mulVec, dotProduct, add_mul, Finset.sum_add_distrib, Finset.mul_sum] using this
  have hsum : ∑ w, z w = 0 := by
    have h₁ : ∑ u, x u * ∑ w, M u w * z w = v * ∑ w, z w := by
      rw [sum_mul_mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun w _ => by rw [hx.sum_eq hy (hpos hy w)]
    have h₂ : ∑ u, x u * (∑ w, M u w * z w + (1 - v) * ∑ w, z w) = 0 := by simp [hz']
    simp only [mul_add, Finset.sum_add_distrib] at h₂
    rw [h₁, ← Finset.sum_mul, hx.2.1] at h₂
    linarith
  exact eq_zero_of_mulVec_nonneg hpos hy hsum fun u => by
    have := hz' u
    rw [hsum] at this
    linarith

private theorem card_le_card (hpos : ∀ {y}, IsOptimalColumn M v y → ∀ w, 0 < y w)
    (h : IsValue M v) : Fintype.card W ≤ Fintype.card U := by
  have := LinearMap.finrank_le_finrank_of_injective
    (f := (Matrix.of fun u w => M u w + (1 - v)).mulVecLin) (by
      rw [Matrix.coe_mulVecLin]
      exact injective_shift hpos h)
  simpa using this

/-- **Both players have the same number of actions.** This holds for every completely mixed game.

Reference: Raghavan, *Zero-Sum Two-Person Games*, in *Handbook of Game Theory* 2 (1994), p. 745
(Kaplansky). -/
theorem IsCompletelyMixed.card_eq (h : IsCompletelyMixed M v) :
    Fintype.card U = Fintype.card W :=
  le_antisymm (card_le_card h.neg_transpose.column_pos h.neg_transpose.isValue)
    (card_le_card h.column_pos h.isValue)

/-- In a completely mixed game, the column player has only one optimal mixture.

Reference: Raghavan, *Zero-Sum Two-Person Games*, in *Handbook of Game Theory* 2 (1994), p. 745
(Kaplansky). -/
theorem IsCompletelyMixed.column_unique (h : IsCompletelyMixed M v) {y y' : W → ℝ}
    (hy : IsOptimalColumn M v y) (hy' : IsOptimalColumn M v y') : y = y' := by
  obtain ⟨x, hx⟩ := h.isValue.1
  have hx : IsOptimalRow M v x := hx
  refine sub_eq_zero.1 (eq_zero_of_mulVec_nonneg h.column_pos hy (z := y - y') ?_ fun u => ?_)
  · simp [hy.2.1, hy'.2.1]
  · simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
    rw [hy.sum_eq hx (h.row_pos hx u), hy'.sum_eq hx (h.row_pos hx u), sub_self]

/-- In a completely mixed game, the row player has only one optimal mixture.

Reference: Raghavan, *Zero-Sum Two-Person Games*, in *Handbook of Game Theory* 2 (1994), p. 745
(Kaplansky). -/
theorem IsCompletelyMixed.row_unique (h : IsCompletelyMixed M v) {x x' : U → ℝ}
    (hx : IsOptimalRow M v x) (hx' : IsOptimalRow M v x') : x = x' :=
  h.neg_transpose.column_unique (isOptimalColumn_neg_transpose_iff.2 hx)
    (isOptimalColumn_neg_transpose_iff.2 hx')

/-! ### Square matrices -/

section Square

variable [DecidableEq U] {M : Matrix U U ℝ}

omit [DecidableEq U] in
/-- **It is enough to look at one player.** Let both players have the same number of actions. If the
column player needs all columns, then the row player needs all rows.

Reference: Raghavan, *Zero-Sum Two-Person Games*, in *Handbook of Game Theory* 2 (1994), p. 745
(Kaplansky). -/
theorem IsValue.isCompletelyMixed (h : IsValue M v)
    (hpos : ∀ {y}, IsOptimalColumn M v y → ∀ w, 0 < y w) : IsCompletelyMixed M v := by
  classical
  refine ⟨h, fun {x} hx i => ?_, hpos⟩
  obtain ⟨y, hy⟩ := h.2
  have hy : IsOptimalColumn M v y := hy
  refine lt_of_le_of_ne (hx.1 i) fun hi => ?_
  -- Otherwise the column player could gain against row `i` without a loss against the other rows.
  have hsurj := (Matrix.mulVec_injective_iff_isUnit.1 (injective_shift hpos h))
  obtain ⟨z, hz⟩ := Matrix.mulVec_surjective_iff_isUnit.2 hsurj (Pi.single i 1)
  have hz' (u : U) :
      ∑ w, M u w * z w + (1 - v) * ∑ w, z w = (Pi.single i 1 : U → ℝ) u := by
    have := congrFun hz u
    simpa [Matrix.mulVec, dotProduct, add_mul, Finset.sum_add_distrib, Finset.mul_sum] using this
  have hsum : ∑ w, z w = 0 := by
    have h₁ : ∑ u, x u * ∑ w, M u w * z w = v * ∑ w, z w := by
      rw [sum_mul_mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun w _ => by rw [hx.sum_eq hy (hpos hy w)]
    have h₂ : ∑ u, x u * (∑ w, M u w * z w + (1 - v) * ∑ w, z w) = 0 := by
      simp [hz', Pi.single_apply, ← hi]
    simp only [mul_add, Finset.sum_add_distrib] at h₂
    rw [h₁, ← Finset.sum_mul, hx.2.1] at h₂
    linarith
  have hz₀ := eq_zero_of_mulVec_nonneg hpos hy hsum fun u => by
    have := hz' u
    rw [hsum, mul_zero, add_zero] at this
    rw [this, Pi.single_apply]
    split_ifs <;> norm_num
  have := hz' i
  simp [hz₀] at this

/-- **The value of a completely mixed game.** The value times the sum of all cofactors is the
determinant.

Reference: Raghavan, *Zero-Sum Two-Person Games*, in *Handbook of Game Theory* 2 (1994), p. 745. -/
theorem IsCompletelyMixed.mul_sum_adjugate (h : IsCompletelyMixed M v) :
    v * ∑ u, ∑ w, M.adjugate u w = M.det := by
  obtain ⟨⟨x, hx⟩, y, hy⟩ := h.isValue
  have hx : IsOptimalRow M v x := hx
  have hy : IsOptimalColumn M v y := hy
  have h₁ : M *ᵥ y = fun _ => v := funext fun u => hy.sum_eq hx (h.row_pos hx u)
  have h₂ : M.adjugate *ᵥ (M *ᵥ y) = M.det • y := by
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
  have h₃ := congrArg (fun z : U → ℝ => ∑ u, z u) h₂
  rw [h₁] at h₃
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hy.2.1,
    mul_one, ← Finset.sum_mul] at h₃
  rw [← h₃, mul_comm]

/-- If the value is not zero, then the matrix is invertible, and the optimal mixture of the column
player is proportional to the sums of the rows of the inverse matrix.

Reference: Raghavan, *Zero-Sum Two-Person Games*, in *Handbook of Game Theory* 2 (1994), p. 745. -/
theorem IsCompletelyMixed.det_ne_zero (h : IsCompletelyMixed M v) (hv : v ≠ 0) :
    M.det ≠ 0 ∧ ∀ {y}, IsOptimalColumn M v y → ∀ u, y u = v * ∑ w, M⁻¹ u w := by
  obtain ⟨x, hx⟩ := h.isValue.1
  have hx : IsOptimalRow M v x := hx
  have h₀ {y : U → ℝ} (hy : IsOptimalColumn M v y) : M *ᵥ y = fun _ => v :=
    funext fun u => hy.sum_eq hx (h.row_pos hx u)
  have hdet : M.det ≠ 0 := by
    rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit,
      ← Matrix.coe_mulVecLin, injective_iff_map_eq_zero]
    intro z hz
    have hz' (u : U) : ∑ w, M u w * z w = 0 := congrFun hz u
    obtain ⟨y, hy⟩ := h.isValue.2
    have hy : IsOptimalColumn M v y := hy
    refine eq_zero_of_mulVec_nonneg h.column_pos hy ?_ fun u => (hz' u).ge
    have h₁ : ∑ u, x u * ∑ w, M u w * z w = v * ∑ w, z w := by
      rw [sum_mul_mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun w _ => by rw [hx.sum_eq hy (h.column_pos hy w)]
    rw [Finset.sum_eq_zero fun u _ => by rw [hz' u, mul_zero]] at h₁
    exact (mul_eq_zero.1 h₁.symm).resolve_left hv
  refine ⟨hdet, fun {y} hy u => ?_⟩
  have h₁ : M⁻¹ *ᵥ (M *ᵥ y) = y := by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hdet),
      Matrix.one_mulVec]
  rw [h₀ hy] at h₁
  rw [← congrFun h₁ u]
  simp only [Matrix.mulVec, dotProduct, ← Finset.sum_mul]
  exact mul_comm _ _

/-! ### Only the diagonal can be positive -/

omit [DecidableEq U] in
/-- Let only the entries on the diagonal be positive. If the value is positive, then the game is
completely mixed.

Reference: Raghavan, *Zero-Sum Two-Person Games*, in *Handbook of Game Theory* 2 (1994), p. 745. -/
theorem IsValue.isCompletelyMixed_of_offDiag_nonpos (h : IsValue M v)
    (hM : ∀ u w, u ≠ w → M u w ≤ 0) (hv : 0 < v) : IsCompletelyMixed M v := by
  classical
  refine h.isCompletelyMixed fun {y} hy w => lt_of_le_of_ne (hy.1 w) fun hw => ?_
  -- If column `w` is not used, then row `w` costs nothing.
  refine (hv.trans_le (hy.2.2 w)).not_ge (Finset.sum_nonpos fun r _ => ?_)
  by_cases hr : w = r
  · rw [← hr, ← hw, mul_zero]
  · exact mul_nonpos_of_nonpos_of_nonneg (hM w r hr) (hy.1 r)

omit [DecidableEq U] in
/-- **When do suitable powers exist?** Let only the entries on the diagonal be positive. The value
is positive if and only if `M * p = s` has a solution `p ≥ 0` for each `s ≥ 0`.

Reference: Raghavan, *Zero-Sum Two-Person Games*, in *Handbook of Game Theory* 2 (1994), p. 745, for
the inverse matrix. -/
theorem IsValue.pos_iff_forall_exists_mulVec_eq [Nonempty U] (h : IsValue M v)
    (hM : ∀ u w, u ≠ w → M u w ≤ 0) :
    0 < v ↔ ∀ s : U → ℝ, (∀ u, 0 ≤ s u) → ∃ p : U → ℝ, (∀ u, 0 ≤ p u) ∧ M *ᵥ p = s := by
  classical
  constructor
  · intro hv s hs
    have hc := h.isCompletelyMixed_of_offDiag_nonpos hM hv
    obtain ⟨y, hy⟩ := h.2
    have hy : IsOptimalColumn M v y := hy
    have hpos := hc.column_pos hy
    have hmul : M *ᵥ (M⁻¹ *ᵥ s) = s := by
      rw [Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (hc.det_ne_zero hv.ne').1),
        Matrix.one_mulVec]
    refine ⟨M⁻¹ *ᵥ s, ?_, hmul⟩
    set p := M⁻¹ *ᵥ s
    -- Look at the smallest ratio of `p` and the optimal mixture.
    obtain ⟨i, -, hi⟩ := Finset.exists_min_image Finset.univ (fun u => p u / y u)
      Finset.univ_nonempty
    by_contra! hneg
    obtain ⟨j, hj⟩ := hneg
    have hlt : p i / y i < 0 := (hi j (Finset.mem_univ j)).trans_lt (div_neg_of_neg_of_pos hj
      (hpos j))
    set t := p i / y i
    have hrow : ∑ w, M i w * (p w - t * y w) ≤ 0 := by
      refine Finset.sum_nonpos fun w _ => ?_
      by_cases hw : i = w
      · rw [← hw, div_mul_cancel₀ _ (hpos i).ne', sub_self, mul_zero]
      · refine mul_nonpos_of_nonpos_of_nonneg (hM i w hw) (sub_nonneg.2 ?_)
        exact (le_div_iff₀ (hpos w)).1 (hi w (Finset.mem_univ w))
    have h₁ : ∑ w, M i w * (p w - t * y w) = s i - t * ∑ w, M i w * y w := by
      have := congrFun hmul i
      simp only [Matrix.mulVec, dotProduct] at this
      simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, mul_left_comm]
      rw [← this]
    have h₂ := hy.2.2 i
    have h₃ := hs i
    nlinarith
  · intro hp
    obtain ⟨p, hp₀, hp⟩ := hp (fun _ => 1) fun _ => zero_le_one
    have hsum : 0 < ∑ u, p u := by
      refine lt_of_le_of_ne (Finset.sum_nonneg fun u _ => hp₀ u) fun h₀ => ?_
      have hz := (Finset.sum_eq_zero_iff_of_nonneg fun u _ => hp₀ u).1 h₀.symm
      have := congrFun hp (Classical.arbitrary U)
      simp [Matrix.mulVec, dotProduct, hz] at this
    obtain ⟨x, hx⟩ := h.1
    have hx : IsOptimalRow M v x := hx
    have h₁ : ∑ u, x u * ∑ w, M u w * p w = 1 := by
      have (u : U) : ∑ w, M u w * p w = 1 := congrFun hp u
      simp [this, hx.2.1]
    rw [sum_mul_mulVec] at h₁
    have h₂ : 1 ≤ v * ∑ w, p w := by
      rw [← h₁, Finset.mul_sum]
      exact Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_right (hx.2.2 w) (hp₀ w)
    exact pos_of_mul_pos_left (zero_lt_one.trans_le h₂) hsum.le

end Square

end

end GameTheoryLib.MatrixGame
