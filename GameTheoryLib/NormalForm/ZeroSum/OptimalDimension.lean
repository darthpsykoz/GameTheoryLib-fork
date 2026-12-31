module

public import GameTheoryLib.NormalForm.ZeroSum.CompletelyMixed
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Span.Basic

import GameTheoryLib.MathlibExtras.LinearProgramming
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# How many optimal mixtures does a matrix game have?

An action is useful if some optimal mixture uses it. An action is useful if and only if it does not
lose anything against each optimal mixture of the other player.

The more useful actions a player has, the more freedom this player has. Exactly: the number of
useful actions minus the dimension of the space of optimal mixtures is the same for both players.
Hence, if both players have only one optimal mixture, then they have the same number of useful
actions. If the numbers of useful actions are equal, then the optimal mixture of one player is
unique if and only if this is true for the other player.

The dimension is that of the linear span. It is one more than the dimension of the convex set of
optimal mixtures. For example, it is one if there is only one optimal mixture.
-/

namespace GameTheoryLib.MatrixGame

public section

open Matrix Module

variable {U W : Type*} [Fintype U] [Fintype W] {M : Matrix U W ℝ} {v : ℝ}

/-- The rows that some optimal mixture of the row player uses. -/
@[expose]
def usefulRows (M : Matrix U W ℝ) (v : ℝ) : Set U :=
  {u | ∃ x, IsOptimalRow M v x ∧ 0 < x u}

/-- The columns that some optimal mixture of the column player uses. -/
@[expose]
def usefulColumns (M : Matrix U W ℝ) (v : ℝ) : Set W :=
  {w | ∃ y, IsOptimalColumn M v y ∧ 0 < y w}

omit [Fintype U] in
/-- Exchanging the players exchanges the useful actions. -/
theorem usefulRows_neg_transpose : usefulRows (-Mᵀ) (-v) = usefulColumns M v := by
  simp [usefulRows, usefulColumns, isOptimalRow_neg_transpose_iff]

omit [Fintype W] in
/-- Exchanging the players exchanges the useful actions. -/
theorem usefulColumns_neg_transpose : usefulColumns (-Mᵀ) (-v) = usefulRows M v := by
  simp [usefulRows, usefulColumns, isOptimalColumn_neg_transpose_iff]

omit [Fintype U] in
/-- Divide by the sum to get an optimal mixture. -/
private theorem isOptimalColumn_div {y : W → ℝ} (hy : ∀ w, 0 ≤ y w) (hs : 0 < ∑ w, y w)
    (hM : ∀ u, v * ∑ w, y w ≤ ∑ w, M u w * y w) :
    IsOptimalColumn M v fun w => (∑ w, y w)⁻¹ * y w := by
  refine ⟨fun w => mul_nonneg (inv_nonneg.2 hs.le) (hy w), ?_, fun u => ?_⟩
  · rw [← Finset.mul_sum, inv_mul_cancel₀ hs.ne']
  · simp only [mul_left_comm (M u _), ← Finset.mul_sum]
    rw [inv_mul_eq_div, le_div_iff₀ hs]
    exact hM u

/-- **Useful columns.** A column is useful if and only if it yields the value against each optimal
mixture of the row player.

Reference: Raghavan, *Zero-Sum Two-Person Games*, in *Handbook of Game Theory* 2 (1994),
pp. 740–741 (equalizer theorem). -/
theorem mem_usefulColumns_iff {w : W} :
    w ∈ usefulColumns M v ↔ ∀ x, IsOptimalRow M v x → ∑ u, x u * M u w = v := by
  classical
  refine ⟨fun ⟨y, hy, hw⟩ x hx => hx.sum_eq hy hw, fun hw => ?_⟩
  obtain ⟨y, hy, hyA, -⟩ := MathlibExtras.exists_dual_feasible_le
    (A := Matrix.of fun (w : W) (u : U) => v - M u w) (b := 0) (c := fun u => M u w - v) (v := 0)
    ⟨0, le_rfl, by simp⟩ fun x hx hAx => by
      -- Every feasible point is a multiple of an optimal mixture.
      have hAx' (w : W) : ∑ u, x u * M u w ≤ v * ∑ u, x u := by
        have := hAx w
        simp only [Pi.zero_apply, Matrix.mulVec, dotProduct, Matrix.of_apply, sub_mul,
          Finset.sum_sub_distrib, ← Finset.mul_sum] at this
        simp only [mul_comm (x _)]
        linarith
      have hc : (fun u => M u w - v) ⬝ᵥ x = ∑ u, x u * M u w - v * ∑ u, x u := by
        simp only [dotProduct, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, mul_comm (x _)]
      rw [hc]
      rcases (Finset.sum_nonneg fun u _ => hx u : 0 ≤ ∑ u, x u).eq_or_lt with hs | hs
      · have hx₀ := (Finset.sum_eq_zero_iff_of_nonneg fun u _ => hx u).1 hs.symm
        rw [← hs, Finset.sum_eq_zero fun u hu => by rw [hx₀ u hu, zero_mul]]
        simp
      · have := hw (fun u => (∑ u, x u)⁻¹ * x u) ⟨fun u => mul_nonneg (inv_nonneg.2 hs.le) (hx u),
          by rw [← Finset.mul_sum, inv_mul_cancel₀ hs.ne'], fun w => by
            simp only [mul_assoc, ← Finset.mul_sum]
            rw [inv_mul_eq_div, div_le_iff₀ hs]
            exact hAx' w⟩
        simp only [mul_assoc, ← Finset.mul_sum] at this
        rw [inv_mul_eq_div, div_eq_iff hs.ne'] at this
        rw [this, sub_self]
  let z : W → ℝ := y + Pi.single w 1
  have hz (r : W) : 0 ≤ z r := add_nonneg (hy r) (by rw [Pi.single_apply]; split_ifs <;> norm_num)
  have hzw : 0 < z w := by simpa [z] using add_pos_of_nonneg_of_pos (hy w) one_pos
  have hs : 0 < ∑ r, z r := Finset.sum_pos' (fun r _ => hz r) ⟨w, Finset.mem_univ w, hzw⟩
  refine ⟨_, isOptimalColumn_div hz hs fun u => ?_, mul_pos (inv_pos.2 hs) hzw⟩
  have := hyA u
  simp only [Matrix.vecMul, dotProduct, Matrix.of_apply, mul_sub, Finset.sum_sub_distrib,
    ← Finset.sum_mul] at this
  have h₁ : ∑ r, M u r * z r = ∑ r, y r * M u r + M u w := by
    simp [z, mul_add, Finset.sum_add_distrib, Pi.single_apply, mul_comm]
  have h₂ : ∑ r, z r = ∑ r, y r + 1 := by simp [z, Finset.sum_add_distrib]
  rw [h₁, h₂]
  linarith

/-- **Useful rows.** A row is useful if and only if it costs the value against each optimal mixture
of the column player.

Reference: Raghavan, *Zero-Sum Two-Person Games*, in *Handbook of Game Theory* 2 (1994),
pp. 740–741 (equalizer theorem). -/
theorem mem_usefulRows_iff {u : U} :
    u ∈ usefulRows M v ↔ ∀ y, IsOptimalColumn M v y → ∑ w, M u w * y w = v := by
  rw [← usefulColumns_neg_transpose, mem_usefulColumns_iff]
  simp [isOptimalRow_neg_transpose_iff, mul_comm]

/-- **A mixture that uses all useful columns.** The column player has an optimal mixture that uses
all useful columns and gains more than the value against every row that is not useful.

Reference: Raghavan, *Zero-Sum Two-Person Games*, in *Handbook of Game Theory* 2 (1994), p. 746. -/
theorem IsValue.exists_isOptimalColumn_pos (h : IsValue M v) :
    ∃ y, IsOptimalColumn M v y ∧ (∀ w ∈ usefulColumns M v, 0 < y w) ∧
      ∀ u ∉ usefulRows M v, v < ∑ w, M u w * y w := by
  classical
  obtain ⟨y₀, hy₀⟩ := h.2
  have hy₀ : IsOptimalColumn M v y₀ := hy₀
  have h₁ (w : W) : ∃ y, IsOptimalColumn M v y ∧ (w ∈ usefulColumns M v → 0 < y w) := by
    by_cases hw : w ∈ usefulColumns M v
    · obtain ⟨y, hy, hyw⟩ := hw
      exact ⟨y, hy, fun _ => hyw⟩
    · exact ⟨y₀, hy₀, fun h => absurd h hw⟩
  have h₂ (u : U) : ∃ y, IsOptimalColumn M v y ∧
      (u ∉ usefulRows M v → v < ∑ w, M u w * y w) := by
    by_cases hu : u ∈ usefulRows M v
    · exact ⟨y₀, hy₀, fun h => absurd hu h⟩
    · have := hu
      rw [mem_usefulRows_iff] at this
      push Not at this
      obtain ⟨y, hy, hne⟩ := this
      exact ⟨y, hy, fun _ => lt_of_le_of_ne (hy.2.2 u) hne.symm⟩
  choose a ha ha' using h₁
  choose b hb hb' using h₂
  -- Take the average of all these mixtures.
  let c : Option (W ⊕ U) → W → ℝ := fun o => o.elim y₀ (Sum.elim a b)
  have hc (o) : IsOptimalColumn M v (c o) := by
    rcases o with _ | w | u
    exacts [hy₀, ha w, hb u]
  have hsum : ∑ w, ∑ o, c o w = Fintype.card (Option (W ⊕ U)) := by
    rw [Finset.sum_comm, Finset.sum_congr rfl fun o _ => (hc o).2.1]
    simp
  have hrow (u : U) : ∑ w, M u w * ∑ o, c o w = ∑ o, ∑ w, M u w * c o w := by
    simp only [Finset.mul_sum]
    exact Finset.sum_comm
  have hconst : v * ∑ w, ∑ o, c o w = ∑ _o : Option (W ⊕ U), v := by
    rw [hsum]; simp [mul_comm]
  have hpos : 0 < ∑ w, ∑ o, c o w := by rw [hsum]; exact_mod_cast Fintype.card_pos
  refine ⟨_, isOptimalColumn_div (y := fun w => ∑ o, c o w)
    (fun w => Finset.sum_nonneg fun o _ => (hc o).1 w) hpos fun u => ?_, fun w hw => ?_,
    fun u hu => ?_⟩
  · rw [hrow, hconst]
    exact Finset.sum_le_sum fun o _ => (hc o).2.2 u
  · exact mul_pos (inv_pos.2 hpos) (Finset.sum_pos' (fun o _ => (hc o).1 w)
      ⟨some (.inl w), Finset.mem_univ _, ha' w hw⟩)
  · simp only [mul_left_comm (M u _), ← Finset.mul_sum]
    rw [inv_mul_eq_div, lt_div_iff₀ hpos, hrow, hconst]
    exact Finset.sum_lt_sum (fun o _ => (hc o).2.2 u)
      ⟨some (.inr u), Finset.mem_univ _, hb' u hu⟩

/-- The matrix for some actions of both players, minus the value. -/
private def core (M : Matrix U W ℝ) (v : ℝ) (I : Set U) (J : Set W) : Matrix I J ℝ :=
  Matrix.of fun u w => M u w - v

/-- The optimal mixtures of the column player span the kernel of the matrix of useful actions. -/
private theorem span_eq [Fintype (usefulColumns M v)] (h : IsValue M v) :
    Submodule.span ℝ {y | IsOptimalColumn M v y} =
      (LinearMap.ker (core M v (usefulRows M v) (usefulColumns M v)).mulVecLin).map
        (Function.ExtendByZero.linearMap ℝ ℝ (Subtype.val : usefulColumns M v → W)) := by
  classical
  set E := Function.ExtendByZero.linearMap ℝ ℝ (Subtype.val : usefulColumns M v → W)
  have hE (n : usefulColumns M v → ℝ) (w : usefulColumns M v) : E n (w : W) = n w :=
    Subtype.val_injective.extend_apply n 0 w
  have hE₀ (n : usefulColumns M v → ℝ) {w : W} (hw : w ∉ usefulColumns M v) : E n w = 0 :=
    Function.extend_apply' _ _ _ (by simpa using hw)
  -- On vectors that vanish outside the useful columns, both matrices agree.
  have hcore (n : usefulColumns M v → ℝ) (u : usefulRows M v) :
      (core M v (usefulRows M v) (usefulColumns M v) *ᵥ n) u =
        ∑ w, M u w * E n w - v * ∑ w, E n w := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    simp only [← sub_mul]
    refine Fintype.sum_of_injective _ Subtype.val_injective _ _ (fun w hw => ?_) fun w => ?_
    · rw [hE₀ n (by simpa using hw), mul_zero]
    · rw [hE]
      rfl
  apply le_antisymm
  · rw [Submodule.span_le]
    intro y hy
    have hy : IsOptimalColumn M v y := hy
    have hEy : E (fun w => y w) = y := by
      funext w
      by_cases hw : w ∈ usefulColumns M v
      · exact hE _ ⟨w, hw⟩
      · rw [hE₀ _ hw]
        exact (hy.1 w).antisymm (not_lt.1 fun hlt => hw ⟨y, hy, hlt⟩)
    refine ⟨fun w => y w, ?_, hEy⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    funext u
    obtain ⟨u, x, hx, hu⟩ := u
    rw [Matrix.mulVecLin_apply, hcore, hEy, hy.2.1]
    simp [hy.sum_eq hx hu]
  · rintro _ ⟨n, hn, rfl⟩
    have hn (u : usefulRows M v) : ∑ w, M u w * E n w = v * ∑ w, E n w := by
      have := congrFun (LinearMap.mem_ker.1 hn) u
      rw [Matrix.mulVecLin_apply, hcore] at this
      exact sub_eq_zero.1 this
    obtain ⟨y, hy, hpos, hslack⟩ := h.exists_isOptimalColumn_pos
    -- A small step from `y` in the direction of `n` stays optimal, up to a factor.
    have hstep : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0),
        (∀ w, 0 ≤ y w + t * E n w) ∧ 0 < ∑ w, (y w + t * E n w) ∧
          ∀ u, v * ∑ w, (y w + t * E n w) ≤ ∑ w, M u w * (y w + t * E n w) := by
      have hcont (w : W) : Continuous fun t : ℝ => y w + t * E n w := by fun_prop
      have hcont₂ : Continuous fun t : ℝ => ∑ w, (y w + t * E n w) :=
        continuous_finsetSum _ fun w _ => hcont w
      have hcont₃ (u : U) : Continuous fun t : ℝ => ∑ w, M u w * (y w + t * E n w) :=
        continuous_finsetSum _ fun w _ => (hcont w).const_mul _
      refine nhdsWithin_le_nhds ((Filter.eventually_all.2 fun w => ?_).and (.and ?_
        (Filter.eventually_all.2 fun u => ?_)))
      · by_cases hw : w ∈ usefulColumns M v
        · exact ((hcont w).tendsto 0).eventually_const_le (by simpa using hpos w hw)
        · exact .of_forall fun t => by simpa [hE₀ n hw] using hy.1 w
      · exact (hcont₂.tendsto 0).eventually_const_lt (by simp [hy.2.1])
      · by_cases hu : u ∈ usefulRows M v
        · refine .of_forall fun t => le_of_eq ?_
          obtain ⟨x, hx, hxu⟩ := hu
          simp only [mul_add, mul_left_comm (M u _), Finset.sum_add_distrib, ← Finset.mul_sum]
          rw [hy.sum_eq hx hxu, hn ⟨u, x, hx, hxu⟩, hy.2.1]
          ring
        · have := ((hcont₃ u).sub (hcont₂.const_mul v)).tendsto 0
          refine (this.eventually_const_lt (u := 0) ?_).mono fun t ht => (sub_pos.1 ht).le
          simpa [hy.2.1] using hslack u hu
    obtain ⟨t, ⟨h₁, h₂, h₃⟩, ht⟩ := (hstep.and self_mem_nhdsWithin).exists
    have ht : 0 < t := ht
    have hmem := Submodule.smul_mem (Submodule.span ℝ {y | IsOptimalColumn M v y})
      (∑ w, (y w + t * E n w)) (Submodule.subset_span (isOptimalColumn_div h₁ h₂ h₃))
    have := Submodule.smul_mem _ t⁻¹ (Submodule.sub_mem _ hmem (Submodule.subset_span hy))
    convert this using 1
    funext w
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    rw [mul_inv_cancel_left₀ h₂.ne', add_sub_cancel_left, inv_mul_cancel_left₀ ht.ne']

private theorem finrank_add_rank (h : IsValue M v) {I : Set U} {J : Set W} [Fintype J]
    (hI : usefulRows M v = I) (hJ : usefulColumns M v = J) :
    finrank ℝ (Submodule.span ℝ {y | IsOptimalColumn M v y}) + (core M v I J).rank = J.ncard := by
  subst hI hJ
  classical
  have hinj : Function.Injective
      (Function.ExtendByZero.linearMap ℝ ℝ (Subtype.val : usefulColumns M v → W)) :=
    fun f g hfg => funext fun w => by
      simpa [Subtype.val_injective.extend_apply] using congrFun hfg (w : W)
  rw [span_eq h, ← (Submodule.equivMapOfInjective _ hinj _).finrank_eq, add_comm, Matrix.rank,
    LinearMap.finrank_range_add_finrank_ker]
  rw [finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]

omit [Fintype W] in
private theorem span_row_eq :
    Submodule.span ℝ {x | IsOptimalColumn (-Mᵀ) (-v) x} =
      Submodule.span ℝ {x | IsOptimalRow M v x} := by
  simp only [isOptimalColumn_neg_transpose_iff]

/-- **Dimension theorem of Bohnenblust, Karlin and Shapley, and of Gale and Sherman.** The number
of useful actions minus the dimension of the span of the optimal mixtures is the same for both
players.

Reference: Raghavan, *Zero-Sum Two-Person Games*, in *Handbook of Game Theory* 2 (1994), p. 746. -/
theorem IsValue.ncard_add_finrank_eq (h : IsValue M v) :
    (usefulRows M v).ncard + finrank ℝ (Submodule.span ℝ {y | IsOptimalColumn M v y}) =
      (usefulColumns M v).ncard + finrank ℝ (Submodule.span ℝ {x | IsOptimalRow M v x}) := by
  classical
  have : Fintype (usefulColumns M v) := Fintype.ofFinite _
  have : Fintype (usefulRows M v) := Fintype.ofFinite _
  have h₁ := finrank_add_rank h rfl rfl
  have h₂ := finrank_add_rank h.neg_transpose usefulRows_neg_transpose
    usefulColumns_neg_transpose
  rw [span_row_eq] at h₂
  have h₃ : core (-Mᵀ) (-v) (usefulColumns M v) (usefulRows M v) =
      (core M v (usefulRows M v) (usefulColumns M v))ᵀ *
        (-1 : Matrix (usefulRows M v) (usefulRows M v) ℝ) := by
    rw [Matrix.mul_neg, Matrix.mul_one]
    ext
    simp [core]
    ring
  rw [h₃, Matrix.rank_mul_eq_left_of_isUnit_det (-1) _
    (by simp [Matrix.det_neg]), Matrix.rank_transpose] at h₂
  omega

omit [Fintype U] in
/-- The span of the optimal mixtures has dimension one if and only if there is only one optimal
mixture. -/
theorem finrank_span_eq_one_iff (h : ∃ y, IsOptimalColumn M v y) :
    finrank ℝ (Submodule.span ℝ {y | IsOptimalColumn M v y}) = 1 ↔
      ∀ y y', IsOptimalColumn M v y → IsOptimalColumn M v y' → y = y' := by
  obtain ⟨y₀, hy₀⟩ := h
  have hne : y₀ ≠ 0 := fun h₀ => by simpa [h₀] using hy₀.2.1
  constructor
  · intro h₁ y y' hy hy'
    have key {y : W → ℝ} (hy : IsOptimalColumn M v y) : y = y₀ := by
      obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero'
        (⟨y₀, Submodule.subset_span hy₀⟩ : Submodule.span ℝ {y | IsOptimalColumn M v y})
        fun h₀ => hne (congrArg Subtype.val h₀)).1 h₁ ⟨y, Submodule.subset_span hy⟩
      have hc : c • y₀ = y := congrArg Subtype.val hc
      have : c = 1 := by
        have h₂ := hy.2.1
        rw [← hc] at h₂
        simpa [← Finset.mul_sum, hy₀.2.1] using h₂
      rw [← hc, this, one_smul]
    rw [key hy, key hy']
  · intro huniq
    have : {y | IsOptimalColumn M v y} = {y₀} :=
      Set.eq_singleton_iff_unique_mem.2 ⟨hy₀, fun y hy => huniq y y₀ hy hy₀⟩
    rw [this, finrank_span_singleton hne]

omit [Fintype U] in
private theorem one_le_finrank_span (h : ∃ y, IsOptimalColumn M v y) :
    1 ≤ finrank ℝ (Submodule.span ℝ {y | IsOptimalColumn M v y}) := by
  obtain ⟨y₀, hy₀⟩ := h
  rw [Submodule.one_le_finrank_iff, Submodule.ne_bot_iff]
  exact ⟨y₀, Submodule.subset_span hy₀, fun h₀ => by simpa [h₀] using hy₀.2.1⟩

/-- If the column player has only one optimal mixture, then this mixture does not use more columns
than there are useful rows. -/
theorem IsValue.ncard_usefulColumns_le (h : IsValue M v)
    (huniq : ∀ y y', IsOptimalColumn M v y → IsOptimalColumn M v y' → y = y') :
    (usefulColumns M v).ncard ≤ (usefulRows M v).ncard := by
  have h₁ := h.ncard_add_finrank_eq
  rw [(finrank_span_eq_one_iff h.2).2 huniq, ← span_row_eq] at h₁
  have := one_le_finrank_span h.neg_transpose.2
  omega

/-- **Uniqueness for one player is enough.** Let both players have the same number of useful
actions. Then the column player has only one optimal mixture if and only if the row player has only
one. This generalizes Kaplansky's theorem on completely mixed games. -/
theorem IsValue.unique_column_iff_unique_row (h : IsValue M v)
    (hcard : (usefulRows M v).ncard = (usefulColumns M v).ncard) :
    (∀ y y', IsOptimalColumn M v y → IsOptimalColumn M v y' → y = y') ↔
      ∀ x x', IsOptimalRow M v x → IsOptimalRow M v x' → x = x' := by
  have h₁ := h.ncard_add_finrank_eq
  have h₂ := finrank_span_eq_one_iff h.neg_transpose.2
  rw [span_row_eq] at h₂
  simp only [isOptimalColumn_neg_transpose_iff] at h₂
  rw [← finrank_span_eq_one_iff h.2, ← h₂]
  omega

/-- **The same number of actions.** If both players have only one optimal mixture, then these
mixtures use the same number of actions. -/
theorem IsValue.ncard_eq_of_unique (h : IsValue M v)
    (hy : ∀ y y', IsOptimalColumn M v y → IsOptimalColumn M v y' → y = y')
    (hx : ∀ x x', IsOptimalRow M v x → IsOptimalRow M v x' → x = x') :
    (usefulRows M v).ncard = (usefulColumns M v).ncard := by
  refine le_antisymm ?_ (h.ncard_usefulColumns_le hy)
  have := h.neg_transpose.ncard_usefulColumns_le (by simpa [isOptimalColumn_neg_transpose_iff])
  rwa [usefulRows_neg_transpose, usefulColumns_neg_transpose] at this

end

end GameTheoryLib.MatrixGame
