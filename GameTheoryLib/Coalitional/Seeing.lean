module

public import GameTheoryLib.Coalitional.Convex
public import GameTheoryLib.Coalitional.TotallyBalanced

import GameTheoryLib.Coalitional.Balanced
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Coalitions that see each other

A coalition is a corner of a cube, and its worth is the height of a point above this corner. Take
all averages of these points. Two coalitions see each other if the line between their points is on
the upper boundary: no average above this line is higher.

Several classes of games have a simple description in this language. The core is not empty if and
only if the coalition of all players sees the empty coalition (`core_nonempty_iff_sees`). A game is
totally balanced if and only if each coalition sees the empty coalition
(`isTotallyBalanced_iff_sees`). It is convex if and only if each coalition sees all its parts
(`isConvex_iff_sees`).

A game is exact if for each coalition, some payoff vector in the core gives the coalition exactly
its worth. Then each coalition sees the empty coalition and the coalition of all players
(`IsExact.sees`). The source claims that the converse is also true, but it is false, see
`GameTheoryLib.Examples.SixPartners`. For a correct converse, look at the triangle of the three
points (`isExact_iff`).
-/

namespace GameTheoryLib.CoalitionalGame

public section

variable {N : Type*} [Fintype N] [DecidableEq N] {G : CoalitionalGame N ℝ} {S T : Finset N}

/-- The coalitions `S` and `T` see each other: no average of coalitions above a point of the line
from `T` to `S` has a larger average worth than this line.

Reference: Weber, *Games in Coalitional Form* (1994), §9. -/
@[expose]
def Sees (G : CoalitionalGame N ℝ) (S T : Finset N) : Prop :=
  ∀ (w : Finset N → ℝ) (l : ℝ), (∀ U, 0 ≤ w U) → ∑ U, w U = 1 → 0 ≤ l → l ≤ 1 →
    (∀ i, ∑ U with i ∈ U, w U = l * (if i ∈ S then 1 else 0) + (1 - l) * if i ∈ T then 1 else 0) →
      ∑ U, w U * G.worth U ≤ l * G.worth S + (1 - l) * G.worth T

/-- Seeing is symmetric. -/
theorem Sees.symm (h : G.Sees S T) : G.Sees T S := by
  intro w l hw hw₁ hl hl' hc
  have := h w (1 - l) hw hw₁ (by linarith) (by linarith) fun i => by rw [hc i]; ring
  linarith

/-- Seeing is symmetric. -/
theorem sees_comm : G.Sees S T ↔ G.Sees T S := ⟨Sees.symm, Sees.symm⟩

private theorem sum_mul_sum_eq (w : Finset N → ℝ) (x : N → ℝ) (A : Finset N) :
    ∑ U, w U * ∑ i ∈ U ∩ A, x i = ∑ i ∈ A, x i * ∑ U with i ∈ U, w U := by
  have h (U : Finset N) : w U * ∑ i ∈ U ∩ A, x i = ∑ i ∈ A, if i ∈ U then x i * w U else 0 := by
    rw [Finset.inter_comm, ← Finset.filter_mem_eq_inter, Finset.sum_filter, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by split_ifs <;> ring
  simp only [h]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, Finset.sum_filter]

/-- **Prices show that two coalitions see each other.** Let `T` be a part of `S`. Then they see each
other if and only if there are prices for the other players of `S` with two properties. The players
in `S` but not in `T` together get what `S` is worth more than `T`. And each coalition between `T`
and `S` is worth at most as much as `T` and its other players together. -/
theorem sees_iff_exists (hTS : T ⊆ S) : G.Sees S T ↔ ∃ x : N → ℝ,
    G.worth S = G.worth T + ∑ i ∈ S \ T, x i ∧
      ∀ U, T ⊆ U → U ⊆ S → G.worth U ≤ G.worth T + ∑ i ∈ U \ T, x i := by
  constructor
  · intro h
    let p (R : Finset N) := R ∩ S ∪ T
    let H : CoalitionalGame N ℝ := ⟨fun R => G.worth (p R) - G.worth T, by simp [p]⟩
    have hH : H.core.Nonempty := by
      rw [core_nonempty_iff_isBalanced]
      intro w hw
      let L := max 1 (∑ R, w R)
      have hL : 0 < L := one_pos.trans_le (le_max_left _ _)
      have hWL : ∑ R, w R ≤ L := le_max_right _ _
      let w' (U : Finset N) := (∑ R with p R = U, w R) / L +
        if U = T then 1 - (∑ R, w R) / L else 0
      have hsum (f : Finset N → ℝ) : ∑ U, w' U * f U =
          (∑ R, w R * f (p R)) / L + (1 - (∑ R, w R) / L) * f T := by
        have h₁ : ∑ U, (∑ R with p R = U, w R) * f U = ∑ R, w R * f (p R) := by
          refine .trans ?_ (Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
            (g := p) (fun _ _ => Finset.mem_univ _) _)
          refine Finset.sum_congr rfl fun U _ => ?_
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun R hR => by rw [(Finset.mem_filter.1 hR).2]
        simp only [w', add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
          Finset.mem_univ, ite_true]
        rw [← h₁, Finset.sum_div _ fun U => (∑ R with p R = U, w R) * f U]
        refine congrArg (· + _) (Finset.sum_congr rfl fun U _ => ?_)
        ring
      have h₁ := h w' (1 / L) (fun U => ?_) ?_ (by positivity)
        ((div_le_one hL).2 (le_max_left _ _)) fun i => ?_
      · rw [hsum] at h₁
        have h₂ := mul_le_mul_of_nonneg_left h₁ hL.le
        have h₃ : L * ((∑ R, w R * G.worth (p R)) / L + (1 - (∑ R, w R) / L) * G.worth T) =
            ∑ R, w R * G.worth (p R) + (L - ∑ R, w R) * G.worth T := by field_simp
        have h₄ : L * (1 / L * G.worth S + (1 - 1 / L) * G.worth T) =
            G.worth S + (L - 1) * G.worth T := by field_simp
        rw [h₃, h₄] at h₂
        have h₅ : p Finset.univ = S := by simp [p, Finset.union_eq_left.2 hTS]
        change ∑ R, w R * (G.worth (p R) - G.worth T) ≤ G.worth (p Finset.univ) - G.worth T
        simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
        rw [h₅]
        linarith
      · refine add_nonneg (div_nonneg (Finset.sum_nonneg fun R _ => hw.nonneg R) hL.le) ?_
        split_ifs
        · exact sub_nonneg.2 ((div_le_one hL).2 hWL)
        · exact le_rfl
      · have := hsum fun _ => 1
        simp only [mul_one] at this
        rw [this]
        ring
      · have h₂ := hsum fun U => if i ∈ U then 1 else 0
        simp only [mul_ite, mul_one, mul_zero, ← Finset.sum_filter] at h₂ ⊢
        rw [h₂]
        by_cases hT : i ∈ T
        · simp [p, hT, hTS hT]
        · by_cases hS : i ∈ S
          · simp [p, hT, hS, hw.sum_eq_one i]
          · simp [p, hT, hS]
    obtain ⟨x, hx, hx'⟩ := hH
    have hU : ∀ U, T ⊆ U → U ⊆ S → G.worth U ≤ G.worth T + ∑ i ∈ U \ T, x i := fun U hTU hUS => by
      have h₁ := hx' (U \ T)
      have h₂ : p (U \ T) = U := by
        simp only [p]
        rw [Finset.inter_eq_left.2 (Finset.sdiff_subset.trans hUS),
          Finset.sdiff_union_of_subset hTU]
      change G.worth (p (U \ T)) - G.worth T ≤ _ at h₁
      rw [h₂] at h₁
      linarith
    refine ⟨x, (hU S hTS subset_rfl).antisymm ?_, hU⟩
    have h₁ := hx' (S \ T)ᶜ
    have h₂ : p (S \ T)ᶜ = T := by
      ext i
      have := @hTS i
      simp only [p, Finset.mem_union, Finset.mem_inter, Finset.mem_compl, Finset.mem_sdiff]
      tauto
    have h₃ : p Finset.univ = S := by simp [p, Finset.union_eq_left.2 hTS]
    change G.worth (p (S \ T)ᶜ) - G.worth T ≤ _ at h₁
    change _ = G.worth (p Finset.univ) - G.worth T at hx
    rw [h₂, sub_self] at h₁
    rw [h₃] at hx
    have h₄ := Finset.sum_add_sum_compl (S \ T) x
    linarith
  · rintro ⟨x, hx, hx'⟩ w l hw hw₁ hl hl' hc
    have hin : ∀ i ∈ T, ∑ U with i ∈ U, w U = 1 := fun i hi => by
      rw [hc, ite_eq_left (hTS hi), ite_eq_left hi]
      ring
    have hle : ∀ U, w U * G.worth U ≤ w U * (G.worth T + ∑ i ∈ U ∩ (S \ T), x i) := fun U => by
      rcases (hw U).eq_or_lt with h₀ | h₀
      · rw [← h₀, zero_mul, zero_mul]
      have hTU : T ⊆ U := fun i hi => by
        by_contra hiU
        have h₁ := Finset.sum_filter_add_sum_filter_not Finset.univ (fun U => i ∈ U) w
        rw [hin i hi, hw₁] at h₁
        have h₂ := (Finset.sum_eq_zero_iff_of_nonneg fun V _ => hw V).1
          (by linarith : ∑ V with i ∉ V, w V = 0) U (by simpa using hiU)
        exact h₀.ne' h₂
      have hUS : U ⊆ S := fun i hi => by
        by_contra hiS
        have h₁ := hc i
        rw [ite_eq_right hiS, ite_eq_right fun h => hiS (hTS h), mul_zero, mul_zero, add_zero] at h₁
        exact h₀.ne' ((Finset.sum_eq_zero_iff_of_nonneg fun V _ => hw V).1 h₁ U (by simpa using hi))
      have h₁ : U ∩ (S \ T) = U \ T := by
        rw [← Finset.inter_sdiff_assoc, Finset.inter_eq_left.2 hUS]
      rw [h₁]
      exact mul_le_mul_of_nonneg_left (hx' U hTU hUS) h₀.le
    refine (Finset.sum_le_sum fun U _ => hle U).trans_eq ?_
    simp only [mul_add, Finset.sum_add_distrib]
    rw [← Finset.sum_mul, hw₁, sum_mul_sum_eq]
    have h₁ : ∑ i ∈ S \ T, x i * ∑ U with i ∈ U, w U = l * ∑ i ∈ S \ T, x i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have := Finset.mem_sdiff.1 hi
      rw [hc, ite_eq_left this.1, ite_eq_right this.2]
      ring
    rw [h₁, hx]
    ring

/-- **The core.** It is not empty if and only if the coalition of all players sees the empty
coalition.

Reference: Weber, *Games in Coalitional Form* (1994), §9. -/
theorem core_nonempty_iff_sees : G.core.Nonempty ↔ G.Sees Finset.univ ∅ := by
  rw [sees_iff_exists (Finset.empty_subset _)]
  simp only [G.worth_empty, zero_add, Finset.sdiff_empty, Finset.empty_subset, Finset.subset_univ,
    true_imp_iff]
  exact exists_congr fun x => and_congr_left fun _ => eq_comm

/-- **Totally balanced games.** A game is totally balanced if and only if each coalition sees the
empty coalition.

Reference: Weber, *Games in Coalitional Form* (1994), §9. -/
theorem isTotallyBalanced_iff_sees : G.IsTotallyBalanced ↔ ∀ S, G.Sees S ∅ := by
  rw [isTotallyBalanced_iff]
  refine forall_congr' fun S => ?_
  rw [sees_iff_exists (Finset.empty_subset _)]
  simp only [G.worth_empty, zero_add, Finset.sdiff_empty, Finset.empty_subset, true_imp_iff]
  exact exists_congr fun x => and_congr_left fun _ => eq_comm

/-- If a payoff vector in the core gives two coalitions exactly their worths, then they see each
other. -/
theorem sees_of_mem_core {x : N → ℝ} (hx : x ∈ G.core) (hS : ∑ i ∈ S, x i = G.worth S)
    (hT : ∑ i ∈ T, x i = G.worth T) : G.Sees S T := by
  intro w l hw _ _ _ hc
  have h₁ : ∑ U, w U * ∑ i ∈ U, x i = l * G.worth S + (1 - l) * G.worth T := by
    have h₂ := sum_mul_sum_eq w x Finset.univ
    simp only [Finset.inter_univ] at h₂
    rw [h₂, ← hS, ← hT]
    simp only [hc, mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_mem,
      Finset.univ_inter, Finset.mul_sum]
    congr 1 <;> exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [← h₁]
  exact Finset.sum_le_sum fun U _ => mul_le_mul_of_nonneg_left (hx.2 U) (hw U)

/-- **Convex games.** A game is convex if and only if each coalition sees all its parts.

Reference: Weber, *Games in Coalitional Form* (1994), §9. -/
theorem isConvex_iff_sees : G.IsConvex ↔ ∀ ⦃S T : Finset N⦄, T ⊆ S → G.Sees S T := by
  constructor
  · intro h S T hTS
    obtain ⟨x, hx, hT, hS⟩ := isConvex_iff_forall_exists_mem_core.1 h hTS
    exact sees_of_mem_core hx hS hT
  · intro h A B
    obtain ⟨x, hx, hx'⟩ := (sees_iff_exists (Finset.inter_subset_left.trans
      Finset.subset_union_left)).1 (h (Finset.inter_subset_left.trans
        (Finset.subset_union_left (s₂ := B))) : G.Sees (A ∪ B) (A ∩ B))
    have hA := hx' A Finset.inter_subset_left Finset.subset_union_left
    have hB := hx' B Finset.inter_subset_right Finset.subset_union_right
    have h₁ : (A ∪ B) \ (A ∩ B) = A \ (A ∩ B) ∪ B \ (A ∩ B) := Finset.union_sdiff_distrib _ _ _
    have h₂ : Disjoint (A \ (A ∩ B)) (B \ (A ∩ B)) := by
      rw [Finset.disjoint_left]
      intro i hi hi'
      simp only [Finset.mem_sdiff, Finset.mem_inter] at hi hi'
      tauto
    rw [h₁, Finset.sum_union h₂] at hx
    linarith

/-! ### Exact games -/

/-- A game is exact if for each coalition, some payoff vector in the core gives the coalition
exactly its worth.

Reference: Weber, *Games in Coalitional Form* (1994), §9. -/
@[expose]
def IsExact (G : CoalitionalGame N ℝ) : Prop := ∀ S, ∃ x ∈ G.core, ∑ i ∈ S, x i = G.worth S

/-- Convex games are exact. -/
theorem IsConvex.isExact (h : G.IsConvex) : G.IsExact := fun S => by
  obtain ⟨x, hx, hS, -⟩ := isConvex_iff_forall_exists_mem_core.1 h (subset_refl S)
  exact ⟨x, hx, hS⟩

/-- In an exact game, each coalition sees the empty coalition and the coalition of all players. The
converse is false, see `GameTheoryLib.Examples.SixPartners.not_isExact`.

Reference: Weber, *Games in Coalitional Form* (1994), §9. -/
theorem IsExact.sees (h : G.IsExact) (S : Finset N) : G.Sees S ∅ ∧ G.Sees S Finset.univ := by
  obtain ⟨x, hx, hS⟩ := h S
  exact ⟨sees_of_mem_core hx hS (by simp [G.worth_empty]), sees_of_mem_core hx hS hx.1⟩

/-- **Exact games.** A game is exact if and only if the following is true for each coalition `S`. If
some weights cover each player of `S` exactly `1 + d` times, and all others `d` times, then the
weighted sum of the worths is at most the worth of `S` and `d` times the worth of all players. So
the triangle of `S`, the empty coalition and all players is on the upper boundary. -/
theorem isExact_iff : G.IsExact ↔ ∀ (S : Finset N) (w : Finset N → ℝ) (d : ℝ), (∀ U, 0 ≤ w U) →
    0 ≤ d → (∀ i, ∑ U with i ∈ U, w U = d + if i ∈ S then 1 else 0) →
      ∑ U, w U * G.worth U ≤ G.worth S + d * G.worth Finset.univ := by
  constructor
  · intro h S w d hw _ hc
    obtain ⟨x, hx, hS⟩ := h S
    have h₁ : ∑ U, w U * ∑ i ∈ U, x i = G.worth S + d * G.worth Finset.univ := by
      have h₂ := sum_mul_sum_eq w x Finset.univ
      simp only [Finset.inter_univ] at h₂
      rw [h₂, ← hS, ← hx.1]
      simp only [hc, mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_mem, Finset.univ_inter, Finset.mul_sum]
      rw [add_comm]
      congr 1
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [← h₁]
    exact Finset.sum_le_sum fun U _ => mul_le_mul_of_nonneg_left (hx.2 U) (hw U)
  · intro h S
    have hbal : G.IsBalanced := fun w hw => by
      simpa using h Finset.univ w 0 hw.nonneg le_rfl fun i => by simpa using hw.sum_eq_one i
    by_cases hS : S = Finset.univ
    · obtain ⟨x, hx⟩ := core_nonempty_iff_isBalanced.2 hbal
      exact ⟨x, hx, by rw [hS]; exact hx.1⟩
    have hSc : Sᶜ.Nonempty := by
      rwa [Finset.nonempty_iff_ne_empty, ne_eq, Finset.compl_eq_empty_iff]
    let m := max (G.worth Sᶜ) (G.worth Finset.univ - G.worth S)
    -- All others together can also claim what `S` does not need.
    let H : CoalitionalGame N ℝ := ⟨fun U => if U = Sᶜ then m else G.worth U, by
      rw [ite_eq_right hSc.ne_empty.symm, G.worth_empty]⟩
    have hHG (U : Finset N) : G.worth U ≤ H.worth U := by
      change _ ≤ if U = Sᶜ then m else G.worth U
      split_ifs with hU
      · rw [hU]; exact le_max_left _ _
      · exact le_rfl
    have hHS : H.worth Sᶜ = m := ite_eq_left rfl
    have hsplit (w : Finset N → ℝ) : ∑ U, w U * H.worth U =
        ∑ U, w U * G.worth U + w Sᶜ * (m - G.worth Sᶜ) := by
      have h₁ (U : Finset N) : w U * H.worth U =
          w U * G.worth U + if U = Sᶜ then w Sᶜ * (m - G.worth Sᶜ) else 0 := by
        change w U * (if U = Sᶜ then m else G.worth U) = _
        split_ifs with hU
        · rw [hU]; ring
        · ring
      simp only [h₁, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have hHbal : H.IsBalanced := fun w hw => by
      rw [hsplit]
      have hGw := hbal w hw
      refine le_trans ?_ (hHG Finset.univ)
      rcases max_choice (G.worth Sᶜ) (G.worth Finset.univ - G.worth S) with hm | hm
      · rw [show m = G.worth Sᶜ from hm, sub_self, mul_zero, add_zero]
        exact hGw
      rw [show m = G.worth Finset.univ - G.worth S from hm]
      obtain ⟨a, haS⟩ : ∃ a, a = w Sᶜ := ⟨_, rfl⟩
      rcases (haS ▸ hw.nonneg Sᶜ : 0 ≤ a).eq_or_lt with ha | ha
      · rw [← haS, ← ha, zero_mul, add_zero]
        exact hGw
      have ha₁ : a ≤ 1 := by
        obtain ⟨i, hi⟩ := hSc
        rw [haS, ← hw.sum_eq_one i]
        exact Finset.single_le_sum (fun U _ => hw.nonneg U) (by simpa using hi)
      let w' (U : Finset N) := (w U - if U = Sᶜ then a else 0) / a
      have h₁ := h S w' ((1 - a) / a) (fun U => ?_) (div_nonneg (by linarith) ha.le) fun i => ?_
      · have h₂ : ∑ U, w' U * G.worth U = (∑ U, w U * G.worth U - a * G.worth Sᶜ) / a := by
          have h₃ (U : Finset N) : w' U * G.worth U =
              (w U * G.worth U - if U = Sᶜ then a * G.worth Sᶜ else 0) / a := by
            simp only [w']
            split_ifs with hU
            · rw [hU]; ring
            · ring
          simp only [h₃, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_ite_eq',
            Finset.mem_univ, ite_true]
        rw [h₂, div_le_iff₀ ha] at h₁
        have h₄ : (G.worth S + (1 - a) / a * G.worth Finset.univ) * a =
            a * G.worth S + (1 - a) * G.worth Finset.univ := by
          have := ha.ne'
          field_simp
        rw [h₄] at h₁
        rw [← haS]
        linarith
      · refine div_nonneg ?_ ha.le
        split_ifs with hU
        · rw [hU, haS]; exact (sub_self _).ge
        · rw [sub_zero]; exact hw.nonneg U
      · simp only [w', ← Finset.sum_div, Finset.sum_sub_distrib, hw.sum_eq_one i]
        have h₂ : (∑ U with i ∈ U, if U = Sᶜ then a else 0) = if i ∈ S then 0 else a := by
          rw [Finset.sum_ite_eq']
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl]
          split_ifs <;> tauto
        rw [h₂]
        have := ha.ne'
        split_ifs
        · field_simp
          ring
        · field_simp
          ring
    obtain ⟨x, hx, hx'⟩ := core_nonempty_iff_isBalanced.2 hHbal
    have hN : H.worth Finset.univ = G.worth Finset.univ := by
      change (if Finset.univ = Sᶜ then m else _) = _
      split_ifs with hU
      · have hS₀ : S = ∅ := by rw [← compl_compl S, ← hU, Finset.compl_univ]
        simp [m, hS₀, G.worth_empty]
      · rfl
    have hxG : x ∈ G.core := ⟨hx.trans hN, fun U => (hHG U).trans (hx' U)⟩
    refine ⟨x, hxG, le_antisymm ?_ (hxG.2 S)⟩
    have h₁ := hx' Sᶜ
    rw [hHS] at h₁
    have h₂ : G.worth Finset.univ - G.worth S ≤ m := le_max_right _ _
    have h₃ := Finset.sum_add_sum_compl S x
    rw [hxG.1] at h₃
    linarith

end

end GameTheoryLib.CoalitionalGame
