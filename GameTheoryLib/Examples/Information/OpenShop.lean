module

public import GameTheoryLib.Information.Knowledge.IteratedExpectations
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Is the shop open?

There are four states, `0` to `3`. A shop is open in the states `0` and `2`. Ann learns if the state
is one of `0, 1`, or one of `2, 3`. Bob learns if it is one of `1, 2`, or one of `3, 0`. So nobody
learns if the shop is open. Ann gives the probability `q` to it, and Bob gives the probability
`1 - q` to it.

If Ann starts, then all iterated expectations are `q`, and if Bob starts, they are `1 - q`. There is
a common prior only for `q = 1 / 2`, and then the limits are averages over the four states.

For `q = 1`, the players are sometimes sure that the true state is impossible. Then there is a
random variable for which the iterated expectations do not converge.
-/

namespace GameTheoryLib.Examples.OpenShop

@[expose] public section

open BeliefSpace Convexity Filter MathlibExtras Topology

/-- The state to which the player gives the probability `q`. Player `0` is Ann. -/
def likely : Fin 2 → Fin 4 → Fin 4 := ![![0, 0, 2, 2], ![3, 1, 1, 3]]

/-- The other state with the same information. -/
def other : Fin 2 → Fin 4 → Fin 4 := ![![1, 1, 3, 3], ![0, 2, 2, 0]]

/-- The belief space. -/
noncomputable def space (q : ℝ) (hq : 0 ≤ q ∧ q ≤ 1) : BeliefSpace (Fin 2) (Fin 4) where
  belief i ω := .duple (likely i ω) (other i ω) hq.1 (sub_nonneg.mpr hq.2) (add_sub_cancel q 1)
  coherent i ω ω' h := by
    have h₁ : ω' = likely i ω ∨ ω' = other i ω := by
      contrapose! h
      simp [StdSimplex.duple, h.1, h.2]
    have h₂ : likely i ω' = likely i ω ∧ other i ω' = other i ω := by
      clear h hq
      revert i ω ω'
      decide
    simp only [h₂.1, h₂.2]

variable {q : ℝ} {hq : 0 ≤ q ∧ q ≤ 1}

/-- The expectations are averages of two values. -/
theorem expectation_eq (i : Fin 2) (y : Fin 4 → ℝ) (ω : Fin 4) :
    (space q hq).expectation i y ω = q * y (likely i ω) + (1 - q) * y (other i ω) := by
  change (StdSimplex.duple (likely i ω) (other i ω) hq.1 (sub_nonneg.mpr hq.2)
    (add_sub_cancel q 1)).iConvexComb y = _
  rw [iConvexComb_eq_sum, StdSimplex.duple]
  rw [Finsupp.sum_add_index' (by simp) (by simp [add_mul]), Finsupp.sum_single_index (by simp),
    Finsupp.sum_single_index (by simp)]
  rfl

/-- The shop is open in two states. -/
def isOpen : Fin 4 → ℝ := ![1, 0, 1, 0]

/-- If Ann starts, then the iterated expectations are `q`. If Bob starts, they are `1 - q`. The
order of the other players is not important. -/
theorem iteratedExpectation_isOpen (s : ℕ → Fin 2) (n : ℕ) (ω : Fin 4) :
    (space q hq).iteratedExpectation s isOpen (n + 1) ω = if s 0 = 0 then q else 1 - q := by
  induction n generalizing ω with
  | zero =>
    rw [iteratedExpectation, iteratedExpectation, expectation_eq]
    generalize s 0 = i
    fin_cases i <;> fin_cases ω <;> simp [likely, other, isOpen]
  | succ n ih =>
    rw [iteratedExpectation, expectation_eq, ih, ih]
    ring

/-- All four states have the same probability. -/
noncomputable def uniform : StdSimplex ℝ (Fin 4) where
  weights := Finsupp.equivFunOnFinite.symm fun _ => 1 / 4
  nonneg _ := by norm_num
  total := by
    rw [Finsupp.sum_fintype _ _ fun _ => rfl]
    norm_num [Fin.sum_univ_four]

/-- For `q = 1 / 2`, this is a common prior. -/
theorem isConsistent_uniform {hq : (0 : ℝ) ≤ 1 / 2 ∧ (1 / 2 : ℝ) ≤ 1} :
    (space (1 / 2) hq).IsConsistent uniform := fun i => by
  refine StdSimplex.weights_inj.mp (Finsupp.ext fun ω' => ?_)
  rw [weights_iConvexComb_apply, iConvexComb_eq_univ_sum, Fin.sum_univ_four]
  fin_cases i <;> fin_cases ω' <;>
    norm_num [uniform, space, StdSimplex.duple, likely, other, Finsupp.single_apply]

/-- There is a common prior if and only if both players give the same probability to an open
shop. -/
theorem exists_isConsistent_iff : (∃ p, (space q hq).IsConsistent p) ↔ q = 1 / 2 := by
  constructor
  · rintro ⟨p, hp⟩
    have h (i : Fin 2) : p.iConvexComb isOpen = if i = 0 then q else 1 - q := by
      rw [← hp.iConvexComb_iteratedExpectation (fun _ => i) isOpen 1]
      exact (iConvexComb_congr fun ω _ => iteratedExpectation_isOpen _ 0 ω).trans
        (iConvexComb_const _ _)
    have := (h 0).symm.trans (h 1)
    norm_num at this
    linarith
  · rintro rfl
    exact ⟨uniform, isConsistent_uniform⟩

/-- There is no smaller belief subspace, also for `q = 1`. -/
theorem eq_univ_of_isSubspace (h0 : 0 < q) {Z : Set (Fin 4)} (hZ : Z.Nonempty)
    (h : (space q hq).IsSubspace Z) : Z = Set.univ := by
  have hlikely (i : Fin 2) {ω : Fin 4} (hω : ω ∈ Z) : likely i ω ∈ Z := by
    refine h ω hω i (ne_of_gt ?_)
    simp only [space, StdSimplex.duple, Finsupp.add_apply, Finsupp.single_eq_same]
    have : 0 ≤ (Finsupp.single (other i ω) (1 - q)) (likely i ω) := by
      rw [Finsupp.single_apply]
      split_ifs
      exacts [sub_nonneg.mpr hq.2, le_rfl]
    linarith
  have h₁ (ω : Fin 4) (hω : ω ∈ Z) : 0 ∈ Z := by
    fin_cases ω
    · exact hω
    · exact hlikely 0 hω
    · exact hlikely 0 (hlikely 1 hω)
    · exact hlikely 0 (hlikely 1 (hlikely 0 hω))
  obtain ⟨ω, hω⟩ := hZ
  have h0 := h₁ ω hω
  have h3 : (3 : Fin 4) ∈ Z := hlikely 1 h0
  have h2 : (2 : Fin 4) ∈ Z := hlikely 0 h3
  have h1 : (1 : Fin 4) ∈ Z := hlikely 1 h2
  refine Set.eq_univ_of_forall fun ω => ?_
  fin_cases ω
  exacts [h0, h1, h2, h3]

/-- For `q = 1 / 2`, the iterated expectations of every random variable converge to its average. It
is enough that both players appear infinitely often. -/
theorem tendsto_average {hq : (0 : ℝ) ≤ 1 / 2 ∧ (1 / 2 : ℝ) ≤ 1} {s : ℕ → Fin 2}
    (hs : ∀ i, ∃ᶠ n in atTop, s n = i) (y : Fin 4 → ℝ) (ω : Fin 4) :
    Tendsto (fun n => (space (1 / 2) hq).iteratedExpectation s y n ω) atTop
      (𝓝 ((y 0 + y 1 + y 2 + y 3) / 4)) := by
  have h := (isConsistent_uniform (hq := hq)).tendsto_iteratedExpectation (fun i ω => ?_)
    (fun Z => eq_univ_of_isSubspace (by norm_num)) hs y ω
  · convert h using 2
    rw [iConvexComb_eq_univ_sum, Fin.sum_univ_four]
    simp only [uniform, Finsupp.equivFunOnFinite_symm_apply_apply]
    ring
  · change ((space (1 / 2) hq).belief i ω).weights ω ≠ 0
    fin_cases i <;> fin_cases ω <;>
      norm_num [space, StdSimplex.duple, likely, other, Finsupp.single_apply]

/-- For `q = 1`, the iterated expectations of this random variable repeat after four steps. -/
theorem iteratedExpectation_one {hq : (0 : ℝ) ≤ 1 ∧ (1 : ℝ) ≤ 1} (n : ℕ) :
    (space 1 hq).iteratedExpectation (takeTurns 0) ![1, 0, 0, 0] (4 * n + 1) = ![1, 1, 0, 0] ∧
    (space 1 hq).iteratedExpectation (takeTurns 0) ![1, 0, 0, 0] (4 * n + 3) = ![0, 0, 1, 1] := by
  have hturn (m : ℕ) (k : Fin 4) : takeTurns 0 (4 * m + k) = ![0, 1, 0, 1] k := by
    have h4 : Even (4 * m + k) ↔ Even (k : ℕ) := by
      rw [Nat.even_add]
      simp [show Even (4 * m) from ⟨2 * m, by lia⟩]
    simp only [takeTurns, h4]
    clear h4
    revert k
    decide
  have hstep (m : ℕ) {f : Fin 4 → ℝ} (k : Fin 4) (h : (space 1 hq).iteratedExpectation
      (takeTurns 0) ![1, 0, 0, 0] (4 * m + k) = f) : (space 1 hq).iteratedExpectation
      (takeTurns 0) ![1, 0, 0, 0] (4 * m + k + 1) = fun ω => f (likely (![0, 1, 0, 1] k) ω) := by
    funext ω
    rw [iteratedExpectation, h, hturn, expectation_eq]
    ring
  have h13 (m : ℕ) (h : (space 1 hq).iteratedExpectation (takeTurns 0) ![1, 0, 0, 0] (4 * m + 1) =
      ![1, 1, 0, 0]) : (space 1 hq).iteratedExpectation (takeTurns 0) ![1, 0, 0, 0] (4 * m + 3) =
      ![0, 0, 1, 1] := by
    refine (hstep m 2 (hstep m 1 h)).trans ?_
    funext ω
    fin_cases ω <;> rfl
  suffices h : (space 1 hq).iteratedExpectation (takeTurns 0) ![1, 0, 0, 0] (4 * n + 1) =
      ![1, 1, 0, 0] from ⟨h, h13 n h⟩
  induction n with
  | zero =>
    refine (hstep 0 0 rfl).trans ?_
    funext ω
    fin_cases ω <;> rfl
  | succ m ih =>
    refine (hstep (m + 1) 0 (hstep m 3 (h13 m ih))).trans ?_
    funext ω
    fin_cases ω <;> rfl

/-- **The players must consider the true state possible.** For `q = 1`, there is no smaller belief
subspace, but the iterated expectations of this random variable do not converge. -/
theorem not_tendsto {hq : (0 : ℝ) ≤ 1 ∧ (1 : ℝ) ≤ 1} (c : ℝ) :
    ¬ Tendsto (fun n => (space 1 hq).iteratedExpectation (takeTurns 0) ![1, 0, 0, 0] n 0) atTop
      (𝓝 c) := by
  intro h
  have h₁ := h.comp (tendsto_atTop_mono (fun n : ℕ => (by lia : n ≤ 4 * n + 1)) tendsto_id)
  have h₃ := h.comp (tendsto_atTop_mono (fun n : ℕ => (by lia : n ≤ 4 * n + 3)) tendsto_id)
  have e₁ := tendsto_nhds_unique h₁ (tendsto_const_nhds.congr fun n => by
    simp [(iteratedExpectation_one (hq := hq) n).1] : Tendsto _ atTop (𝓝 (1 : ℝ)))
  have e₃ := tendsto_nhds_unique h₃ (tendsto_const_nhds.congr fun n => by
    simp [(iteratedExpectation_one (hq := hq) n).2] : Tendsto _ atTop (𝓝 (0 : ℝ)))
  exact one_ne_zero (e₁.symm.trans e₃)

end

end GameTheoryLib.Examples.OpenShop
