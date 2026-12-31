module

public import GameTheoryLib.Coalitional.MarketPrices
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Two traders and many traders

Two traders own two goods. The first one has three units of the first good and one unit of the
second good. For the second trader, it is the other way round. Both like the bundle `(x, y)` with
the utility `√x + √y`, so both want to have some of each good.

With equal prices, both get two units of each good. This is a competitive equilibrium
(`isCompetitive_equal`). But the two traders can also agree that the first trader gets less, namely
`1.9` units of each good, and the second trader gets the rest. This is stable too, because no trader
alone can do better (`isStable_unequal`). But there are no prices for it (`not_isCompetitive`). So,
by the theorem of Debreu and Scarf, it is not stable any more if there are enough traders of both
kinds (`exists_not_isStable`).

The example is our own.
-/

namespace GameTheoryLib.Examples.EdgeworthBox

public section

open Finset

private theorem concaveOn_sqrt : ConcaveOn ℝ (Set.Ici 0) Real.sqrt :=
  Real.strictConcaveOn_sqrt.concaveOn

/-- Both traders have the utility `√x + √y`. The first one owns `(3, 1)` and the second one owns
`(1, 3)`. -/
@[expose] noncomputable def economy : ExchangeEconomy (Fin 2) (Fin 2) where
  endowment := ![![3, 1], ![1, 3]]
  endowment_nonneg i l := by fin_cases i <;> fin_cases l <;> norm_num
  utility _ x := √(x 0) + √(x 1)
  continuousOn_utility _ := by fun_prop
  quasiconcaveOn_utility _ := by
    have h (l : Fin 2) : ConcaveOn ℝ (Set.Ici (0 : Fin 2 → ℝ)) fun x => √(x l) :=
      ⟨convex_Ici 0, fun x hx y hy a b ha hb hab => concaveOn_sqrt.2 (hx l) (hy l) ha hb hab⟩
    exact ((h 0).add (h 1)).quasiconcaveOn

/-- Each trader gets the same amount of both goods. The first trader gets `a` units of each good. -/
@[expose] def share (a : ℝ) : Fin 2 → Fin 2 → ℝ := ![![a, a], ![4 - a, 4 - a]]

private theorem share_mem {a : ℝ} (h₀ : 0 ≤ a) (h₁ : a ≤ 4) :
    share a ∈ economy.allocations univ := by
  refine ⟨fun i l => ?_, fun i hi => absurd (mem_univ i) hi, ?_⟩
  · fin_cases i <;> fin_cases l <;> simp [share] <;> linarith
  · ext l
    fin_cases l <;> simp [share, economy] <;> norm_num

/-- A bundle that is better than `(a, a)` has more than `2 * a` units. -/
private theorem lt_add_of_better {a : ℝ} (ha : 0 ≤ a) {x : Fin 2 → ℝ} (hx : 0 ≤ x)
    (h : √a + √a < √(x 0) + √(x 1)) : 2 * a < x 0 + x 1 := by
  have h₀ := Real.sq_sqrt (hx 0)
  have h₁ := Real.sq_sqrt (hx 1)
  have h₂ := Real.sq_sqrt ha
  have h₃ := Real.sqrt_nonneg a
  nlinarith [sq_nonneg (√(x 0) - √(x 1))]

/-- With equal prices, both traders get two units of each good. -/
theorem isCompetitive_equal : economy.IsCompetitive 1 (share 2) := by
  refine ⟨share_mem (by norm_num) (by norm_num), fun i => ?_⟩
  have hi : share 2 i = ![2, 2] := by fin_cases i <;> simp [share]; norm_num
  have hω : (1 : Fin 2 → ℝ) ⬝ᵥ economy.endowment i = 4 := by
    fin_cases i <;> simp [economy, dotProduct, Fin.sum_univ_two] <;> norm_num
  rw [hω, hi]
  refine ⟨by simp [dotProduct, Fin.sum_univ_two]; norm_num, fun x hx h => ?_⟩
  have : 2 * (2 : ℝ) < x 0 + x 1 := lt_add_of_better (by norm_num) hx h
  simp only [dotProduct, Pi.one_apply, one_mul, Fin.sum_univ_two]
  linarith

/-- The two traders can also agree on another allocation. -/
theorem isStable_unequal : economy.IsStable (share (19 / 10)) := by
  refine ⟨share_mem (by norm_num) (by norm_num), fun S hS z' hz' => ?_⟩
  by_contra! h
  have h₀ (hi : 0 ∈ S) : 2 * (19 / 10) < z' 0 0 + z' 0 1 :=
    lt_add_of_better (by norm_num) (hz'.1 0) (h 0 hi)
  have h₁ (hi : 1 ∈ S) : 2 * (4 - 19 / 10) < z' 1 0 + z' 1 1 :=
    lt_add_of_better (by norm_num) (hz'.1 1) (h 1 hi)
  have hsum (l : Fin 2) := congrFun hz'.2.2 l
  by_cases hi : 0 ∈ S <;> by_cases hj : 1 ∈ S
  · have hS : S = univ := eq_univ_of_forall fun i => by fin_cases i <;> assumption
    have h₂ := hsum 0
    have h₃ := hsum 1
    simp [hS, economy] at h₂ h₃
    linarith [h₀ hi, h₁ hj]
  · -- The first trader alone.
    have hS : S = {0} := by ext i; fin_cases i <;> simp [hi, hj]
    have h₂ := h 0 hi
    have h₃ : z' 0 = ![3, 1] := by simpa [hS, economy] using hz'.2.2
    have h₄ : √3 < 1.7321 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
    have h₅ : 1.378 < √(19 / 10) := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
    simp [h₃, economy, share] at h₂
    norm_num at h₄ h₅
    linarith
  · -- The second trader alone.
    have hS : S = {1} := by ext i; fin_cases i <;> simp [hi, hj]
    have h₂ := h 1 hj
    have h₃ : z' 1 = ![1, 3] := by simpa [hS, economy] using hz'.2.2
    have h₄ : √3 < 1.7321 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
    have h₅ : 1.4 < √(4 - 19 / 10) := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
    simp [h₃, economy, share] at h₂
    norm_num at h₂ h₄ h₅
    linarith
  · obtain ⟨i, h'⟩ := hS
    fin_cases i <;> contradiction

/-- There are no prices for the other allocation. -/
theorem not_isCompetitive (p : Fin 2 → ℝ) : ¬economy.IsCompetitive p (share (19 / 10)) := by
  intro h
  have h₀ := (h.2 0).1
  have h₁ := (h.2 1).1
  have hbig := (h.2 0).2 ![9, 9] (fun l => by fin_cases l <;> norm_num) (by
    have h₂ : √(19 / 10) < √9 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    change √(19 / 10) + √(19 / 10) < √9 + √9
    linarith)
  have hbetter := (h.2 0).2 ![9 / 4, 8 / 5] (fun l => by fin_cases l <;> norm_num) (by
    have h₂ : √(9 / 4) = 3 / 2 := by
      rw [show (9 / 4 : ℝ) = (3 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have h₃ : 1.26 < √(8 / 5) := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
    have h₄ : √(19 / 10) < 1.379 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
    change √(19 / 10) + √(19 / 10) < √(9 / 4) + √(8 / 5)
    rw [h₂]
    norm_num at h₃ h₄ ⊢
    linarith)
  simp [economy, share, dotProduct, Fin.sum_univ_two] at h₀ h₁ hbig hbetter
  linarith

private theorem strictMonoOn_utility (i : Fin 2) :
    StrictMonoOn (economy.utility i) (Set.Ici 0) := fun x hx y _ hxy => by
  obtain ⟨hle, l, hl⟩ := Pi.lt_def.1 hxy
  have h₀ := Real.sqrt_le_sqrt (hle 0)
  have h₁ := Real.sqrt_le_sqrt (hle 1)
  have h₂ := Real.sqrt_lt_sqrt (hx l) hl
  change √(x 0) + √(x 1) < √(y 0) + √(y 1)
  fin_cases l
  · exact add_lt_add_of_lt_of_le h₂ h₁
  · exact add_lt_add_of_le_of_lt h₀ h₂

/-- **More traders.** If there are enough traders of both kinds, then the other allocation is not
stable. -/
theorem exists_not_isStable :
    ∃ r, ¬(economy.replicate r).IsStable fun i => share (19 / 10) i.1 := by
  by_contra! h
  obtain ⟨p, hp⟩ := (ExchangeEconomy.forall_isStable_iff
    (fun i l => by fin_cases i <;> fin_cases l <;> simp [economy])
    strictMonoOn_utility).1 h
  exact not_isCompetitive p hp

end

end GameTheoryLib.Examples.EdgeworthBox
