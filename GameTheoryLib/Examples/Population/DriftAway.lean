module

public import GameTheoryLib.Population.Genes

import GameTheoryLib.MathlibExtras.SimplexTopology
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A stable strategy with mutants whose share grows

There are two actions, and two agents earn `2` if they use different actions and `1` otherwise. The
evolutionarily stable strategy `half` uses both actions with the probability one half. There are
three variants of one gene. Agents with the variants `0` and `1` use `half`. An agent with one
mutant gene `2` always uses the action `1` if the other gene is `0`, and the action `0` if the other
gene is `1`. An agent with two mutant genes uses the action `1`.

At the start, half of the genes are `0` and half are `1`. As close as we like to this state, there
are states in which the share of the mutant gene grows in the next generation
(`frequently_alleleShare_lt`). This happens because the average strategy of the agents with one
mutant gene is close to `half`, and its small difference to `half` balances the agents with two
mutant genes.

So this is a counterexample to Result 16 of Hammerstein & Selten, *Game Theory and Evolutionary
Biology*, Handbook of Game Theory 2 (1994), ch. 28, page 961. It says that the share of the mutants
never grows close to such a state.
-/

namespace GameTheoryLib.Examples.DriftAway

public section

open Convexity Filter GeneModel MathlibExtras PopulationGame Set
open scoped Topology

/-- Different actions are better. -/
@[expose] def fitness (a b : Fin 2) : ℝ := if a = b then 1 else 2

/-- Both actions have the probability one half. -/
noncomputable def half : StdSimplex ℝ (Fin 2) where
  weights := Finsupp.equivFunOnFinite.symm ![1 / 2, 1 / 2]
  nonneg a := by fin_cases a <;> simp
  total := by
    rw [Finsupp.sum_fintype _ _ fun _ => rfl]
    simp [Fin.sum_univ_two]
    norm_num

private theorem weights_half (a : Fin 2) : half.weights a = 1 / 2 := by
  fin_cases a <;> rfl

private theorem weights_zero (q : StdSimplex ℝ (Fin 2)) : q.weights 0 = 1 - q.weights 1 := by
  have h := StdSimplex.total_of_fintype q
  rw [Fin.sum_univ_two] at h
  linarith

/-- The payoff of the strategy `r` against `q`. -/
private theorem groupPayoff_eq (r q : StdSimplex ℝ (Fin 2)) :
    (matching fitness).groupPayoff r q =
      3 / 2 - 2 * (r.weights 1 - 1 / 2) * (q.weights 1 - 1 / 2) := by
  rw [groupPayoff_eq_sum, Fin.sum_univ_two]
  simp only [matching, iConvexComb_eq_univ_sum, Fin.sum_univ_two, fitness, weights_zero r,
    weights_zero q]
  norm_num
  ring

/-- The strategy `half` is evolutionarily stable. -/
theorem resistsMutants_half : (matching fitness).ResistsMutants half := by
  refine resistsMutants_matching_iff.2 ⟨fun r => ?_, fun r hr _ => ?_⟩
  · simp [groupPayoff_eq, weights_half]
  · have h : r.weights 1 - 1 / 2 ≠ 0 := by
      intro h
      refine hr (StdSimplex.weights_inj.mp (Finsupp.ext fun a => ?_))
      rw [weights_half]
      fin_cases a
      · change r.weights 0 = _
        rw [weights_zero]
        linarith
      · change r.weights 1 = _
        linarith
    rw [groupPayoff_eq, groupPayoff_eq, weights_half]
    have := mul_self_pos.2 h
    linarith

/-- The strategy for two variants of the gene. -/
noncomputable def table : Fin 3 → Fin 3 → StdSimplex ℝ (Fin 2) :=
  ![![half, half, .single 1], ![half, half, .single 0], ![.single 1, .single 0, .single 1]]

/-- There is only one gene, because all agents have the same second gene. -/
noncomputable def model : GeneModel (Fin 3) Unit (Fin 2) where
  fitness := fitness
  fitness_pos a b := by
    unfold fitness
    split_ifs <;> norm_num
  strategy g h := table g.1 h.1
  strategy_comm := by
    rintro ⟨i, -⟩ ⟨k, -⟩
    fin_cases i <;> fin_cases k <;> rfl
  strategy_swap _ _ _ _ := rfl
  recombination := 0
  recombination_mem := ⟨le_rfl, by norm_num⟩

/-- All agents without the mutant gene use `half`. -/
theorem strategy_eq_half {i k : Fin 3} (hi : i ≠ 2) (hk : k ≠ 2) :
    model.strategy (i, ()) (k, ()) = half := by
  fin_cases i <;> fin_cases k <;> first | rfl | exact absurd rfl hi | exact absurd rfl hk

/-- The share of the mutant gene is `b`. The variant `0` is a little rarer than the variant `1`. -/
private noncomputable def state (b : ℝ) (hb : b ∈ Icc (0 : ℝ) 1) : StdSimplex ℝ (Fin 3 × Unit) where
  weights := Finsupp.equivFunOnFinite.symm fun g =>
    ![(1 - b) * (1 / 2 - 3 * b / 8), (1 - b) * (1 / 2 + 3 * b / 8), b] g.1
  nonneg := by
    rintro ⟨i, -⟩
    have h := sub_nonneg.2 hb.2
    fin_cases i
    · exact mul_nonneg h (by linarith [hb.2])
    · exact mul_nonneg h (by linarith [hb.1])
    · exact hb.1
  total := by
    rw [Finsupp.sum_fintype _ _ fun _ => rfl, Fintype.sum_prod_type]
    simp [Fin.sum_univ_three]
    ring

/-- At the start, half of the genes are `0` and half are `1`. -/
noncomputable def start : StdSimplex ℝ (Fin 3 × Unit) := state 0 (left_mem_Icc.2 zero_le_one)

theorem weights_start (i : Fin 3) : start.weights (i, ()) = ![1 / 2, 1 / 2, 0] i := by
  change ![(1 - 0) * (1 / 2 - 3 * 0 / 8), (1 - 0) * (1 / 2 + 3 * 0 / 8), (0 : ℝ)] i = _
  norm_num

/-- If the share of the mutant gene is small, then it grows. -/
private theorem lt_alleleShare_next {b : ℝ} (hb : b ∈ Ioo (0 : ℝ) (1 / 3)) :
    alleleShare (state b ⟨hb.1.le, by linarith [hb.2]⟩) 2 <
      alleleShare (model.next (state b ⟨hb.1.le, by linarith [hb.2]⟩)) 2 := by
  set x := state b ⟨hb.1.le, by linarith [hb.2]⟩
  have hx (i : Fin 3) : x.weights (i, ()) =
    ![(1 - b) * (1 / 2 - 3 * b / 8), (1 - b) * (1 / 2 + 3 * b / 8), b] i := rfl
  have hrow (i : Fin 3) : (x.iConvexComb (model.strategy (i, ()))).weights 1 =
      ![(1 - b) / 2 + b, (1 - b) / 2, (1 - b) * (1 / 2 - 3 * b / 8) + b] i := by
    rw [weights_iConvexComb_apply, iConvexComb_eq_univ_sum, Fintype.sum_prod_type]
    simp only [Finset.univ_unique, Finset.sum_singleton, Fin.sum_univ_three]
    fin_cases i <;> simp [hx, model, table, weights_half] <;> ring
  have hmean : (model.mean x).weights 1 = 1 / 2 - b ^ 2 / 4 + 3 * b ^ 3 / 4 := by
    rw [mean, weights_iConvexComb_apply, iConvexComb_eq_univ_sum, Fintype.sum_prod_type]
    simp only [Finset.univ_unique, Finset.sum_singleton, Fin.sum_univ_three]
    simp [hx, hrow]
    ring
  have h := model.alleleShare_next x 2
  have hb₂ : alleleShare x 2 = b := by simp [alleleShare, hx]
  simp only [Finset.univ_unique, Finset.sum_singleton] at h
  have hpos : 0 < model.payoff x (model.mean x) := model.groupPayoff_pos _ _
  have hlt : model.payoff x (model.mean x) <
      model.payoff x (x.iConvexComb (model.strategy (2, ()))) := by
    change (matching fitness).groupPayoff _ _ < (matching fitness).groupPayoff _ _
    rw [groupPayoff_eq, groupPayoff_eq, hrow, hmean]
    have h₁ : 0 < b ^ 2 / 4 - 3 * b ^ 3 / 4 := by nlinarith [pow_pos hb.1 2, hb.2]
    have h₂ : 0 < b / 8 + 5 * b ^ 2 / 8 - 3 * b ^ 3 / 4 := by nlinarith [pow_pos hb.1 2, hb.1, hb.2]
    have := mul_pos h₁ h₂
    simp only [Matrix.cons_val]
    nlinarith
  rw [hb₂]
  refine lt_of_mul_lt_mul_right ?_ hpos.le
  rw [show (2, PUnit.unit) = ((2 : Fin 3), ()) from rfl] at h
  rw [h]
  exact mul_lt_mul_of_pos_left hlt hb.1

/-- **Mutants whose share grows.** Although `half` is evolutionarily stable, there are states as
close as we like to the start in which the share of the mutant gene grows. -/
theorem frequently_alleleShare_lt :
    ∃ᶠ x in 𝓝 start, alleleShare x 2 < alleleShare (model.next x) 2 := by
  refine (nhds_basis_weights start).frequently_iff.2 fun δ hδ => ?_
  let b := min (δ / 2) (1 / 4)
  have hb : b ∈ Ioo (0 : ℝ) (1 / 3) :=
    ⟨lt_min (by linarith) (by norm_num), (min_le_right _ _).trans_lt (by norm_num)⟩
  have hbδ : b < δ := (min_le_left _ _).trans_lt (by linarith)
  refine ⟨state b ⟨hb.1.le, by linarith [hb.2]⟩, ?_, lt_alleleShare_next hb⟩
  rintro ⟨i, -⟩
  rw [weights_start]
  change |![(1 - b) * (1 / 2 - 3 * b / 8), (1 - b) * (1 / 2 + 3 * b / 8), b] i - _| < δ
  have h₁ := hb.1
  have h₂ := hb.2
  rw [abs_lt]
  fin_cases i <;> simp <;> constructor <;> nlinarith

end

end GameTheoryLib.Examples.DriftAway
