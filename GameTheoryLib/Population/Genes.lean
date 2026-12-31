module

public import GameTheoryLib.Population.Stability

import GameTheoryLib.MathlibExtras.SimplexTopology
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Strategies that depend on genes

Each agent has two chromosomes. On each chromosome, there is one gene at the place `A` and one at
the place `B`. A *chromosome* is a pair `(i, j)` of the variants of the two genes. The two
chromosomes of an agent determine its mixed strategy. The agents play a game, and the fitness of an
agent is its payoff against the mean strategy of the population. A child gets one chromosome from
each parent. With the probability `recombination`, this chromosome has the genes of both chromosomes
of the parent.

The variant `n` of the first gene is a *mutant*. At the start, almost nobody has it. A state is
stable if the mean strategy stays close to its old value and converges to it.

* The share of a gene grows with the mean fitness of the agents who have it
  (`alleleShare_next`).
* If all mutants use the same strategy and a state is stable, then this strategy earns at most the
  mean payoff (`IsStableAt.groupPayoff_le`).
* Let all agents without the mutant use `p`. Then `p` is evolutionarily stable if and only if the
  state is stable for all mutants for which only the number of mutant genes matters
  (`resistsMutants_iff_forall_isStableAt`).

Reference: Hammerstein & Selten, *Game Theory and Evolutionary Biology*, Handbook of Game Theory 2
(1994), ch. 28, §5.3, equations (23)–(25) and Results 14 and 15. Result 16
is false, see `GameTheoryLib.Examples.Population.DriftAway`.
-/

namespace GameTheoryLib

public section

open Convexity Filter MathlibExtras PopulationGame Set
open scoped Topology

/-- Two chromosomes determine the strategy of an agent. The variants of the first gene are in `I`,
and those of the second gene are in `J`.

Reference: Hammerstein & Selten, *Game Theory and Evolutionary Biology* (1994), equations (23) and
(24). There, the fitness is a constant plus the payoff. -/
structure GeneModel (I J A : Type*) where
  /-- The fitness of an action against another action. -/
  fitness : A → A → ℝ
  fitness_pos : ∀ a b, 0 < fitness a b
  /-- The mixed strategy of an agent with these two chromosomes. -/
  strategy : I × J → I × J → StdSimplex ℝ A
  /-- The order of the chromosomes does not matter. -/
  strategy_comm : ∀ g h, strategy g h = strategy h g
  /-- It does not matter which genes are on the same chromosome. -/
  strategy_swap : ∀ i j k l, strategy (i, j) (k, l) = strategy (i, l) (k, j)
  /-- The probability that a child gets the two genes from different chromosomes of a parent. -/
  recombination : ℝ
  recombination_mem : recombination ∈ Icc (0 : ℝ) (1 / 2)

namespace GeneModel

variable {I J A : Type*} (M : GeneModel I J A) (x : StdSimplex ℝ (I × J))

/-- The mean strategy of the population if `x` contains the shares of the chromosomes.

Reference: Hammerstein & Selten, *Game Theory and Evolutionary Biology* (1994), equation (25). -/
@[expose] noncomputable def mean : StdSimplex ℝ A :=
  x.iConvexComb fun g => x.iConvexComb (M.strategy g)

/-- The mean payoff of a strategy in the population. -/
@[expose] noncomputable def payoff (q : StdSimplex ℝ A) : ℝ :=
  (matching M.fitness).groupPayoff q (M.mean x)

/-- A mean strategy earns the mean payoff. -/
private theorem payoff_iConvexComb {K : Type*} (y : StdSimplex ℝ K) (r : K → StdSimplex ℝ A) :
    M.payoff x (y.iConvexComb r) = y.iConvexComb fun k => M.payoff x (r k) :=
  (iConvexComb_assoc y r _).symm

/-- All strategies have a positive fitness. -/
theorem groupPayoff_pos [Finite A] (r q : StdSimplex ℝ A) :
    0 < (matching M.fitness).groupPayoff r q := by
  obtain ⟨a₀⟩ := r.nonempty
  obtain ⟨⟨a, b⟩, hab⟩ := @Finite.exists_min (A × A) ℝ _ ⟨(a₀, a₀)⟩ _ fun z => M.fitness z.1 z.2
  refine (M.fitness_pos a b).trans_le ?_
  rw [← iConvexComb_const r (M.fitness a b)]
  refine iConvexComb_mono fun c _ => ?_
  rw [← iConvexComb_const q (M.fitness a b)]
  exact iConvexComb_mono fun d _ => hab (c, d)

variable [Fintype I] [Fintype J]

/-- The share of a variant of the first gene. -/
@[expose] noncomputable def alleleShare (x : StdSimplex ℝ (I × J)) (i : I) : ℝ :=
  ∑ j, x.weights (i, j)

/-- The number of chromosomes `(i, j)` in the next generation, before we divide by the size of the
population. -/
@[expose] noncomputable def offspring (g : I × J) : ℝ :=
  M.recombination * ∑ h : I × J, x.weights (g.1, h.2) * x.weights (h.1, g.2) *
      M.payoff x (M.strategy (g.1, h.2) (h.1, g.2)) +
    (1 - M.recombination) * ∑ h : I × J, x.weights g * x.weights h *
      M.payoff x (M.strategy g h)

/-- The genes at the second place do not matter for the number of the genes at the first place. -/
theorem sum_offspring (i : I) : ∑ j, M.offspring x (i, j) =
    ∑ j, x.weights (i, j) * M.payoff x (x.iConvexComb (M.strategy (i, j))) := by
  have h₁ : ∑ j, ∑ h : I × J, x.weights (i, h.2) * x.weights (h.1, j) *
      M.payoff x (M.strategy (i, h.2) (h.1, j)) =
      ∑ j, ∑ h : I × J, x.weights (i, j) * x.weights h * M.payoff x (M.strategy (i, j) h) := by
    simp only [Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_comm
  simp only [offspring, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [h₁, ← add_mul, add_sub_cancel, one_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [payoff_iConvexComb, iConvexComb_eq_univ_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun h _ => mul_assoc _ _ _

/-- The size of the next generation is the mean fitness. -/
theorem sum_offspring_univ : ∑ g, M.offspring x g = M.payoff x (M.mean x) := by
  rw [Fintype.sum_prod_type]
  simp only [sum_offspring]
  rw [← Fintype.sum_prod_type' fun i j =>
    x.weights (i, j) * M.payoff x (x.iConvexComb (M.strategy (i, j)))]
  conv_rhs => rw [mean, payoff_iConvexComb, iConvexComb_eq_univ_sum]

variable [Finite A]

theorem offspring_nonneg (g : I × J) : 0 ≤ M.offspring x g := by
  have h (r : StdSimplex ℝ A) : 0 ≤ M.payoff x r := (M.groupPayoff_pos _ _).le
  have hr := M.recombination_mem
  have hr' : M.recombination ≤ 1 := hr.2.trans (by norm_num)
  refine add_nonneg (mul_nonneg hr.1 ?_) (mul_nonneg (sub_nonneg.2 hr') ?_) <;>
    exact Finset.sum_nonneg fun k _ =>
      mul_nonneg (mul_nonneg (x.weights_nonneg _) (x.weights_nonneg _)) (h _)

/-- The shares of the chromosomes in the next generation.

Reference: Hammerstein & Selten, *Game Theory and Evolutionary Biology* (1994), equation (23). -/
@[expose] noncomputable def next (M : GeneModel I J A) (x : StdSimplex ℝ (I × J)) :
    StdSimplex ℝ (I × J) where
  weights := Finsupp.equivFunOnFinite.symm fun g => M.offspring x g / M.payoff x (M.mean x)
  nonneg g := div_nonneg (M.offspring_nonneg x g) (M.groupPayoff_pos _ _).le
  total := by
    rw [Finsupp.sum_fintype _ _ fun _ => rfl]
    change ∑ g, M.offspring x g / M.payoff x (M.mean x) = 1
    rw [← Finset.sum_div, sum_offspring_univ]
    exact div_self (M.groupPayoff_pos _ _).ne'

/-- **The share of a gene.** It grows with the mean fitness of the agents who have it. -/
theorem alleleShare_next (i : I) : alleleShare (M.next x) i * M.payoff x (M.mean x) =
    ∑ j, x.weights (i, j) * M.payoff x (x.iConvexComb (M.strategy (i, j))) := by
  have h : 0 < M.payoff x (M.mean x) := M.groupPayoff_pos _ _
  change (∑ j, M.offspring x (i, j) / M.payoff x (M.mean x)) * _ = _
  rw [← Finset.sum_div, div_mul_cancel₀ _ h.ne', sum_offspring]

/-- The shares of the chromosomes after some generations. -/
@[expose] noncomputable def path (M : GeneModel I J A) (x : StdSimplex ℝ (I × J)) (t : ℕ) :
    StdSimplex ℝ (I × J) :=
  M.next^[t] x

theorem path_succ (t : ℕ) : M.path x (t + 1) = M.next (M.path x t) :=
  Function.iterate_succ_apply' _ _ _

/-- If the start is close to `y`, then the mean strategy stays close to the mean strategy of `y` and
converges to it.

Reference: Hammerstein & Selten, *Game Theory and Evolutionary Biology* (1994), Definition 5. A
state without mutants is externally stable if this holds for all strategies of the mutants. -/
@[expose] def IsStableAt (y : StdSimplex ℝ (I × J)) : Prop :=
  ∀ V ∈ 𝓝 (M.mean y), ∀ᶠ x in 𝓝 y,
    (∀ t, M.mean (M.path x t) ∈ V) ∧ Tendsto (fun t => M.mean (M.path x t)) atTop (𝓝 (M.mean y))

/-! ## The share of the mutants -/

omit [Fintype I] [Finite A] in
theorem alleleShare_nonneg (i : I) : 0 ≤ alleleShare x i :=
  Finset.sum_nonneg fun _ _ => x.weights_nonneg _

omit [Finite A] in
theorem sum_alleleShare : ∑ i, alleleShare x i = 1 := by
  simp only [alleleShare]
  rw [← Fintype.sum_prod_type' fun i j => x.weights (i, j)]
  exact StdSimplex.total_of_fintype x

omit [Fintype I] [Finite A] in
theorem alleleShare_le_one [Finite I] (i : I) : alleleShare x i ≤ 1 :=
  have := Fintype.ofFinite I
  (Finset.single_le_sum (fun i _ => alleleShare_nonneg x i) (Finset.mem_univ i)).trans_eq
    (sum_alleleShare x)

omit [Fintype I] [Finite A] in
theorem continuous_alleleShare [Finite I] (i : I) :
    Continuous fun x : StdSimplex ℝ (I × J) => alleleShare x i :=
  continuous_finsetSum _ fun j _ => StdSimplex.continuous_weights_apply ℝ (i, j)

omit [Fintype I] [Finite A] in
/-- Close to each state, there are states with mutants. -/
theorem frequently_alleleShare_pos [Finite I] (y : StdSimplex ℝ (I × J)) (n : I) :
    ∃ᶠ x in 𝓝 y, 0 < alleleShare x n := by
  obtain ⟨⟨-, j⟩⟩ := y.nonempty
  refine (tendsto_mix y (.single (n, j))).frequently (Eventually.frequently ?_)
  filter_upwards [Ioo_mem_nhdsGT one_pos] with ε hε
  refine hε.1.trans_le ?_
  refine le_trans ?_ (Finset.single_le_sum (f := fun k => (mix y (.single (n, j)) ε).weights (n, k))
    (fun k _ => StdSimplex.weights_nonneg _) (Finset.mem_univ j))
  rw [weights_mix _ _ (Ioo_subset_Icc_self hε)]
  have := mul_nonneg (sub_nonneg.2 hε.2.le) (y.weights_nonneg (n, j))
  simpa using this

/-- If all chromosomes with the variant `n` lead to the same mean strategy `β`, then the share of
`n` grows with the payoff of `β`. -/
theorem alleleShare_next_of_forall {i : I} {β : StdSimplex ℝ A}
    (h : ∀ j, x.iConvexComb (M.strategy (i, j)) = β) :
    alleleShare (M.next x) i * M.payoff x (M.mean x) = alleleShare x i * M.payoff x β := by
  rw [alleleShare_next, alleleShare, Finset.sum_mul]
  simp only [h]

/-- A bounded sequence cannot grow by a factor that converges to a number larger than one. -/
private theorem le_one_of_tendsto {b ρ : ℕ → ℝ} {l : ℝ} (h₀ : 0 < b 0) (h₁ : ∀ t, b t ≤ 1)
    (hρ : ∀ t, 0 < ρ t) (hstep : ∀ t, b (t + 1) = b t * ρ t) (hl : Tendsto ρ atTop (𝓝 l)) :
    l ≤ 1 := by
  by_contra! hlt
  have hpos (t : ℕ) : 0 < b t := by
    induction t with
    | zero => exact h₀
    | succ t ih =>
      rw [hstep]
      exact mul_pos ih (hρ t)
  obtain ⟨c, hc, hc'⟩ := exists_between hlt
  obtain ⟨T, hT⟩ := eventually_atTop.1 (hl.eventually_const_lt hc')
  have hgrow (k : ℕ) : c ^ k * b T ≤ b (T + k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [← add_assoc, hstep, pow_succ, mul_right_comm]
      exact mul_le_mul ih (hT _ (Nat.le_add_right _ _)).le (by linarith) (hpos _).le
  obtain ⟨k, hk⟩ := (((tendsto_pow_atTop_atTop_of_one_lt hc).atTop_mul_const (hpos T)).eventually
    (eventually_gt_atTop 1)).exists
  exact absurd (hk.trans_le ((hgrow k).trans (h₁ _))) (lt_irrefl _)

/-- **Stable states are equilibria.** Let all agents with a mutant gene use the strategy `s`. If a
state is stable, then `s` earns at most the mean payoff.

Reference: Hammerstein & Selten, *Game Theory and Evolutionary Biology* (1994), Result 14, for the
best pure strategy `s`. -/
theorem IsStableAt.groupPayoff_le {M : GeneModel I J A} {y : StdSimplex ℝ (I × J)}
    (hy : M.IsStableAt y) {n : I} {s : StdSimplex ℝ A} (hs : ∀ j h, M.strategy (n, j) h = s) :
    (matching M.fitness).groupPayoff s (M.mean y) ≤
      (matching M.fitness).groupPayoff (M.mean y) (M.mean y) := by
  obtain ⟨x, hx, -, hlim⟩ := ((frequently_alleleShare_pos y n).and_eventually
    (hy _ univ_mem)).exists
  have hcont := continuous_groupPayoff (continuous_payoff_matching M.fitness)
  have hrate := (((hcont.tendsto (s, M.mean y)).comp (tendsto_const_nhds.prodMk_nhds hlim)).div
    ((hcont.tendsto (M.mean y, M.mean y)).comp (hlim.prodMk_nhds hlim))
    (M.groupPayoff_pos _ _).ne')
  refine (div_le_one (M.groupPayoff_pos _ _)).1 (le_one_of_tendsto
    (b := fun t => alleleShare (M.path x t) n) hx (fun t => alleleShare_le_one _ _)
    (fun t => div_pos (M.groupPayoff_pos _ _) (M.groupPayoff_pos _ _)) (fun t => ?_) hrate)
  have h := M.alleleShare_next_of_forall (M.path x t) (i := n) (β := s) fun j => by
    rw [show M.strategy (n, j) = fun _ => s from funext (hs j), iConvexComb_const]
  dsimp only
  rw [path_succ]
  exact (eq_div_of_mul_eq (M.groupPayoff_pos _ _).ne' h).trans (mul_div_assoc _ _ _)

/-! ## Mutants for which only the number of mutant genes matters -/

/-- Agents without the mutant gene `n` use `p`. Agents with one mutant gene use `u`, and agents with
two mutant genes use `v`. The second gene does not matter. -/
@[expose] def twoClass [DecidableEq I] {w : A → A → ℝ} (hw : ∀ a b, 0 < w a b) {c : ℝ}
    (hc : c ∈ Icc (0 : ℝ) (1 / 2)) (n : I) (p u v : StdSimplex ℝ A) : GeneModel I J A where
  fitness := w
  fitness_pos := hw
  strategy g h := if g.1 = n then (if h.1 = n then v else u) else if h.1 = n then u else p
  strategy_comm g h := by split_ifs <;> rfl
  strategy_swap _ _ _ _ := rfl
  recombination := c
  recombination_mem := hc

/-- The mean strategy of a population in which the share of the mutant genes is `b`. -/
private noncomputable def blend (p u v : StdSimplex ℝ A) (b : ℝ) : StdSimplex ℝ A :=
  mix (mix p u b) (mix u v b) b

omit [Fintype I] [Finite A] in
private theorem share_mem [Finite I] (x : StdSimplex ℝ (I × J)) (n : I) :
    alleleShare x n ∈ Icc (0 : ℝ) 1 :=
  ⟨alleleShare_nonneg x n, alleleShare_le_one x n⟩

omit [Fintype I] [Finite A] in
private theorem iConvexComb_class [Finite I] [DecidableEq I] (n : I)
    (z₀ z₁ : StdSimplex ℝ A) :
    (x.iConvexComb fun g => if g.1 = n then z₁ else z₀) = mix z₀ z₁ (alleleShare x n) := by
  have := Fintype.ofFinite I
  refine StdSimplex.weights_inj.mp (Finsupp.ext fun a => ?_)
  rw [weights_mix _ _ (share_mem x n), weights_iConvexComb_apply, iConvexComb_eq_univ_sum]
  have h₁ (g : I × J) : x.weights g * (if g.1 = n then z₁ else z₀).weights a =
      x.weights g * z₀.weights a +
        if g.1 = n then x.weights g * (z₁.weights a - z₀.weights a) else 0 := by
    split_ifs <;> ring
  have h₂ : ∑ g : I × J, (if g.1 = n then x.weights g * (z₁.weights a - z₀.weights a) else 0) =
      alleleShare x n * (z₁.weights a - z₀.weights a) := by
    rw [Fintype.sum_prod_type, Finset.sum_eq_single n (fun i _ hi => by simp [hi]) (by simp),
      alleleShare, Finset.sum_mul]
    simp
  simp only [h₁]
  rw [Finset.sum_add_distrib, h₂, ← Finset.sum_mul, StdSimplex.total_of_fintype, one_mul]
  ring

section TwoClass

variable [DecidableEq I] {w : A → A → ℝ} {hw : ∀ a b, 0 < w a b} {c : ℝ}
  {hc : c ∈ Icc (0 : ℝ) (1 / 2)} {n : I} {p u v : StdSimplex ℝ A}

omit [Fintype I] [Finite A] in
private theorem mean_twoClass [Finite I] :
    (twoClass (J := J) hw hc n p u v).mean x = blend p u v (alleleShare x n) := by
  have h (g : I × J) : x.iConvexComb ((twoClass (J := J) hw hc n p u v).strategy g) =
      if g.1 = n then mix u v (alleleShare x n) else mix p u (alleleShare x n) := by
    split_ifs with hg
    · rw [← iConvexComb_class]
      simp [twoClass, hg]
    · rw [← iConvexComb_class]
      simp [twoClass, hg]
  simp only [mean, h]
  exact iConvexComb_class x n _ _

/-- The advantage of the old genes if the share of the mutants is `b`. -/
private noncomputable def gap (w : A → A → ℝ) (p u v : StdSimplex ℝ A) (b : ℝ) : ℝ :=
  (matching w).groupPayoff (mix p u b) (blend p u v b) -
    (matching w).groupPayoff (mix u v b) (blend p u v b)

omit [Fintype I] [Fintype J] [Finite A] [DecidableEq I] in
/-- Reference: Hammerstein & Selten, *Game Theory and Evolutionary Biology* (1994), equation
(38). -/
private theorem gap_eq {b : ℝ} (hb : b ∈ Icc (0 : ℝ) 1) : gap w p u v b =
    (1 - b) ^ 3 * ((matching w).groupPayoff p p - (matching w).groupPayoff u p) +
    (1 - b) ^ 2 * b * (2 * ((matching w).groupPayoff p u - (matching w).groupPayoff u u) +
      ((matching w).groupPayoff u p - (matching w).groupPayoff v p)) +
    (1 - b) * b ^ 2 * (2 * ((matching w).groupPayoff u u - (matching w).groupPayoff v u) +
      ((matching w).groupPayoff p v - (matching w).groupPayoff u v)) +
    b ^ 3 * ((matching w).groupPayoff u v - (matching w).groupPayoff v v) := by
  have hleft (r s z : StdSimplex ℝ A) : (matching w).groupPayoff (mix r s b) z =
      (1 - b) * (matching w).groupPayoff r z + b * (matching w).groupPayoff s z :=
    iConvexComb_mix r s hb _
  simp only [gap, blend, hleft, groupPayoff_matching_mix _ hb]
  ring

/-- The share of the mutant genes falls if and only if the old genes have an advantage. -/
private theorem share_next : (alleleShare x n -
    alleleShare ((twoClass (J := J) hw hc n p u v).next x) n) *
      (matching w).groupPayoff (blend p u v (alleleShare x n)) (blend p u v (alleleShare x n)) =
    alleleShare x n * (1 - alleleShare x n) * gap w p u v (alleleShare x n) := by
  have h := (twoClass (J := J) hw hc n p u v).alleleShare_next_of_forall x (i := n)
    (β := mix u v (alleleShare x n)) fun j => by
      rw [← iConvexComb_class]
      simp [twoClass]
  simp only [payoff, mean_twoClass] at h
  have hq : (matching w).groupPayoff (blend p u v (alleleShare x n))
      (blend p u v (alleleShare x n)) =
      (1 - alleleShare x n) * (matching w).groupPayoff (mix p u (alleleShare x n))
        (blend p u v (alleleShare x n)) +
      alleleShare x n * (matching w).groupPayoff (mix u v (alleleShare x n))
        (blend p u v (alleleShare x n)) :=
    iConvexComb_mix _ _ (share_mem x n) _
  change _ * (matching w).groupPayoff _ _ = _ * (matching w).groupPayoff _ _ at h
  rw [sub_mul, h, gap]
  linear_combination alleleShare x n * hq

omit [Fintype I] [Fintype J] [DecidableEq I] in
private theorem tendsto_blend : Tendsto (blend p u v) (𝓝[Icc 0 1] 0) (𝓝 p) := by
  refine (nhds_basis_weights p).tendsto_right_iff.2 fun δ hδ => eventually_all.2 fun a => ?_
  have h : Tendsto (fun b : ℝ => |(1 - b) * ((1 - b) * p.weights a + b * u.weights a) +
      b * ((1 - b) * u.weights a + b * v.weights a) - p.weights a|) (𝓝[Icc 0 1] 0) (𝓝 0) := by
    refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
    exact Continuous.tendsto' (by fun_prop) _ _ (by simp)
  filter_upwards [h.eventually_lt_const hδ, self_mem_nhdsWithin] with b hb hb'
  rwa [blend, weights_mix _ _ hb', weights_mix _ _ hb', weights_mix _ _ hb']

omit [Fintype I] [Fintype J] [Finite A] [DecidableEq I] in
/-- If `p` is evolutionarily stable, then the old genes have an advantage as long as there are few
mutants. -/
private theorem exists_gap_pos (hp : (matching w).ResistsMutants p) (huv : ¬ (u = p ∧ v = p)) :
    ∃ b₀ > 0, b₀ ≤ 1 ∧ ∀ b ∈ Ioo 0 b₀, 0 < gap w p u v b := by
  obtain ⟨hnash, hbest⟩ := resistsMutants_matching_iff.1 hp
  have key {G : ℝ → ℝ} (hG : Continuous G) (h₀ : 0 < G 0) :
      ∃ b₀ > (0 : ℝ), b₀ ≤ 1 ∧ ∀ b ∈ Ioo 0 b₀, 0 < G b := by
    obtain ⟨d, hd, h⟩ := Metric.eventually_nhds_iff.1 (hG.continuousAt.eventually_const_lt h₀)
    refine ⟨min d 1, lt_min hd one_pos, min_le_right _ _, fun b hb => h ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos hb.1]
    exact hb.2.trans_le (min_le_left _ _)
  have h₀ {k₀ : ℝ} (k₁ k₂ k₃ : ℝ) (hk : 0 < k₀) : ∃ b₀ > (0 : ℝ), b₀ ≤ 1 ∧ ∀ b ∈ Ioo 0 b₀,
      0 < (1 - b) ^ 3 * k₀ + (1 - b) ^ 2 * b * k₁ + (1 - b) * b ^ 2 * k₂ + b ^ 3 * k₃ :=
    key (by fun_prop) (by simpa using hk)
  have h₁ {k₁ : ℝ} (k₂ k₃ : ℝ) (hk : 0 < k₁) : ∃ b₀ > (0 : ℝ), b₀ ≤ 1 ∧ ∀ b ∈ Ioo 0 b₀,
      0 < (1 - b) ^ 3 * 0 + (1 - b) ^ 2 * b * k₁ + (1 - b) * b ^ 2 * k₂ + b ^ 3 * k₃ := by
    obtain ⟨b₀, hb₀, hb₁, h⟩ := key
      (G := fun b => (1 - b) ^ 2 * k₁ + (1 - b) * b * k₂ + b ^ 2 * k₃) (by fun_prop)
      (by simpa using hk)
    refine ⟨b₀, hb₀, hb₁, fun b hb => ?_⟩
    have := mul_pos hb.1 (h b hb)
    linarith
  suffices h : ∃ b₀ > (0 : ℝ), b₀ ≤ 1 ∧ ∀ b ∈ Ioo 0 b₀,
      0 < (1 - b) ^ 3 * ((matching w).groupPayoff p p - (matching w).groupPayoff u p) +
        (1 - b) ^ 2 * b * (2 * ((matching w).groupPayoff p u - (matching w).groupPayoff u u) +
          ((matching w).groupPayoff u p - (matching w).groupPayoff v p)) +
        (1 - b) * b ^ 2 * (2 * ((matching w).groupPayoff u u - (matching w).groupPayoff v u) +
          ((matching w).groupPayoff p v - (matching w).groupPayoff u v)) +
        b ^ 3 * ((matching w).groupPayoff u v - (matching w).groupPayoff v v) by
    obtain ⟨b₀, hb₀, hb₁, h⟩ := h
    refine ⟨b₀, hb₀, hb₁, fun b hb => ?_⟩
    rw [gap_eq ⟨hb.1.le, hb.2.le.trans hb₁⟩]
    exact h b hb
  rcases (hnash u).lt_or_eq with hu | hu
  · exact h₀ _ _ _ (sub_pos.2 hu)
  rw [hu, sub_self]
  by_cases hup : u = p
  · subst hup
    have hvu : v ≠ u := fun h => huv ⟨rfl, h⟩
    rcases (hnash v).lt_or_eq with hv | hv
    · exact h₁ _ _ (by linarith)
    · refine ⟨1, one_pos, le_rfl, fun b hb => ?_⟩
      rw [hv]
      have := mul_pos (pow_pos hb.1 3) (sub_pos.2 (hbest v hvu hv))
      linarith
  · exact h₁ _ _ (by linarith [hbest u hup hu, hnash v])

/-- If the old genes have an advantage, then the mutants disappear. -/
private theorem tendsto_share {b₀ : ℝ} (hb₁ : b₀ ≤ 1) (hgap : ∀ b ∈ Ioo 0 b₀, 0 < gap w p u v b)
    (hx : alleleShare x n < b₀) :
    (∀ t, alleleShare ((twoClass (J := J) hw hc n p u v).path x t) n ≤ alleleShare x n) ∧
      Tendsto (fun t => alleleShare ((twoClass (J := J) hw hc n p u v).path x t) n) atTop
        (𝓝 0) := by
  set M := twoClass (J := J) hw hc n p u v
  set b : ℕ → ℝ := fun t => alleleShare (M.path x t) n
  have hb (t : ℕ) : 0 ≤ b t := alleleShare_nonneg _ _
  have hfit (q : StdSimplex ℝ A) : 0 < (matching w).groupPayoff q q := M.groupPayoff_pos q q
  have hstep (t : ℕ) : (b t - b (t + 1)) *
      (matching w).groupPayoff (blend p u v (b t)) (blend p u v (b t)) =
        b t * (1 - b t) * gap w p u v (b t) := by
    have h := share_next (hw := hw) (hc := hc) (u := u) (v := v) (p := p) (n := n) (M.path x t)
    simp only [b, path_succ]
    exact h
  have hfall {t : ℕ} (ht : b t < b₀) : b (t + 1) ≤ b t := by
    rcases (hb t).eq_or_lt with h | h
    · have h₁ := hstep t
      rw [← h, zero_mul, zero_mul, mul_eq_zero, or_iff_left (hfit _).ne'] at h₁
      linarith
    · have h₁ : 0 ≤ (b t - b (t + 1)) * _ := (hstep t).symm ▸
        (mul_nonneg (mul_nonneg h.le (sub_nonneg.2 (ht.le.trans hb₁))) (hgap _ ⟨h, ht⟩).le)
      exact sub_nonneg.1 (nonneg_of_mul_nonneg_left h₁ (hfit _))
  have hle (t : ℕ) : b t ≤ alleleShare x n := by
    induction t with
    | zero => exact le_rfl
    | succ t ih => exact (hfall (ih.trans_lt hx)).trans ih
  have hanti : Antitone b := antitone_nat_of_succ_le fun t => hfall ((hle t).trans_lt hx)
  refine ⟨hle, ?_⟩
  obtain ⟨l, hl⟩ : ∃ l, Tendsto b atTop (𝓝 l) :=
    ⟨_, tendsto_atTop_ciInf hanti ⟨0, forall_mem_range.2 hb⟩⟩
  have hl₀ : 0 ≤ l := ge_of_tendsto' hl hb
  have hl₁ : l < b₀ := (le_of_tendsto' hl hle).trans_lt hx
  rcases hl₀.eq_or_lt with h | h
  · rwa [h]
  -- If the limit is positive, then the share falls by at least a constant.
  obtain ⟨C, hC⟩ : ∃ C, ∀ q, (matching w).groupPayoff q q ≤ C := by
    obtain ⟨C, hC⟩ := (finite_range fun z : A × A => w z.1 z.2).bddAbove
    refine ⟨C, fun q => ?_⟩
    rw [← iConvexComb_const q C]
    refine iConvexComb_mono fun a _ => ?_
    rw [← iConvexComb_const q C]
    exact iConvexComb_mono fun a' _ => hC ⟨(a, a'), rfl⟩
  have hgapc : ContinuousOn (gap w p u v) (Icc 0 1) := by
    refine ContinuousOn.congr ?_ fun b hb => gap_eq hb
    fun_prop
  have hmem (t : ℕ) : b t ∈ Icc (0 : ℝ) 1 := share_mem _ _
  have h₁ : Tendsto (fun t => b t * (1 - b t) * gap w p u v (b t)) atTop
      (𝓝 (l * (1 - l) * gap w p u v l)) := by
    refine (hl.mul (tendsto_const_nhds.sub hl)).mul ?_
    exact (hgapc l ⟨hl₀, hl₁.le.trans hb₁⟩).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨hl, Eventually.of_forall hmem⟩)
  have h₂ : Tendsto (fun t => (b t - b (t + 1)) * C) atTop (𝓝 ((l - l) * C)) :=
    (hl.sub (hl.comp (tendsto_add_atTop_nat 1))).mul_const C
  have h₃ : l * (1 - l) * gap w p u v l ≤ (l - l) * C := by
    refine le_of_tendsto_of_tendsto' h₁ h₂ fun t => ?_
    rw [← hstep]
    exact mul_le_mul_of_nonneg_left (hC _) (sub_nonneg.2 (hanti (Nat.le_succ t)))
  have h₄ := mul_pos (mul_pos h (sub_pos.2 (hl₁.trans_le hb₁))) (hgap l ⟨h, hl₁⟩)
  rw [sub_self, zero_mul] at h₃
  exact absurd h₄ h₃.not_gt

/-- **Evolutionary stability and genes.** At the start, there are no mutants, and all agents use
`p`. Then `p` resists all mutants of the game if and only if the state is stable for all genes with
the following property: agents with one mutant gene use the same strategy `u`, and agents with two
mutant genes use the same strategy `v`.

Reference: Hammerstein & Selten, *Game Theory and Evolutionary Biology* (1994), Result 15. There,
the strategies of the mutants can also depend on the other genes. -/
theorem resistsMutants_iff_forall_isStableAt (hw : ∀ a b, 0 < w a b)
    (hc : c ∈ Icc (0 : ℝ) (1 / 2)) {y : StdSimplex ℝ (I × J)} (hy : alleleShare y n = 0) :
    (matching w).ResistsMutants p ↔ ∀ u v, (twoClass (J := J) hw hc n p u v).IsStableAt y := by
  have hmean (u v : StdSimplex ℝ A) : (twoClass (J := J) hw hc n p u v).mean y = p := by
    rw [mean_twoClass, hy]
    simp [blend]
  constructor
  · intro hp u v V hV
    rw [hmean] at hV ⊢
    by_cases huv : u = p ∧ v = p
    · obtain ⟨rfl, rfl⟩ := huv
      have h (x : StdSimplex ℝ (I × J)) : (twoClass (J := J) hw hc n v v v).mean x = v := by
        have h₁ (g : I × J) : (twoClass (J := J) hw hc n v v v).strategy g = fun _ => v := by
          funext h
          simp [twoClass]
        simp only [mean, h₁, iConvexComb_const]
      simp only [h]
      exact Eventually.of_forall fun x => ⟨fun _ => mem_of_mem_nhds hV, tendsto_const_nhds⟩
    obtain ⟨b₀, hb₀, hb₁, hgap⟩ := exists_gap_pos hp huv
    obtain ⟨d, hd, hV⟩ := Metric.mem_nhdsWithin_iff.1 (tendsto_blend (p := p) (u := u) (v := v) hV)
    filter_upwards [(continuous_alleleShare n).continuousAt.eventually_lt_const
      (hy.trans_lt (lt_min hb₀ hd))] with x hx
    obtain ⟨hle, hlim⟩ := tendsto_share (hw := hw) (hc := hc) x hb₁ hgap
      (hx.trans_le (min_le_left _ _))
    simp only [mean_twoClass]
    refine ⟨fun t => hV ⟨?_, share_mem _ _⟩, tendsto_blend.comp
      (tendsto_nhdsWithin_iff.2 ⟨hlim, Eventually.of_forall fun _ => share_mem _ _⟩)⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg (alleleShare_nonneg _ _)]
    exact (hle t).trans_lt (hx.trans_le (min_le_right _ _))
  · intro h
    refine resistsMutants_matching_iff.2 ⟨fun s => ?_, fun v hv heq => ?_⟩
    · have h₁ := (h s s).groupPayoff_le (n := n) (s := s) fun j g => by simp [twoClass]
      rwa [hmean] at h₁
    by_contra! hlt
    -- Only agents with two mutant genes use another strategy.
    obtain ⟨x, hx, -, hlim⟩ := ((frequently_alleleShare_pos y n).and_eventually
      (h p v _ univ_mem)).exists
    rw [hmean] at hlim
    set M := twoClass (J := J) hw hc n p p v
    have hge (t : ℕ) : alleleShare x n ≤ alleleShare (M.path x t) n := by
      induction t with
      | zero => exact le_rfl
      | succ t ih =>
        refine ih.trans ?_
        have h₁ := share_next (hw := hw) (hc := hc) (u := p) (v := v) (p := p) (n := n) (M.path x t)
        have h₂ := share_mem (M.path x t) n
        have h₃ : gap w p p v (alleleShare (M.path x t) n) ≤ 0 := by
          rw [gap_eq h₂, heq]
          have := mul_nonneg (pow_nonneg h₂.1 3) (sub_nonneg.2 hlt)
          linarith
        rw [path_succ]
        by_contra! h₄
        have h₅ := mul_pos (sub_pos.2 h₄) (M.groupPayoff_pos
          (blend p p v (alleleShare (M.path x t) n)) (blend p p v (alleleShare (M.path x t) n)))
        exact absurd (h₁.symm.trans_gt h₅)
          (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg h₂.1 (sub_nonneg.2 h₂.2)) h₃).not_gt
    obtain ⟨a, ha⟩ : ∃ a, v.weights a ≠ p.weights a := by
      by_contra! h'
      exact hv (StdSimplex.weights_inj.mp (Finsupp.ext h'))
    have h₁ : Tendsto (fun t => |(M.mean (M.path x t)).weights a - p.weights a|) atTop (𝓝 0) := by
      have h₂ := ((StdSimplex.continuous_weights_apply ℝ a).tendsto p).comp hlim
      simpa using (h₂.sub_const (p.weights a)).abs
    have h₂ : alleleShare x n ^ 2 * |v.weights a - p.weights a| ≤ 0 := by
      refine ge_of_tendsto' h₁ fun t => ?_
      have h₃ := share_mem (M.path x t) n
      rw [mean_twoClass, blend, weights_mix _ _ h₃, weights_mix _ _ h₃, weights_mix _ _ h₃]
      have h₄ := hge t
      generalize alleleShare (M.path x t) n = b at h₄
      have h₅ : (1 - b) * ((1 - b) * p.weights a + b * p.weights a) +
          b * ((1 - b) * p.weights a + b * v.weights a) - p.weights a =
          b ^ 2 * (v.weights a - p.weights a) := by ring
      rw [h₅, abs_mul, abs_of_nonneg (sq_nonneg b)]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (alleleShare_nonneg x n) h₄ 2)
        (abs_nonneg _)
    exact absurd (mul_pos (pow_pos hx 2) (abs_pos.2 (sub_ne_zero.2 ha))) h₂.not_gt

end TwoClass

end GeneModel

end

end GameTheoryLib
