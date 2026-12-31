module

public import GameTheoryLib.NormalForm.Dominance
public import GameTheoryLib.NormalForm.MixedStrategy

import GameTheoryLib.NormalForm.Existence
import GameTheoryLib.NormalForm.ZeroSum.Minimax
import Mathlib.Data.Fintype.Pi
import Mathlib.Order.FixedPoints
import Mathlib.Tactic.Linarith

/-!
# Rationalizable strategies

A rational player only uses best replies to some belief about the other players. If this is common
knowledge, the beliefs only give weight to strategies that are themselves best replies to some
belief, and so on. The strategies that remain are called rationalizable.

If the strategies of the others can be correlated in a belief, then these are exactly the
strategies that survive the iterated elimination of strategies that are strictly dominated by a
mixed strategy. The proof is by the minimax theorem. With two players nothing can be correlated.
With independent beliefs and more players, only one inclusion remains.
-/

universe u

namespace GameTheoryLib

open Convexity MathlibExtras Set

namespace StrategicGame

variable {N : Type*} [DecidableEq N]

private theorem of_weights_map_val_pos {X : Type*} {P : X → Prop} (r : StdSimplex ℝ {x // P x})
    {x : X} (hx : 0 < (r.map Subtype.val).weights x) : P x := by
  by_contra hP
  refine hx.ne' ?_
  rw [← iConvexComb_weights_single, iConvexComb_map]
  refine (congrArg _ (funext fun y => ?_)).trans (iConvexComb_const r 0)
  have : y.1 ≠ x := fun h => hP (h ▸ y.2)
  simp [this]

@[expose] public section

/-- The best replies of player `i` to independent beliefs that only give weight to strategies in
`D`. The belief of player `i` about their own strategy plays no role.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed., 2020), equation (5.130). -/
def independentBestReplies [Fintype N] (G : StrategicGame N ℝ) (D : ∀ i, Set (G.strategy i))
    (i : N) : Set (G.strategy i) :=
  {a | ∃ μ : G.mixedExtension.Profile, (∀ j b, 0 < (μ j).weights b → b ∈ D j) ∧
    ∀ b, G.expectedPayoff (deviate μ i (.single b)) i ≤
      G.expectedPayoff (deviate μ i (.single a)) i}

/-- The best replies of player `i` to beliefs that only give weight to profiles in `D`. Such a
belief can correlate the strategies of the other players.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed., 2020), Exercise 5.79. -/
def correlatedBestReplies (G : StrategicGame N ℝ) (D : ∀ i, Set (G.strategy i)) (i : N) :
    Set (G.strategy i) :=
  {a | ∃ q : StdSimplex ℝ G.Profile, (∀ σ, 0 < q.weights σ → ∀ j, σ j ∈ D j) ∧
    ∀ b, (q.iConvexComb fun σ => G.payoff (deviate σ i b) i) ≤
      q.iConvexComb fun σ => G.payoff (deviate σ i a) i}

/-- The largest sets of strategies such that each strategy is a best reply to an independent belief
on these sets.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed., 2020), Definition 5.52. -/
def rationalizable [Fintype N] (G : StrategicGame N ℝ) (i : N) : Set (G.strategy i) :=
  {a | ∃ D : ∀ i, Set (G.strategy i), (∀ j, D j ⊆ G.independentBestReplies D j) ∧ a ∈ D i}

/-- The largest sets of strategies such that each strategy is a best reply to a belief on these
sets, which can be correlated.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed., 2020), Exercise 5.79. -/
def correlatedRationalizable (G : StrategicGame N ℝ) (i : N) : Set (G.strategy i) :=
  {a | ∃ D : ∀ i, Set (G.strategy i), (∀ j, D j ⊆ G.correlatedBestReplies D j) ∧ a ∈ D i}

/-- In the game with the strategies in `D`, the strategies of player `i` for which no mixed
strategy is strictly better against all profiles.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed., 2020), Definition 5.55. -/
def mixedUndominated (G : StrategicGame N ℝ) (D : ∀ i, Set (G.strategy i)) (i : N) :
    Set (G.strategy i) :=
  {a ∈ D i | ¬ ∃ p : MixedStrategy (G.strategy i), (∀ b, 0 < p.weights b → b ∈ D i) ∧
    ∀ σ : G.Profile, (∀ j, σ j ∈ D j) →
      G.payoff (deviate σ i a) i < p.iConvexComb fun b => G.payoff (deviate σ i b) i}

/-- The strategies that remain after `n` rounds, if in each round all players discard the
strategies that are strictly dominated by a mixed strategy.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed., 2020), Section 5.8. -/
def mixedSurvivors (G : StrategicGame N ℝ) (n : ℕ) : ∀ i, Set (G.strategy i) :=
  G.mixedUndominated^[n] fun _ => univ

variable {G : StrategicGame N ℝ} {D E : ∀ i, Set (G.strategy i)} {i : N}

theorem independentBestReplies_mono [Fintype N] (h : ∀ i, D i ⊆ E i) (i : N) :
    G.independentBestReplies D i ⊆ G.independentBestReplies E i :=
  fun _ ⟨μ, hμ, hb⟩ => ⟨μ, fun j b hj => h j (hμ j b hj), hb⟩

theorem correlatedBestReplies_mono (h : ∀ i, D i ⊆ E i) (i : N) :
    G.correlatedBestReplies D i ⊆ G.correlatedBestReplies E i :=
  fun _ ⟨q, hq, hb⟩ => ⟨q, fun σ hσ j => h j (hq σ hσ j), hb⟩

/-- An independent belief is a special case of a belief. -/
theorem independentBestReplies_subset [Fintype N] (D : ∀ i, Set (G.strategy i)) (i : N) :
    G.independentBestReplies D i ⊆ G.correlatedBestReplies D i := by
  rintro a ⟨μ, hμ, hb⟩
  refine ⟨independentProduct μ, fun σ hσ j => hμ j _ ?_, fun b => ?_⟩
  · rw [independentProduct_weights] at hσ
    exact lt_of_le_of_ne ((μ j).weights_nonneg _) fun h =>
      hσ.ne' (Finset.prod_eq_zero (Finset.mem_univ j) h.symm)
  · rw [G.iConvexComb_independentProduct_deviate, G.iConvexComb_independentProduct_deviate]
    exact hb b

/-- The rationalizable strategies are exactly the best replies to independent beliefs on
rationalizable strategies.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed., 2020), Theorem 5.51. -/
theorem independentBestReplies_rationalizable [Fintype N] (i : N) :
    G.independentBestReplies G.rationalizable i = G.rationalizable i := by
  have h (j : N) : G.rationalizable j ⊆ G.independentBestReplies G.rationalizable j := by
    rintro a ⟨D, hD, ha⟩
    exact independentBestReplies_mono
      (fun k b (hb : b ∈ D k) => show ∃ D, _ from ⟨D, hD, hb⟩) j (hD j ha)
  exact subset_antisymm (fun a ha => ⟨_, independentBestReplies_mono h, ha⟩) (h i)

/-- The strategies that are rationalizable by correlated beliefs are exactly the best replies to
beliefs on such strategies. -/
theorem correlatedBestReplies_correlatedRationalizable (i : N) :
    G.correlatedBestReplies G.correlatedRationalizable i = G.correlatedRationalizable i := by
  have h (j : N) :
      G.correlatedRationalizable j ⊆ G.correlatedBestReplies G.correlatedRationalizable j := by
    rintro a ⟨D, hD, ha⟩
    exact correlatedBestReplies_mono
      (fun k b (hb : b ∈ D k) => show ∃ D, _ from ⟨D, hD, hb⟩) j (hD j ha)
  exact subset_antisymm (fun a ha => ⟨_, correlatedBestReplies_mono h, ha⟩) (h i)

theorem rationalizable_subset [Fintype N] (i : N) :
    G.rationalizable i ⊆ G.correlatedRationalizable i :=
  fun _ ⟨D, hD, ha⟩ => ⟨D, fun j => (hD j).trans (independentBestReplies_subset D j), ha⟩

/-- Every strategy that is used in a mixed equilibrium is rationalizable.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed., 2020), Corollary 5.53. -/
theorem IsNashEquilibrium.mem_rationalizable [Fintype N] {μ : G.mixedExtension.Profile}
    (h : G.mixedExtension.IsNashEquilibrium μ) {a : G.strategy i} (ha : 0 < (μ i).weights a) :
    a ∈ G.rationalizable i :=
  ⟨fun j => {b | 0 < (μ j).weights b}, fun j b hb => ⟨μ, fun _ _ h => h,
    (G.isNashEquilibrium_mixedExtension_iff μ).1 h j b
      (Finsupp.mem_support_iff.2 (ne_of_gt hb))⟩, ha⟩

/-- In a finite game every player has a rationalizable strategy.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed., 2020), Theorem 5.51. -/
theorem rationalizable_nonempty [Fintype N] [∀ i, Finite (G.strategy i)]
    [∀ i, Nonempty (G.strategy i)] (i : N) : (G.rationalizable i).Nonempty := by
  obtain ⟨μ, hμ⟩ := G.exists_isNashEquilibrium_mixedExtension
  obtain ⟨a, ha⟩ : ∃ a, 0 < (μ i).weights a := by
    by_contra! h
    have : (μ i).weights = 0 := Finsupp.ext fun a => le_antisymm (h a) ((μ i).weights_nonneg a)
    have h₁ := (μ i).total
    rw [this, Finsupp.sum_zero_index] at h₁
    exact zero_ne_one h₁
  exact ⟨a, hμ.mem_rationalizable ha⟩

/-- **A strategy is a best reply to some belief or strictly dominated.** Let all players have
finitely many strategies. If no mixed strategy on `D i` is strictly better than `a` against all
profiles in `D`, then for some belief on `D` no strategy in `D i` is better than `a`.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed., 2020), Theorem 5.59, for two players. -/
theorem exists_belief_of_mem_mixedUndominated [Finite N] [∀ i, Finite (G.strategy i)]
    (hD : ∀ j, (D j).Nonempty) {a : G.strategy i} (ha : a ∈ G.mixedUndominated D i) :
    ∃ q : StdSimplex ℝ G.Profile, (∀ σ, 0 < q.weights σ → ∀ j, σ j ∈ D j) ∧
      ∀ b ∈ D i, (q.iConvexComb fun σ => G.payoff (deviate σ i b) i) ≤
        q.iConvexComb fun σ => G.payoff (deviate σ i a) i := by
  classical
  -- The row player tries to be better than `a`.
  let M : ZeroSumGame (D i) {σ : G.Profile // ∀ j, σ j ∈ D j} ℝ :=
    ⟨fun b σ => G.payoff (deviate σ.1 i a) i - G.payoff (deviate σ.1 i b) i⟩
  have : Nonempty (D i) := (hD i).to_subtype
  have : Nonempty {σ : G.Profile // ∀ j, σ j ∈ D j} :=
    ⟨fun j => (hD j).choose, fun j => (hD j).choose_spec⟩
  obtain ⟨p, q, h⟩ := M.exists_mixed_saddlePoint
  refine ⟨q.map Subtype.val, fun σ hσ => of_weights_map_val_pos q hσ, fun b hb => ?_⟩
  by_contra! hlt
  refine ha.2 ⟨p.map Subtype.val, fun b hb => of_weights_map_val_pos p hb, fun σ hσ => ?_⟩
  have h₁ := h (.single ⟨b, hb⟩) (.single ⟨σ, hσ⟩)
  simp only [ZeroSumGame.mixedExtension_cost, ZeroSumGame.expectedCost, iConvexComb_single, M,
    iConvexComb_sub, iConvexComb_const] at h₁
  rw [iConvexComb_map, iConvexComb_map] at hlt
  rw [iConvexComb_map]
  linarith

private theorem iConvexComb_lt {X : Type*} (q : StdSimplex ℝ X) {f g : X → ℝ}
    (h : ∀ x, 0 < q.weights x → f x < g x) : q.iConvexComb f < q.iConvexComb g := by
  have hpos (x : X) (hx : x ∈ q.weights.support) : 0 < q.weights x :=
    lt_of_le_of_ne (q.weights_nonneg x) (Finsupp.mem_support_iff.1 hx).symm
  simp only [iConvexComb_eq_sum, Finsupp.sum, smul_eq_mul]
  refine Finset.sum_lt_sum_of_nonempty ?_ fun x hx => mul_lt_mul_of_pos_left (h x (hpos x hx))
    (hpos x hx)
  by_contra! hq
  have := q.total
  rw [Finsupp.sum, hq, Finset.sum_empty] at this
  exact zero_ne_one this

/-- If no best reply to a belief on `D` is missing in `D`, then the best replies to beliefs on `D`
are the strategies that are not strictly dominated by a mixed strategy on `D`.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed., 2020), Exercise 5.79. -/
theorem mixedUndominated_eq [Finite N] [∀ i, Finite (G.strategy i)] (hD : ∀ j, (D j).Nonempty)
    (hbr : ∀ j, G.correlatedBestReplies D j ⊆ D j) (i : N) :
    G.mixedUndominated D i = G.correlatedBestReplies D i := by
  refine subset_antisymm (fun a ha => ?_) fun a ha => ⟨hbr i ha, ?_⟩
  · obtain ⟨q, hq, h⟩ := exists_belief_of_mem_mixedUndominated hD ha
    have : Nonempty (G.strategy i) := ⟨a⟩
    obtain ⟨c, hc⟩ := Finite.exists_max fun b => q.iConvexComb fun σ => G.payoff (deviate σ i b) i
    exact ⟨q, hq, fun b => (hc b).trans (h c (hbr i ⟨q, hq, hc⟩))⟩
  · rintro ⟨p, -, hp⟩
    obtain ⟨q, hq, h⟩ := ha
    have h₁ := iConvexComb_lt q fun σ hσ => hp σ (hq σ hσ)
    rw [iConvexComb_comm] at h₁
    exact h₁.not_ge ((iConvexComb_mono fun b _ => h b).trans_eq (iConvexComb_const p _))

/-- A rationalizable strategy survives the iterated elimination of strategies that are strictly
dominated by another strategy. The beliefs can be correlated. -/
theorem survives_of_mem_correlatedRationalizable (n : ℕ) {i : N} {a : G.strategy i}
    (ha : a ∈ G.correlatedRationalizable i) : G.Survives n i a := by
  induction n generalizing i a with
  | zero => trivial
  | succ n ih =>
    refine ⟨ih ha, ?_⟩
    rintro ⟨b, -, hb⟩
    rw [← correlatedBestReplies_correlatedRationalizable] at ha
    obtain ⟨q, hq, h⟩ := ha
    exact (h b).not_gt (iConvexComb_lt q fun σ hσ => hb σ fun j => ih (hq σ hσ j))

end

omit [DecidableEq N] in
/-- Finitely many rounds of a monotone elimination lead to the largest sets that are not reduced. -/
private theorem exists_iterate_eq {G : StrategicGame N ℝ} [Finite N] [∀ i, Finite (G.strategy i)]
    {F : (∀ i, Set (G.strategy i)) → ∀ i, Set (G.strategy i)}
    (hF : ∀ D E : ∀ i, Set (G.strategy i), (∀ i, D i ⊆ E i) → ∀ i, F D i ⊆ F E i) :
    (∀ n i, F^[n + 1] (fun _ => univ) i ⊆ F^[n] (fun _ => univ) i) ∧
    (∀ n i, {a | ∃ D : ∀ i, Set (G.strategy i), (∀ j, D j ⊆ F D j) ∧ a ∈ D i} ⊆
      F^[n] (fun _ => univ) i) ∧
    ∃ T, ∀ n ≥ T, ∀ i, F^[n] (fun _ => univ) i =
      {a | ∃ D : ∀ i, Set (G.strategy i), (∀ j, D j ⊆ F D j) ∧ a ∈ D i} := by
  have hstep (n : ℕ) : ∀ i, F^[n + 1] (fun _ => univ) i ⊆ F^[n] (fun _ => univ) i := by
    induction n with
    | zero => exact fun i => subset_univ _
    | succ n ih =>
      have h := hF _ _ ih
      rwa [← Function.iterate_succ_apply' F, ← Function.iterate_succ_apply' F] at h
  have hle (n : ℕ) : ∀ i, {a | ∃ D : ∀ i, Set (G.strategy i), (∀ j, D j ⊆ F D j) ∧ a ∈ D i} ⊆
      F^[n] (fun _ => univ) i := by
    rintro i a ⟨D, hD, ha⟩
    suffices ∀ i, D i ⊆ F^[n] (fun _ => univ) i from this i ha
    clear ha
    induction n with
    | zero => exact fun i => subset_univ _
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact fun i => (hD i).trans (hF _ _ ih i)
  refine ⟨hstep, hle, ?_⟩
  obtain ⟨T, hT⟩ := WellFoundedGT.monotone_chain_condition (α := (∀ i, Set (G.strategy i))ᵒᵈ)
    ⟨fun n => F^[n] fun _ => univ, monotone_nat_of_le_succ hstep⟩
  refine ⟨T, fun n hn i => subset_antisymm (fun a ha => ⟨_, fun j => ?_, ha⟩) (hle n i)⟩
  rw [← Function.iterate_succ_apply' F n]
  exact (congrFun ((hT n hn).symm.trans (hT (n + 1) (hn.trans n.le_succ))) j).subset

@[expose] public section

variable {G : StrategicGame N ℝ} [∀ i, Finite (G.strategy i)] {i : N}

variable (G) in
/-- If all players again and again discard the strategies that are not a best reply to an
independent belief, then the rationalizable strategies remain after finitely many rounds.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed., 2020), Definition 5.54. -/
theorem exists_iterate_independentBestReplies_eq [Fintype N] :
    ∃ T, ∀ n ≥ T, ∀ i, G.independentBestReplies^[n] (fun _ => univ) i = G.rationalizable i :=
  (exists_iterate_eq fun _ _ => independentBestReplies_mono).2.2

variable [∀ i, Nonempty (G.strategy i)]

private theorem mixedSurvivors_eq [Finite N] (n : ℕ) :
    G.mixedSurvivors n = G.correlatedBestReplies^[n] fun _ => univ := by
  let := Fintype.ofFinite N
  obtain ⟨hstep, hle, -⟩ := exists_iterate_eq (G := G) fun _ _ => correlatedBestReplies_mono
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [mixedSurvivors, Function.iterate_succ_apply', ← mixedSurvivors, ih,
      Function.iterate_succ_apply']
    funext i
    refine mixedUndominated_eq (fun j => ?_) (fun j => ?_) i
    · exact ((rationalizable_nonempty j).mono (rationalizable_subset j)).mono (hle n j)
    · rw [← Function.iterate_succ_apply' (f := G.correlatedBestReplies)]
      exact hstep n j

variable (G) in
/-- **Rationalizability by correlated beliefs is iterated strict dominance.** The iterated
elimination of strategies that are strictly dominated by a mixed strategy ends after finitely many
rounds. The strategies that remain are those that are rationalizable by beliefs that can be
correlated.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed., 2020), Exercise 5.79. -/
theorem exists_mixedSurvivors_eq [Finite N] :
    ∃ T, ∀ n ≥ T, ∀ i, G.mixedSurvivors n i = G.correlatedRationalizable i := by
  simp only [mixedSurvivors_eq]
  exact (exists_iterate_eq fun _ _ => correlatedBestReplies_mono).2.2

theorem mem_correlatedRationalizable_iff [Finite N] {a : G.strategy i} :
    a ∈ G.correlatedRationalizable i ↔ ∀ n, a ∈ G.mixedSurvivors n i := by
  simp only [mixedSurvivors_eq]
  obtain ⟨-, hle, T, hT⟩ := exists_iterate_eq (G := G) fun _ _ => correlatedBestReplies_mono
  exact ⟨fun h n => hle n i h, fun h => (hT T le_rfl i).subset (h T)⟩

/-- A rationalizable strategy survives the iterated elimination of strategies that are strictly
dominated by a mixed strategy.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed., 2020), Lemma 5.58. -/
theorem mem_mixedSurvivors_of_mem_rationalizable [Fintype N] {a : G.strategy i}
    (ha : a ∈ G.rationalizable i) (n : ℕ) : a ∈ G.mixedSurvivors n i :=
  mem_correlatedRationalizable_iff.1 (rationalizable_subset i ha) n

end

end StrategicGame

namespace TwoPlayerGame

public section

open StrategicGame

variable {A B : Type u} (G : TwoPlayerGame A B ℝ)

/-- With two players, there is nothing to correlate in a belief. -/
theorem correlatedBestReplies_eq (D : ∀ i, Set (G.toStrategicGame.strategy i)) (i : TwoPlayer) :
    G.toStrategicGame.correlatedBestReplies D i = G.toStrategicGame.independentBestReplies D i := by
  refine subset_antisymm ?_ (independentBestReplies_subset D i)
  rintro a ⟨q, hq, h⟩
  let μ : G.toStrategicGame.mixedExtension.Profile := fun j => q.map fun σ => σ j
  have hpay (b : G.toStrategicGame.strategy i) :
      G.toStrategicGame.expectedPayoff (deviate μ i (.single b)) i =
        q.iConvexComb fun σ => G.toStrategicGame.payoff (deviate σ i b) i := by
    rw [G.expectedPayoff_eq_iConvexComb]
    cases i with
    | row =>
      refine (iConvexComb_single (R := ℝ) b _).trans ?_
      exact iConvexComb_map q (fun σ => σ .col) _
    | col =>
      refine (iConvexComb_map q (fun σ => σ .row) _).trans (congrArg _ (funext fun σ => ?_))
      exact iConvexComb_single (R := ℝ) b _
  refine ⟨μ, fun j b hb => ?_, fun b => by rw [hpay, hpay]; exact h b⟩
  by_contra hD
  refine hb.ne' ?_
  rw [← iConvexComb_weights_single, iConvexComb_map, iConvexComb_eq_sum]
  refine Finset.sum_eq_zero fun σ hσ => ?_
  have hσ' : 0 < q.weights σ :=
    lt_of_le_of_ne (q.weights_nonneg σ) (Finsupp.mem_support_iff.1 hσ).symm
  have : σ j ≠ b := fun h => hD (h ▸ hq σ hσ' j)
  simp [this]

/-- In a finite two-player game, the rationalizable strategies are the strategies that survive the
iterated elimination of strategies that are strictly dominated by a mixed strategy.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed., 2020), Corollary 5.60. -/
theorem mem_rationalizable_iff [Finite A] [Finite B] [Nonempty A] [Nonempty B] {i : TwoPlayer}
    {a : G.toStrategicGame.strategy i} :
    a ∈ G.toStrategicGame.rationalizable i ↔ ∀ n, a ∈ G.toStrategicGame.mixedSurvivors n i := by
  have (j : TwoPlayer) : Finite (G.toStrategicGame.strategy j) := by
    cases j
    exacts [‹Finite A›, ‹Finite B›]
  have (j : TwoPlayer) : Nonempty (G.toStrategicGame.strategy j) := by
    cases j
    exacts [‹Nonempty A›, ‹Nonempty B›]
  rw [← mem_correlatedRationalizable_iff]
  simp only [rationalizable, correlatedRationalizable, correlatedBestReplies_eq]

end

end TwoPlayerGame

end GameTheoryLib
