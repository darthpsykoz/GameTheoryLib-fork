module

public import GameTheoryLib.Coalitional.TotallyBalanced
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Finset.Sum

import GameTheoryLib.MathlibExtras.LinearProgramming
import Mathlib.Analysis.Convex.Birkhoff
import Mathlib.Tactic.Linarith

/-!
# Assignment games

There are two groups, for example buyers `P` and sellers `Q`. A pair of a buyer `i` and a seller `j`
can earn `a i j` together, and everybody can be in at most one pair. The worth of a coalition is the
most that its members can earn in pairs. Money can be transferred between all players.

* The core is not empty. It contains exactly the solutions of a linear program: nobody gets a
  negative payoff, and each pair gets at least what it can earn.
* Each best matching fits to each payoff in the core. Matched players share what they earn, and the
  others get nothing.
* The core is a lattice. So one payoff in the core is the best one for all buyers and the worst one
  for all sellers, and another one is the opposite.
* The payoffs of the sellers in the core are exactly the prices at which each buyer can take the
  best offer, and at which all objects with a positive price are sold.

A pair with a negative number `a i j` is never needed, so the numbers do not have to be nonnegative.
-/

namespace GameTheoryLib.Assignment

public section

open Finset

variable {P Q : Type*} {a : P → Q → ℝ} {M : Finset (P × Q)} {x y : P ⊕ Q → ℝ}

/-- Pairs such that everybody is in at most one of them.

Reference: Roth & Sotomayor, *Two-Sided Matching*, in: *Handbook of Game Theory*, vol. 1 (1992),
Definition 10. -/
@[expose]
def IsMatching (M : Finset (P × Q)) : Prop :=
  Set.InjOn Prod.fst (M : Set (P × Q)) ∧ Set.InjOn Prod.snd (M : Set (P × Q))

/-- What the pairs earn together. -/
@[expose]
def earnings (a : P → Q → ℝ) (M : Finset (P × Q)) : ℝ := ∑ e ∈ M, a e.1 e.2

/-- The matchings between members of a coalition. -/
@[expose]
def matchings (S : Finset (P ⊕ Q)) : Set (Finset (P × Q)) :=
  {M | IsMatching M ∧ ∀ e ∈ M, .inl e.1 ∈ S ∧ .inr e.2 ∈ S}

theorem isMatching_empty : IsMatching (∅ : Finset (P × Q)) := by simp [IsMatching]

/-- The empty matching is always possible. -/
theorem empty_mem_matchings (S : Finset (P ⊕ Q)) : ∅ ∈ matchings S :=
  ⟨isMatching_empty, by simp⟩

private theorem finite_matchings (S : Finset (P ⊕ Q)) : (matchings S).Finite := by
  classical
  refine (S.toLeft ×ˢ S.toRight).powerset.finite_toSet.subset fun M hM => ?_
  refine mem_coe.2 (mem_powerset.2 fun e he => mem_product.2 ?_)
  exact ⟨mem_toLeft.2 (hM.2 e he).1, mem_toRight.2 (hM.2 e he).2⟩

/-- The assignment game. The members of a coalition choose the best matching between them.

Reference: Roth & Sotomayor, *Two-Sided Matching*, in: *Handbook of Game Theory*, vol. 1 (1992),
§3.4. -/
@[expose]
noncomputable def game (a : P → Q → ℝ) : CoalitionalGame (P ⊕ Q) ℝ where
  worth S := sSup (earnings a '' matchings S)
  worth_empty := by
    have h : matchings (∅ : Finset (P ⊕ Q)) = {∅} := by
      refine Set.eq_singleton_iff_unique_mem.2 ⟨empty_mem_matchings _, fun M hM => ?_⟩
      exact eq_empty_of_forall_notMem fun e he => notMem_empty _ (hM.2 e he).1
    rw [h, Set.image_singleton, csSup_singleton, earnings, sum_empty]

/-- The worth of a coalition is attained by a best matching. -/
theorem isGreatest_worth (a : P → Q → ℝ) (S : Finset (P ⊕ Q)) :
    IsGreatest (earnings a '' matchings S) ((game a).worth S) := by
  have h := (finite_matchings S).image (earnings a)
  exact ⟨((Set.image_nonempty.2 ⟨∅, empty_mem_matchings S⟩).csSup_mem h),
    fun r hr => le_csSup h.bddAbove hr⟩

/-- The players in some pair. -/
private noncomputable def matched (M : Finset (P × Q)) : Finset (P ⊕ Q) := by
  classical exact (M.image Prod.fst).disjSum (M.image Prod.snd)

private theorem inl_mem_matched {i : P} : .inl i ∈ matched M ↔ ∃ j, (i, j) ∈ M := by
  classical simp [matched]

private theorem inr_mem_matched {j : Q} : .inr j ∈ matched M ↔ ∃ i, (i, j) ∈ M := by
  classical simp [matched]

private theorem sum_matched (hM : IsMatching M) (x : P ⊕ Q → ℝ) :
    ∑ k ∈ matched M, x k = ∑ e ∈ M, (x (.inl e.1) + x (.inr e.2)) := by
  classical
  rw [matched, sum_disjSum, sum_image hM.1, sum_image hM.2, sum_add_distrib]

/-- The pairs cannot earn more than what their members get. -/
private theorem earnings_le_sum (hx : ∀ k, 0 ≤ x k) {S : Finset (P ⊕ Q)} (hM : M ∈ matchings S)
    (h : ∀ e ∈ M, a e.1 e.2 ≤ x (.inl e.1) + x (.inr e.2)) : earnings a M ≤ ∑ k ∈ S, x k := by
  refine (sum_le_sum h).trans ((sum_matched hM.1 x).symm.trans_le ?_)
  refine sum_le_sum_of_subset_of_nonneg (fun k hk => ?_) fun k _ _ => hx k
  rcases k with i | j
  · obtain ⟨j, hj⟩ := inl_mem_matched.1 hk
    exact (hM.2 _ hj).1
  · obtain ⟨i, hi⟩ := inr_mem_matched.1 hk
    exact (hM.2 _ hi).2

/-- A coalition is not worth more than what its members get if nobody gets a negative payoff and
each pair in the coalition gets at least what it can earn. -/
theorem worth_le_sum {S : Finset (P ⊕ Q)} (hx : ∀ k, 0 ≤ x k)
    (h : ∀ i j, .inl i ∈ S → .inr j ∈ S → a i j ≤ x (.inl i) + x (.inr j)) :
    (game a).worth S ≤ ∑ k ∈ S, x k := by
  obtain ⟨M, hM, hMa⟩ := (isGreatest_worth a S).1
  exact hMa.symm.trans_le
    (earnings_le_sum hx hM fun e he => h _ _ (hM.2 e he).1 (hM.2 e he).2)

variable [Fintype P] [Fintype Q]

/-- Pairs that form with certain probabilities do not earn more than the best matching. -/
private theorem sum_mul_le_worth (a : P → Q → ℝ) {z : P → Q → ℝ} (hz : ∀ i j, 0 ≤ z i j)
    (hP : ∀ i, ∑ j, z i j ≤ 1) (hQ : ∀ j, ∑ i, z i j ≤ 1) :
    ∑ i, ∑ j, z i j * a i j ≤ (game a).worth univ := by
  classical
  -- Put the numbers into a doubly stochastic matrix for all players.
  let X : Matrix (P ⊕ Q) (P ⊕ Q) ℝ := .fromBlocks (.diagonal fun i => 1 - ∑ j, z i j) (.of z)
    (Matrix.transpose (.of z)) (.diagonal fun j => 1 - ∑ i, z i j)
  have hX : X ∈ doublyStochastic ℝ (P ⊕ Q) := by
    refine mem_doublyStochastic_iff_sum.2 ⟨?_, ?_, ?_⟩
    · rintro (i | i) (j | j)
      · simp only [X, Matrix.fromBlocks_apply₁₁, Matrix.diagonal_apply]
        split_ifs
        exacts [sub_nonneg.2 (hP i), le_rfl]
      · exact hz i j
      · exact hz j i
      · simp only [X, Matrix.fromBlocks_apply₂₂, Matrix.diagonal_apply]
        split_ifs
        exacts [sub_nonneg.2 (hQ i), le_rfl]
    · rintro (i | i) <;> simp [X, Fintype.sum_sum_type, Matrix.diagonal_apply]
    · rintro (i | i) <;> simp [X, Fintype.sum_sum_type, Matrix.diagonal_apply]
  obtain ⟨w, hw, hw₁, hwX⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hX
  -- Each permutation of the players gives a matching.
  let N (σ : Equiv.Perm (P ⊕ Q)) : Finset (P × Q) := {e | σ (.inl e.1) = .inr e.2}
  have hN (σ : Equiv.Perm (P ⊕ Q)) : earnings a (N σ) ≤ (game a).worth univ := by
    refine (isGreatest_worth a univ).2 ⟨N σ, ⟨⟨?_, ?_⟩, by simp⟩, rfl⟩
    · rintro ⟨i, j⟩ he ⟨i', j'⟩ he' (rfl : i = i')
      simp only [N, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at he he'
      rw [he] at he'
      rw [Sum.inr.inj he']
    · rintro ⟨i, j⟩ he ⟨i', j'⟩ he' (rfl : j = j')
      simp only [N, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at he he'
      rw [Sum.inl.inj (σ.injective (he.trans he'.symm))]
  have hz' (i : P) (j : Q) : z i j = ∑ σ, w σ * if (i, j) ∈ N σ then 1 else 0 := by
    have := congrFun (congrFun hwX (.inl i)) (.inr j)
    rw [Matrix.sum_apply] at this
    refine this.symm.trans (sum_congr rfl fun σ _ => ?_)
    simp [N, Equiv.toPEquiv_apply, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, eq_comm]
  calc ∑ i, ∑ j, z i j * a i j = ∑ e : P × Q, ∑ σ, w σ * if e ∈ N σ then a e.1 e.2 else 0 := by
        rw [Fintype.sum_prod_type]
        refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
        rw [hz', sum_mul]
        refine sum_congr rfl fun σ _ => ?_
        split_ifs <;> simp
    _ = ∑ σ, w σ * earnings a (N σ) := by
        rw [sum_comm]
        refine sum_congr rfl fun σ _ => ?_
        rw [← mul_sum, earnings, sum_ite_mem, univ_inter]
    _ ≤ ∑ σ, w σ * (game a).worth univ :=
        sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left (hN σ) (hw σ)
    _ = (game a).worth univ := by rw [← sum_mul, hw₁, one_mul]

/-- The dual linear program has a solution whose value is not more than the worth of all
players. -/
private theorem exists_dual (a : P → Q → ℝ) : ∃ x : P ⊕ Q → ℝ, (∀ k, 0 ≤ x k) ∧
    (∀ i j, a i j ≤ x (.inl i) + x (.inr j)) ∧ ∑ k, x k ≤ (game a).worth univ := by
  classical
  let pr (i : P) (j : Q) : (P → Q → ℝ) →ₗ[ℝ] ℝ := .proj j ∘ₗ .proj i
  let A : (P ⊕ Q) ⊕ (P × Q) → (P → Q → ℝ) →ₗ[ℝ] ℝ :=
    Sum.elim (Sum.elim (fun i => -∑ j, pr i j) fun j => -∑ i, pr i j) fun e => pr e.1 e.2
  let b : (P ⊕ Q) ⊕ (P × Q) → ℝ := Sum.elim (fun _ => -1) fun _ => 0
  let c : (P → Q → ℝ) →ₗ[ℝ] ℝ := -∑ i, ∑ j, a i j • pr i j
  obtain ⟨l, hl, hsum, hv⟩ := (MathlibExtras.forall_le_iff_exists_sum_smul_eq (a := A) (b := b)
    (c := c) (v := -(game a).worth univ) ⟨0, fun k => by
      rcases k with (i | j) | e <;> simp [A, b, pr]⟩).1 fun z hz => by
    have h := sum_mul_le_worth a (z := z) (fun i j => hz (.inr (i, j)))
      (fun i => by simpa [A, b, pr] using hz (.inl (.inl i)))
      fun j => by simpa [A, b, pr] using hz (.inl (.inr j))
    simpa [c, pr, mul_comm] using h
  refine ⟨fun k => l (.inl k), fun k => hl _, fun i j => ?_, ?_⟩
  · have := congrArg (fun f => f (Pi.single i (Pi.single j 1))) hsum
    have h₀ := hl (.inr (i, j))
    simp [A, c, pr, Fintype.sum_sum_type, Fintype.sum_prod_type, Pi.single_apply, ite_apply] at this
    linarith
  · simpa [b, Fintype.sum_sum_type] using hv

/-- **The core of an assignment game.** A payoff is in the core if and only if nobody gets a
negative payoff, each pair gets at least what it can earn, and the worth of all players is shared.
So the core contains the solutions of the dual linear program.

Reference: Roth & Sotomayor, *Two-Sided Matching*, in: *Handbook of Game Theory*, vol. 1 (1992),
Theorem 9. -/
theorem mem_core_iff : x ∈ (game a).core ↔ (∀ k, 0 ≤ x k) ∧
    (∀ i j, a i j ≤ x (.inl i) + x (.inr j)) ∧ ∑ k, x k = (game a).worth univ := by
  classical
  constructor
  · rintro ⟨hsum, h⟩
    refine ⟨fun k => ?_, fun i j => ?_, hsum⟩
    · refine le_trans ?_ ((h {k}).trans_eq (sum_singleton _ _))
      exact (isGreatest_worth a _).2 ⟨∅, empty_mem_matchings _, sum_empty⟩
    · have := h {.inl i, .inr j}
      rw [sum_pair Sum.inl_ne_inr] at this
      refine le_trans ((isGreatest_worth a _).2 ⟨{(i, j)}, ⟨?_, ?_⟩, sum_singleton _ _⟩) this
      · simp [IsMatching]
      · simp
  · rintro ⟨hx, h, hsum⟩
    refine ⟨hsum, fun S => ?_⟩
    obtain ⟨M, hM, hMS⟩ := (isGreatest_worth a S).1
    exact hMS.symm.trans_le (earnings_le_sum hx hM fun e _ => h e.1 e.2)

/-- **The core of an assignment game is not empty.**

Reference: Roth & Sotomayor, *Two-Sided Matching*, in: *Handbook of Game Theory*, vol. 1 (1992),
Theorem 9. -/
theorem core_nonempty (a : P → Q → ℝ) : (game a).core.Nonempty := by
  obtain ⟨x, hx, h, hle⟩ := exists_dual a
  obtain ⟨M, hM, hMa⟩ := (isGreatest_worth a univ).1
  exact ⟨x, mem_core_iff.2 ⟨hx, h,
    hle.antisymm (hMa.symm.trans_le (earnings_le_sum hx hM fun e _ => h e.1 e.2))⟩⟩

/-! ### Stable outcomes -/

/-- A matching and a payoff such that nobody wants to leave. The payoff shares what the pairs earn.

Reference: Roth & Sotomayor, *Two-Sided Matching*, in: *Handbook of Game Theory*, vol. 1 (1992),
Definitions 11 and 12. -/
structure IsStable (a : P → Q → ℝ) (M : Finset (P × Q)) (x : P ⊕ Q → ℝ) : Prop where
  /-- Everybody is in at most one pair. -/
  isMatching : IsMatching M
  /-- Nobody prefers to be alone. -/
  nonneg : ∀ k, 0 ≤ x k
  /-- No pair can earn more than its members get. -/
  le : ∀ i j, a i j ≤ x (.inl i) + x (.inr j)
  /-- The pairs share what they earn. -/
  sum_eq : ∑ k, x k = earnings a M

private theorem mem_matchings_univ : M ∈ matchings univ ↔ IsMatching M := by simp [matchings]

/-- **Best matchings and the core.** An outcome is stable if and only if the matching is a best one
and the payoff is in the core. So each best matching fits to each payoff in the core.

Reference: Roth & Sotomayor, *Two-Sided Matching*, in: *Handbook of Game Theory*, vol. 1 (1992),
Theorem 9 and Corollaries 10 and 11. -/
theorem isStable_iff : IsStable a M x ↔
    x ∈ (game a).core ∧ IsMatching M ∧ earnings a M = (game a).worth univ := by
  constructor
  · rintro ⟨hM, hx, h, hsum⟩
    have hopt : earnings a M = (game a).worth univ := by
      refine ((isGreatest_worth a univ).2 ⟨M, mem_matchings_univ.2 hM, rfl⟩).antisymm ?_
      obtain ⟨M', hM', hM'a⟩ := (isGreatest_worth a univ).1
      rw [← hM'a, ← hsum]
      exact earnings_le_sum hx hM' fun e _ => h e.1 e.2
    exact ⟨mem_core_iff.2 ⟨hx, h, hsum.trans hopt⟩, hM, hopt⟩
  · rintro ⟨hx, hM, hopt⟩
    obtain ⟨hx, h, hsum⟩ := mem_core_iff.1 hx
    exact ⟨hM, hx, h, hsum.trans hopt.symm⟩

/-- In a stable outcome, each pair shares exactly what it earns, and the other players get nothing.

Reference: Roth & Sotomayor, *Two-Sided Matching*, in: *Handbook of Game Theory*, vol. 1 (1992),
Lemma 8. -/
theorem isStable_iff_forall (hM : IsMatching M) (hx : ∀ k, 0 ≤ x k)
    (h : ∀ i j, a i j ≤ x (.inl i) + x (.inr j)) : IsStable a M x ↔
      (∀ e ∈ M, x (.inl e.1) + x (.inr e.2) = a e.1 e.2) ∧
        (∀ i, (∀ j, (i, j) ∉ M) → x (.inl i) = 0) ∧ ∀ j, (∀ i, (i, j) ∉ M) → x (.inr j) = 0 := by
  classical
  have hsplit : ∑ k, x k = ∑ k ∈ univ \ matched M, x k +
      ∑ e ∈ M, (x (.inl e.1) + x (.inr e.2)) := by
    rw [← sum_matched hM, sum_sdiff (subset_univ _)]
  have hle : earnings a M ≤ ∑ e ∈ M, (x (.inl e.1) + x (.inr e.2)) :=
    sum_le_sum fun e _ => h e.1 e.2
  have hnonneg : 0 ≤ ∑ k ∈ univ \ matched M, x k := sum_nonneg fun k _ => hx k
  constructor
  · intro hs
    have h₀ : ∑ k ∈ univ \ matched M, x k = 0 := by linarith [hs.sum_eq]
    have h₁ : earnings a M = ∑ e ∈ M, (x (.inl e.1) + x (.inr e.2)) := by linarith [hs.sum_eq]
    have h₂ := (sum_eq_zero_iff_of_nonneg fun k _ => hx k).1 h₀
    refine ⟨fun e he => ((sum_eq_sum_iff_of_le fun e _ => h e.1 e.2).1 h₁ e he).symm,
      fun i hi => h₂ _ ?_, fun j hj => h₂ _ ?_⟩
    · simpa [inl_mem_matched] using hi
    · simpa [inr_mem_matched] using hj
  · rintro ⟨h₁, h₂, h₃⟩
    refine ⟨hM, hx, h, ?_⟩
    rw [hsplit, sum_congr rfl h₁, sum_eq_zero, zero_add, earnings]
    rintro (i | j) hk
    · exact h₂ i (by simpa [inl_mem_matched] using hk)
    · exact h₃ j (by simpa [inr_mem_matched] using hk)

private theorem exists_isStable (a : P → Q → ℝ) : ∃ M, IsMatching M ∧
    ∀ x ∈ (game a).core, IsStable a M x := by
  obtain ⟨M, hM, hMa⟩ := (isGreatest_worth a univ).1
  have hM' := mem_matchings_univ.1 hM
  exact ⟨M, hM', fun x hx => isStable_iff.2 ⟨hx, hM', hMa⟩⟩

/-! ### The other point of view -/

omit [Fintype P] [Fintype Q] in
private theorem worth_swap_le (a : P → Q → ℝ) (S : Finset (P ⊕ Q)) :
    (game a).worth S ≤ (game fun j i => a i j).worth (S.map (Equiv.sumComm P Q).toEmbedding) := by
  obtain ⟨M, hM, hMa⟩ := (isGreatest_worth a S).1
  rw [← hMa]
  refine (isGreatest_worth _ _).2 ⟨M.map (Equiv.prodComm P Q).toEmbedding, ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · rintro ⟨j, i⟩ he ⟨j', i'⟩ he' h
    simp only [coe_map, Set.mem_image, mem_coe] at he he'
    obtain ⟨e, he, h₁⟩ := he
    obtain ⟨e', he', h₂⟩ := he'
    rw [← h₁, ← h₂] at h ⊢
    exact congrArg _ (hM.1.2 he he' h)
  · rintro ⟨j, i⟩ he ⟨j', i'⟩ he' h
    simp only [coe_map, Set.mem_image, mem_coe] at he he'
    obtain ⟨e, he, h₁⟩ := he
    obtain ⟨e', he', h₂⟩ := he'
    rw [← h₁, ← h₂] at h ⊢
    exact congrArg _ (hM.1.1 he he' h)
  · rintro ⟨j, i⟩ he
    obtain ⟨e, he', h⟩ := mem_map.1 he
    cases h
    replace he := he'
    exact ⟨mem_map.2 ⟨_, (hM.2 e he).2, rfl⟩, mem_map.2 ⟨_, (hM.2 e he).1, rfl⟩⟩
  · exact sum_map _ _ _

omit [Fintype P] [Fintype Q] in
/-- The two groups can change their roles. -/
theorem worth_swap (a : P → Q → ℝ) (S : Finset (P ⊕ Q)) :
    (game fun j i => a i j).worth (S.map (Equiv.sumComm P Q).toEmbedding) = (game a).worth S := by
  refine le_antisymm ((worth_swap_le _ _).trans_eq ?_) (worth_swap_le a S)
  rw [map_map]
  congr 1
  ext k
  simp [Function.Embedding.trans]

/-- If the two groups change their roles, then the core stays the same. -/
theorem swap_mem_core (hx : x ∈ (game a).core) :
    x ∘ Sum.swap ∈ (game fun j i => a i j).core := by
  obtain ⟨hx, h, hsum⟩ := mem_core_iff.1 hx
  refine mem_core_iff.2 ⟨fun k => hx _, fun j i => (h i j).trans_eq (add_comm _ _), ?_⟩
  have := worth_swap a univ
  rw [univ_map_equiv_to_embedding] at this
  rw [this, ← hsum]
  exact (Equiv.sumComm Q P).sum_comp x

/-! ### The best outcomes for each group -/

/-- **The core is a lattice.** From two payoffs in the core, all buyers can take the better one if
all sellers take the worse one.

Reference: Roth & Sotomayor, *Two-Sided Matching*, in: *Handbook of Game Theory*, vol. 1 (1992),
§4. The source states this without a proof. -/
theorem elim_max_min_mem_core (hx : x ∈ (game a).core) (hy : y ∈ (game a).core) :
    Sum.elim (fun i => max (x (.inl i)) (y (.inl i))) (fun j => min (x (.inr j)) (y (.inr j))) ∈
      (game a).core := by
  obtain ⟨M, hM, hstable⟩ := exists_isStable a
  obtain ⟨hx₀, hxa, -⟩ := mem_core_iff.1 hx
  obtain ⟨hy₀, hya, -⟩ := mem_core_iff.1 hy
  obtain ⟨hx₁, hx₂, hx₃⟩ := (isStable_iff_forall hM hx₀ hxa).1 (hstable x hx)
  obtain ⟨hy₁, hy₂, hy₃⟩ := (isStable_iff_forall hM hy₀ hya).1 (hstable y hy)
  refine (isStable_iff.1 ((isStable_iff_forall hM ?_ ?_).2 ⟨fun e he => ?_, fun i hi => ?_,
    fun j hj => ?_⟩)).1
  · rintro (i | j)
    exacts [le_max_of_le_left (hx₀ _), le_min (hx₀ _) (hy₀ _)]
  · intro i j
    simp only [Sum.elim_inl, Sum.elim_inr]
    rcases min_choice (x (.inr j)) (y (.inr j)) with h | h <;> rw [h]
    · exact (hxa i j).trans (by gcongr; exact le_max_left _ _)
    · exact (hya i j).trans (by gcongr; exact le_max_right _ _)
  · have h₁ := hx₁ e he
    have h₂ := hy₁ e he
    simp only [Sum.elim_inl, Sum.elim_inr]
    rcases le_total (x (.inl e.1)) (y (.inl e.1)) with h | h
    · rw [max_eq_right h, min_eq_right (by linarith), h₂]
    · rw [max_eq_left h, min_eq_left (by linarith), h₁]
  · simp only [Sum.elim_inl, hx₂ i hi, hy₂ i hi, max_self]
  · simp only [Sum.elim_inr, hx₃ j hj, hy₃ j hj, min_self]

/-- A payoff in the core that is the best one for each buyer and the worst one for each seller.

Reference: Roth & Sotomayor, *Two-Sided Matching*, in: *Handbook of Game Theory*, vol. 1 (1992),
Theorem 12. -/
@[expose]
def IsBuyerOptimal (a : P → Q → ℝ) (x : P ⊕ Q → ℝ) : Prop :=
  x ∈ (game a).core ∧ ∀ y ∈ (game a).core,
    (∀ i, y (.inl i) ≤ x (.inl i)) ∧ ∀ j, x (.inr j) ≤ y (.inr j)

/-- **The best payoff for the buyers.** All buyers agree on the best payoff in the core, and it is
the worst one for all sellers.

Reference: Roth & Sotomayor, *Two-Sided Matching*, in: *Handbook of Game Theory*, vol. 1 (1992),
Theorem 12. -/
theorem exists_isBuyerOptimal (a : P → Q → ℝ) : ∃ x, IsBuyerOptimal a x := by
  have hcont : Continuous fun x : P ⊕ Q → ℝ => ∑ i, x (.inl i) := by fun_prop
  obtain ⟨x, hx, hmax⟩ :=
    (game a).isCompact_core.exists_isMaxOn (core_nonempty a) hcont.continuousOn
  refine ⟨x, hx, fun y hy => ?_⟩
  have hz := elim_max_min_mem_core hx hy
  have h₁ : ∑ i, max (x (.inl i)) (y (.inl i)) ≤ ∑ i, x (.inl i) := hmax hz
  have h₂ : ∑ i, x (.inl i) = ∑ i, max (x (.inl i)) (y (.inl i)) :=
    (sum_le_sum fun i _ => le_max_left _ _).antisymm h₁
  have h₃ : ∑ j, min (x (.inr j)) (y (.inr j)) = ∑ j, x (.inr j) := by
    have hxs := (mem_core_iff.1 hx).2.2
    have hzs := (mem_core_iff.1 hz).2.2
    rw [Fintype.sum_sum_type] at hxs hzs
    simp only [Sum.elim_inl, Sum.elim_inr] at hzs
    linarith
  refine ⟨fun i => ?_, fun j => ?_⟩
  · have := (sum_eq_sum_iff_of_le fun i _ => le_max_left _ _).1 h₂ i (mem_univ i)
    exact (le_max_right _ _).trans_eq this.symm
  · have := (sum_eq_sum_iff_of_le fun j _ => min_le_left _ _).1 h₃ j (mem_univ j)
    exact this.symm.trans_le (min_le_right _ _)

/-- **The best payoff for the sellers.** It is the worst one for all buyers.

Reference: Roth & Sotomayor, *Two-Sided Matching*, in: *Handbook of Game Theory*, vol. 1 (1992),
Theorem 12. -/
theorem exists_sellerOptimal (a : P → Q → ℝ) : ∃ x ∈ (game a).core, ∀ y ∈ (game a).core,
    (∀ j, y (.inr j) ≤ x (.inr j)) ∧ ∀ i, x (.inl i) ≤ y (.inl i) := by
  obtain ⟨x, hx, h⟩ := exists_isBuyerOptimal fun j i => a i j
  exact ⟨x ∘ Sum.swap, swap_mem_core hx, fun y hy => h _ (swap_mem_core hy)⟩

/-! ### Some of the players -/

open scoped Classical in
/-- Only the pairs in the coalition `S` can earn something. -/
@[expose]
noncomputable def restrict (a : P → Q → ℝ) (S : Finset (P ⊕ Q)) (i : P) (j : Q) : ℝ :=
  if .inl i ∈ S ∧ .inr j ∈ S then a i j else 0

private theorem worth_restrict (a : P → Q → ℝ) (S : Finset (P ⊕ Q)) :
    (game (restrict a S)).worth univ = (game a).worth S := by
  classical
  refine le_antisymm ?_ ?_
  · obtain ⟨M, hM, hMa⟩ := (isGreatest_worth (restrict a S) univ).1
    rw [← hMa]
    refine (isGreatest_worth a S).2 ⟨{e ∈ M | .inl e.1 ∈ S ∧ .inr e.2 ∈ S}, ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · exact hM.1.1.mono (coe_subset.2 (filter_subset _ _))
    · exact hM.1.2.mono (coe_subset.2 (filter_subset _ _))
    · exact fun e he => (mem_filter.1 he).2
    · simp only [earnings, restrict, sum_filter]
  · obtain ⟨M, hM, hMa⟩ := (isGreatest_worth a S).1
    rw [← hMa]
    refine (isGreatest_worth (restrict a S) univ).2 ⟨M, mem_matchings_univ.2 hM.1, ?_⟩
    exact sum_congr rfl fun e he => ite_eq_left (hM.2 e he)

/-- The core for the players in `S`. The other players get nothing. -/
theorem mem_core_restrict_iff {S : Finset (P ⊕ Q)} : x ∈ (game (restrict a S)).core ↔
    (∀ k, 0 ≤ x k) ∧ (∀ i j, .inl i ∈ S → .inr j ∈ S → a i j ≤ x (.inl i) + x (.inr j)) ∧
      ∑ k ∈ S, x k = (game a).worth S ∧ ∀ k ∉ S, x k = 0 := by
  classical
  rw [mem_core_iff, worth_restrict]
  constructor
  · rintro ⟨hx, h, hsum⟩
    have h' (i : P) (j : Q) (hi : .inl i ∈ S) (hj : .inr j ∈ S) :
        a i j ≤ x (.inl i) + x (.inr j) := by
      have := h i j
      rwa [restrict, ite_eq_left ⟨hi, hj⟩] at this
    have hle : (game a).worth S ≤ ∑ k ∈ S, x k := by
      obtain ⟨M, hM, hMa⟩ := (isGreatest_worth a S).1
      exact hMa.symm.trans_le (earnings_le_sum hx hM fun e he => h' _ _ (hM.2 e he).1 (hM.2 e he).2)
    have hsplit := sum_sdiff (f := x) (subset_univ S)
    have hnonneg : 0 ≤ ∑ k ∈ univ \ S, x k := sum_nonneg fun k _ => hx k
    refine ⟨hx, h', by linarith, fun k hk => ?_⟩
    exact (sum_eq_zero_iff_of_nonneg fun k _ => hx k).1 (show ∑ k ∈ univ \ S, x k = 0 by linarith) k
      (by simpa using hk)
  · rintro ⟨hx, h, hsum, h₀⟩
    refine ⟨hx, fun i j => ?_, ?_⟩
    · rw [restrict]
      split_ifs with hij
      exacts [h i j hij.1 hij.2, add_nonneg (hx _) (hx _)]
    · rw [← hsum]
      exact (sum_subset (subset_univ S) fun k _ hk => h₀ k hk).symm

omit [Fintype P] [Fintype Q] in
/-- **Assignment games are totally balanced.** So they are market games. -/
theorem isTotallyBalanced_game [Finite P] [Finite Q] (a : P → Q → ℝ) :
    (game a).IsTotallyBalanced := by
  let := Fintype.ofFinite P
  let := Fintype.ofFinite Q
  refine CoalitionalGame.isTotallyBalanced_iff.2 fun S => ?_
  obtain ⟨x, hx⟩ := core_nonempty (restrict a S)
  obtain ⟨hx, h, hsum, -⟩ := mem_core_restrict_iff.1 hx
  refine ⟨x, hsum, fun R hR => ?_⟩
  obtain ⟨M, hM, hMa⟩ := (isGreatest_worth a R).1
  exact hMa.symm.trans_le (earnings_le_sum hx hM fun e he =>
    h _ _ (hR (hM.2 e he).1) (hR (hM.2 e he).2))

end

end GameTheoryLib.Assignment
