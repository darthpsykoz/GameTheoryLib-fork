module

public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# Shares of a secret

A secret is a number `s` in a field. A dealer gives one share of it to each player. No `t` players
together know anything about the secret, but any `t + 1` players together can find it.

For this, the dealer chooses a random polynomial of degree at most `t` with the value `s` at zero.
Each player gets the value of the polynomial at a point of its own. This is Shamir's method.

- `sum_revealWeight_mul_secretShare`: more than `t` players find the secret, with fixed weights.
- `exists_equiv_secretShare_eq`: for `t` players, all secrets look the same.
- `secret_unique_iff`: some players may show wrong shares, but at most `t` of them. The others can
  still find the secret if and only if there are more than `3 * t` players.

The file `PrivateComputation` uses these shares to compute with secret numbers.
-/

namespace GameTheoryLib

open Finset Polynomial

public section

variable {ι F : Type*} [Field F] {t : ℕ}

/-- The share of player `i` in the secret `s`. The numbers `c` are the random choices of the dealer.
They are the coefficients of a polynomial with the value `s` at zero, and `v i` is the point of
player `i`.

Reference: Linial, *Game-Theoretic Aspects of Computing*, in *Handbook of Game Theory* 2 (1994),
§3.2.5 (Shamir). -/
@[expose]
def secretShare (v : ι → F) (s : F) (c : Fin t → F) (i : ι) : F :=
  s + ∑ j, c j * v i ^ (j.val + 1)

/-- No player can have the point zero, because this player sees the secret. So the field needs more
elements than there are players. -/
theorem secretShare_of_eq_zero {v : ι → F} {i : ι} (hi : v i = 0) (s : F) (c : Fin t → F) :
    secretShare v s c i = s := by
  simp [secretShare, hi]

/-- The weight of player `i` when the players in `S` find the secret together. -/
@[expose]
noncomputable def revealWeight [DecidableEq ι] (v : ι → F) (S : Finset ι) (i : ι) : F :=
  (Lagrange.basis S v i).eval 0

/-- The polynomial of the dealer. -/
private noncomputable def sharePoly (s : F) (c : Fin t → F) : F[X] :=
  C s + ∑ j : Fin t, C (c j) * X ^ (j.val + 1)

private theorem eval_sharePoly (v : ι → F) (s : F) (c : Fin t → F) (i : ι) :
    (sharePoly s c).eval (v i) = secretShare v s c i := by
  simp [sharePoly, secretShare, eval_finsetSum]

private theorem eval_zero_sharePoly (s : F) (c : Fin t → F) : (sharePoly s c).eval 0 = s := by
  simp [sharePoly, eval_finsetSum]

private theorem natDegree_sharePoly (s : F) (c : Fin t → F) : (sharePoly s c).natDegree ≤ t := by
  refine natDegree_add_le_of_degree_le (by simp) (natDegree_sum_le_of_forall_le _ _ fun j _ => ?_)
  exact (natDegree_C_mul_X_pow_le _ _).trans j.2

/-- Each polynomial of degree at most `t` is a polynomial of a dealer. -/
private theorem exists_sharePoly_eq {f : F[X]} (hf : f.natDegree ≤ t) :
    ∃ c : Fin t → F, sharePoly (f.eval 0) c = f := by
  refine ⟨fun j => f.coeff (j.val + 1), ?_⟩
  conv_rhs => rw [f.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hf), sum_range_succ']
  rw [sharePoly, add_comm, ← coeff_zero_eq_eval_zero, pow_zero, mul_one,
    Fin.sum_univ_eq_sum_range (fun j => C (f.coeff (j + 1)) * X ^ (j + 1)) t]

/-- A polynomial of small degree is known at zero from its values at the points of the players. -/
private theorem eval_zero_eq_sum [DecidableEq ι] {v : ι → F} (hv : Function.Injective v)
    {S : Finset ι} {f : F[X]} (hf : f.natDegree < #S) :
    f.eval 0 = ∑ i ∈ S, revealWeight v S i * f.eval (v i) := by
  conv_lhs => rw [Lagrange.eq_interpolate (f := f) (hv.injOn (s := (S : Set ι)))
    (lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast hf))]
  simp [Lagrange.interpolate_apply, eval_finsetSum, revealWeight, mul_comm]

/-- **Enough players find the secret.** If the group `S` has more than `t` players, then the secret
is a sum of their shares with fixed weights.

Reference: Linial, *Game-Theoretic Aspects of Computing*, in *Handbook of Game Theory* 2 (1994),
§3.2.5 (Shamir). -/
theorem sum_revealWeight_mul_secretShare [DecidableEq ι] {v : ι → F} (hv : Function.Injective v)
    {S : Finset ι} (hS : t < #S) (s : F) (c : Fin t → F) :
    ∑ i ∈ S, revealWeight v S i * secretShare v s c i = s := by
  simp_rw [← eval_sharePoly]
  rw [← eval_zero_eq_sum hv ((natDegree_sharePoly s c).trans_lt hS), eval_zero_sharePoly]

/-- The product of two secrets is a sum of the products of the shares, with fixed weights. This
needs more than `2 * t` players.

Reference: Linial, *Game-Theoretic Aspects of Computing*, in *Handbook of Game Theory* 2 (1994),
§3.3. -/
theorem sum_revealWeight_mul_secretShare_mul [DecidableEq ι] {v : ι → F}
    (hv : Function.Injective v) {S : Finset ι} (hS : 2 * t < #S) (s s' : F) (c c' : Fin t → F) :
    ∑ i ∈ S, revealWeight v S i * (secretShare v s c i * secretShare v s' c' i) = s * s' := by
  simp_rw [← eval_sharePoly, ← eval_mul]
  rw [← eval_zero_eq_sum hv, eval_mul, eval_zero_sharePoly, eval_zero_sharePoly]
  have h1 := natDegree_sharePoly s c
  have h2 := natDegree_sharePoly s' c'
  exact natDegree_mul_le.trans_lt (by omega)

/-- The points of the players are different from each other and from the point zero. -/
private theorem injective_elim {v : ι → F} (hv : Function.Injective v) (hv0 : ∀ i, v i ≠ 0) :
    Function.Injective fun o : Option ι => o.elim 0 v := by
  rintro (_ | i) (_ | j) h
  · rfl
  · exact absurd h.symm (hv0 j)
  · exact absurd h (hv0 i)
  · exact congrArg some (hv h)

/-- The secret and the shares of `t` players determine all shares. -/
theorem secretShare_eq_of_forall_mem {v : ι → F} (hv : Function.Injective v)
    (hv0 : ∀ i, v i ≠ 0) {T : Finset ι} (hT : t ≤ #T) {s : F} {c c' : Fin t → F}
    (h : ∀ i ∈ T, secretShare v s c i = secretShare v s c' i) (i : ι) :
    secretShare v s c i = secretShare v s c' i := by
  have hdeg (c : Fin t → F) : (sharePoly s c).degree < #(insertNone T) := by
    refine lt_of_le_of_lt degree_le_natDegree ?_
    rw [card_insertNone]
    exact_mod_cast (natDegree_sharePoly s c).trans_lt (Nat.lt_succ_of_le hT)
  have : sharePoly s c = sharePoly s c' :=
    Polynomial.eq_of_degrees_lt_of_eval_index_eq _ (injective_elim hv hv0).injOn (hdeg c)
      (hdeg c')
      fun o ho => by
        cases o with
        | none => exact (eval_zero_sharePoly s c).trans (eval_zero_sharePoly s c').symm
        | some j =>
          exact (eval_sharePoly v s c j).trans
            ((h j (by simpa using ho)).trans (eval_sharePoly v s c' j).symm)
  rw [← eval_sharePoly, this, eval_sharePoly]

/-- For at most `t` players, each list of shares is possible, for each secret. -/
theorem exists_secretShare_eq {v : ι → F} (hv : Function.Injective v) (hv0 : ∀ i, v i ≠ 0)
    {T : Finset ι} (hT : #T ≤ t) (s : F) (y : ι → F) :
    ∃ c : Fin t → F, ∀ i ∈ T, secretShare v s c i = y i := by
  classical
  -- Take a polynomial through the shares, and also through the secret at the point zero.
  have hinj : Set.InjOn (fun o : Option ι => o.elim 0 v) (insertNone T : Finset (Option ι)) :=
    (injective_elim hv hv0).injOn
  let f := Lagrange.interpolate (insertNone T) (fun o : Option ι => o.elim 0 v) fun o => o.elim s y
  have hf : f.natDegree ≤ t := by
    refine natDegree_le_of_degree_le ((Lagrange.degree_interpolate_le _ hinj).trans ?_)
    rw [card_insertNone, Nat.add_sub_cancel]
    exact_mod_cast hT
  obtain ⟨c, hc⟩ := exists_sharePoly_eq hf
  have h0 : f.eval 0 = s :=
    Lagrange.eval_interpolate_at_node (i := none) _ hinj (by simp)
  refine ⟨c, fun i hi => ?_⟩
  rw [← eval_sharePoly, ← h0, hc]
  exact Lagrange.eval_interpolate_at_node (i := some i) _ hinj (by simpa using hi)

/-- **A few players know nothing.** Let the group `T` have at most `t` players, and let `s` and `s'`
be two secrets. Then there is a one-to-one map between the choices of the dealer such that `T` sees
the same shares. It adds fixed numbers `d` to the choices. So all secrets look the same for `T`.

Reference: Linial, *Game-Theoretic Aspects of Computing*, in *Handbook of Game Theory* 2 (1994),
§3.2.5 (Shamir). -/
theorem exists_equiv_secretShare_eq {v : ι → F} (hv : Function.Injective v) (hv0 : ∀ i, v i ≠ 0)
    {T : Finset ι} (hT : #T ≤ t) (s s' : F) :
    ∃ d : Fin t → F, ∀ c, ∀ i ∈ T,
      secretShare v s' (Equiv.addRight d c) i = secretShare v s c i := by
  obtain ⟨d, hd⟩ := exists_secretShare_eq hv hv0 hT s' fun _ => s
  refine ⟨d, fun c i hi => ?_⟩
  have := hd i hi
  simp only [secretShare, Equiv.coe_addRight, Pi.add_apply, add_mul, sum_add_distrib] at this ⊢
  linear_combination this

/-- **The shares of a few players do not depend on the secret.** For each list `y` of shares of at
most `t` players, the number of choices of the dealer that lead to these shares is the same for all
secrets. So if the choices are uniform, then the probabilities of the shares are the same. -/
theorem card_secretShare_eq {v : ι → F} (hv : Function.Injective v) (hv0 : ∀ i, v i ≠ 0)
    {T : Finset ι} (hT : #T ≤ t) (s s' : F) (y : ι → F) :
    Nat.card {c : Fin t → F // ∀ i ∈ T, secretShare v s c i = y i} =
      Nat.card {c : Fin t → F // ∀ i ∈ T, secretShare v s' c i = y i} := by
  obtain ⟨d, hd⟩ := exists_equiv_secretShare_eq hv hv0 hT s s'
  exact Nat.card_congr ((Equiv.addRight d).subtypeEquiv fun c =>
    forall₂_congr fun i hi => by rw [hd c i hi])

/-- **How many wrong shares are allowed?** Let the players show the numbers `y`, and let at most `t`
of them be different from the true shares. These numbers always determine the secret if and only if
there are more than `3 * t` players.

Reference: Linial, *Game-Theoretic Aspects of Computing*, in *Handbook of Game Theory* 2 (1994),
§3.3, for the first direction. -/
theorem secret_unique_iff [Fintype ι] [DecidableEq F] {v : ι → F} (hv : Function.Injective v)
    (hv0 : ∀ i, v i ≠ 0) :
    (∀ (y : ι → F) (s s' : F) (c c' : Fin t → F), #{i | secretShare v s c i ≠ y i} ≤ t →
      #{i | secretShare v s' c' i ≠ y i} ≤ t → s = s') ↔ 3 * t < Fintype.card ι := by
  classical
  constructor
  · intro h
    by_contra! hle
    -- Take two dealers whose shares are equal for `t` players, or for all players.
    obtain ⟨A, -, hA⟩ := exists_subset_card_eq (s := (univ : Finset ι))
      (n := min t (Fintype.card ι)) (min_le_right _ _)
    obtain ⟨d, hd⟩ := exists_secretShare_eq hv hv0 (T := A) (hA.trans_le (min_le_left _ _)) 1 0
    have hAc : #Aᶜ = Fintype.card ι - #A := card_compl A
    obtain ⟨B, hBA, hB⟩ := exists_subset_card_eq (s := Aᶜ) (n := min t #Aᶜ) (min_le_right _ _)
    -- The players in `B` show the shares of the first dealer, and the others those of the second.
    refine one_ne_zero (h (fun i => if i ∈ B then secretShare v (1 : F) d i else 0) 1 0 d 0
      ?_ ?_)
    · refine (card_le_card (t := Aᶜ \ B) fun i hi => ?_).trans ?_
      · have hi' := (mem_filter.1 hi).2
        have hiB : i ∉ B := fun hiB => hi' (by rw [ite_eq_left hiB])
        rw [ite_eq_right hiB] at hi'
        exact mem_sdiff.2 ⟨mem_compl.2 fun hiA => hi' (hd i hiA), hiB⟩
      · rw [card_sdiff_of_subset hBA]
        omega
    · refine (card_le_card (t := B) fun i hi => ?_).trans (hB.trans_le (min_le_left _ _))
      by_contra hiB
      exact (mem_filter.1 hi).2 (by simp [secretShare, hiB])
  · intro h y s s' c c' h1 h2
    -- More than `t` players show true shares of both dealers.
    have hS : t < #({i | secretShare v s c i = y i ∧ secretShare v s' c' i = y i} : Finset ι) := by
      have h3 := card_filter_add_card_filter_not (s := (univ : Finset ι))
        fun i => secretShare v s c i = y i ∧ secretShare v s' c' i = y i
      have h4 : #({i | ¬ (secretShare v s c i = y i ∧ secretShare v s' c' i = y i)} : Finset ι) ≤
          2 * t := by
        refine (card_le_card fun i hi => ?_).trans ((card_union_le _ _).trans
          ((add_le_add h1 h2).trans_eq (two_mul t).symm))
        rw [mem_union, mem_filter, mem_filter]
        exact (not_and_or.1 (mem_filter.1 hi).2).imp (fun h => ⟨mem_univ i, h⟩)
          fun h => ⟨mem_univ i, h⟩
      rw [card_univ] at h3
      omega
    refine (sum_revealWeight_mul_secretShare hv hS s c).symm.trans
      ((sum_congr rfl fun i hi => ?_).trans (sum_revealWeight_mul_secretShare hv hS s' c'))
    rw [(mem_filter.1 hi).2.1, (mem_filter.1 hi).2.2]

end

end GameTheoryLib
