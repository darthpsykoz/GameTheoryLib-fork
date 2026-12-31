module

public import GameTheoryLib.Information.Communication.SecretSharing
public import Mathlib.Data.Fintype.EquivFin

import Mathlib.FieldTheory.Finite.Polynomial
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# Computing with secret numbers

Each of `n` players has a secret number. The players want to know the value of a function of all
numbers, but they do not want to tell their own number. With a mediator, this is easy: each player
tells the number to the mediator, and the mediator only tells the result.

This file shows that the players can also do this without a mediator, by private messages. All
players follow the rules, but afterwards some of them can put together everything they have seen. If
such a group has at most `t` players, and if there are more than `2 * t` players, then the group
learns nothing except its own results.

The players compute step by step. All numbers in between are shared secrets, as in `SecretSharing`.

- To add two shared secrets, each player adds the own shares.
- To multiply two shared secrets, each player multiplies the own shares, and then shares the result
  as a new secret. The new shares are sums of these shares with fixed weights.
- At the end, all players send their shares of the result to the player who may know it.
-/

namespace GameTheoryLib

open Finset

public section

universe u

/-- A formula with sums and products. The number `input j` is the secret number of player `j`. -/
inductive Formula (ι F : Type u) : Type u
  /-- The secret number of a player. -/
  | input (j : ι)
  /-- A number that everybody knows. -/
  | const (a : F)
  /-- A sum. -/
  | add (e f : Formula ι F)
  /-- A product. -/
  | mul (e f : Formula ι F)

namespace Formula

variable {ι F : Type u} [Field F]

/-- The value of a formula for the secret numbers `x`. -/
@[expose]
def eval (x : ι → F) : Formula ι F → F
  | input j => x j
  | const a => a
  | add e f => e.eval x + f.eval x
  | mul e f => e.eval x * f.eval x

/-- The random choices of all players. For a secret number, its owner makes the choices of a dealer.
For a product, each player is once a dealer. -/
@[expose]
def Choices (t : ℕ) : Formula ι F → Type u
  | input _ => Fin t → F
  | const _ => PUnit
  | add e f => Choices t e × Choices t f
  | mul e f => Choices t e × Choices t f × (ι → Fin t → F)

/-- What one player sees. For a secret number, this is the own choice, if the player is the owner,
and the own share. For a product, this is the own choice, and one share from each player. -/
@[expose]
def View (t : ℕ) : Formula ι F → Type u
  | input _ => (Fin t → F) × F
  | const _ => PUnit
  | add e f => View t e × View t f
  | mul e f => View t e × View t f × (Fin t → F) × (ι → F)

variable [Fintype ι] [DecidableEq ι] {t : ℕ}

/-- The own share in the value of the formula. Each player can compute it from the own view. -/
@[expose]
noncomputable def ownShare (v : ι → F) : (e : Formula ι F) → e.View t → F
  | input _, w => w.2
  | const a, _ => a
  | add e f, w => ownShare v e w.1 + ownShare v f w.2
  | mul _ _, w => ∑ j, revealWeight v univ j * w.2.2.2 j

/-- **The protocol.** This is what player `i` sees if the secret numbers are `x` and the random
choices are `r`. In a product, player `j` multiplies the own shares of both factors and shares the
result as a new secret.

Reference: Linial, *Game-Theoretic Aspects of Computing*, in *Handbook of Game Theory* 2 (1994),
§3.3 (Ben-Or, Goldwasser and Wigderson). -/
@[expose]
noncomputable def view (v x : ι → F) : (e : Formula ι F) → e.Choices t → ι → e.View t
  | input j, c, i => (if i = j then c else 0, secretShare v (x j) c i)
  | const _, _, _ => PUnit.unit
  | add e f, r, i => (view v x e r.1 i, view v x f r.2 i)
  | mul e f, r, i => (view v x e r.1 i, view v x f r.2.1 i, r.2.2 i, fun j =>
      secretShare v (ownShare v e (view v x e r.1 j) * ownShare v f (view v x f r.2.1 j))
        (r.2.2 j) i)

/-- The own shares are always shares of the true value. -/
theorem exists_ownShare_eq {v : ι → F} (hv : Function.Injective v) (ht : 2 * t < Fintype.card ι)
    (x : ι → F) (e : Formula ι F) (r : e.Choices t) :
    ∃ c : Fin t → F, ∀ i, ownShare v e (view v x e r i) = secretShare v (e.eval x) c i := by
  induction e with
  | input j => exact ⟨r, fun i => rfl⟩
  | const a => exact ⟨0, fun i => by simp [ownShare, eval, secretShare]⟩
  | add e f he hf =>
    obtain ⟨c, hc⟩ := he r.1
    obtain ⟨c', hc'⟩ := hf r.2
    refine ⟨c + c', fun i => ?_⟩
    simp only [ownShare, view, hc, hc', eval, secretShare, Pi.add_apply, add_mul, sum_add_distrib]
    ring
  | mul e f he hf =>
    obtain ⟨c, hc⟩ := he r.1
    obtain ⟨c', hc'⟩ := hf r.2.1
    refine ⟨fun k => ∑ j, revealWeight v univ j * r.2.2 j k, fun i => ?_⟩
    have h := sum_revealWeight_mul_secretShare_mul hv (S := univ) (by rwa [card_univ])
      (e.eval x) (f.eval x) c c'
    simp only [ownShare, view, hc, hc', eval]
    rw [← h]
    simp only [secretShare, mul_add, sum_add_distrib, sum_mul, mul_sum]
    rw [sum_comm (s := (univ : Finset (Fin t)))]
    simp only [mul_assoc]

/-- The players in `T` see the same for the secret numbers `x` and `x'`, after a one-to-one change
of the random choices. The shares of the players in the larger group `U` also stay the same. -/
theorem exists_equiv_view_eq {v : ι → F} (hv : Function.Injective v) (hv0 : ∀ i, v i ≠ 0)
    {T U : Finset ι} (hTU : T ⊆ U) (hU : #U ≤ t) {x x' : ι → F} (hx : ∀ i ∈ T, x i = x' i)
    (e : Formula ι F) :
    ∃ φ : e.Choices t ≃ e.Choices t, ∀ r,
      (∀ i ∈ T, view v x' e (φ r) i = view v x e r i) ∧
        ∀ i ∈ U, ownShare v e (view v x' e (φ r) i) = ownShare v e (view v x e r i) := by
  induction e with
  | input j =>
    by_cases hj : j ∈ T
    · have h (r : (input j).Choices t) (i : ι) :
          view v x' (input j) r i = view v x (input j) r i := by
        rw [view, view, hx j hj]
      exact ⟨Equiv.refl _, fun r => ⟨fun i _ => h r i, fun i _ => by rw [Equiv.refl_apply, h]⟩⟩
    · obtain ⟨d, hd⟩ := exists_equiv_secretShare_eq hv hv0 hU (x j) (x' j)
      refine ⟨(Equiv.addRight d : (Fin t → F) ≃ (Fin t → F)), fun r =>
        ⟨fun i hi => ?_, fun i hi => hd r i hi⟩⟩
      have hij : i ≠ j := fun h => hj (h ▸ hi)
      exact Prod.ext (by simp [view, hij]) (hd r i (hTU hi))
  | const a => exact ⟨Equiv.refl _, fun r => ⟨fun i _ => rfl, fun i _ => rfl⟩⟩
  | add e f he hf =>
    obtain ⟨φ, hφ⟩ := he
    obtain ⟨ψ, hψ⟩ := hf
    exact ⟨Equiv.prodCongr φ ψ, fun r =>
      ⟨fun i hi => Prod.ext ((hφ r.1).1 i hi) ((hψ r.2).1 i hi),
        fun i hi => congrArg₂ (· + ·) ((hφ r.1).2 i hi) ((hψ r.2).2 i hi)⟩⟩
  | mul e f he hf =>
    obtain ⟨φ, hφ⟩ := he
    obtain ⟨ψ, hψ⟩ := hf
    -- The product of the own shares of player `j`.
    let g (x : ι → F) (r : e.Choices t) (r' : f.Choices t) (j : ι) : F :=
      ownShare v e (view v x e r j) * ownShare v f (view v x f r' j)
    -- The players outside of `T` change their choices, and this hides the change of the products.
    have hd (r : e.Choices t) (r' : f.Choices t) (j : ι) : ∃ d : Fin t → F, (j ∈ T → d = 0) ∧
        ∀ c, ∀ i ∈ U, secretShare v (g x' (φ r) (ψ r') j) (c + d) i =
          secretShare v (g x r r' j) c i := by
      by_cases hj : j ∈ T
      · refine ⟨0, fun _ => rfl, fun c i _ => ?_⟩
        have : g x' (φ r) (ψ r') j = g x r r' j :=
          congrArg₂ (· * ·) ((hφ r).2 j (hTU hj)) ((hψ r').2 j (hTU hj))
        rw [this, add_zero]
      · obtain ⟨d, hd⟩ := exists_equiv_secretShare_eq hv hv0 hU (g x r r' j)
          (g x' (φ r) (ψ r') j)
        exact ⟨d, fun h => absurd h hj, hd⟩
    choose d hd0 hd using hd
    let χ : (mul e f).Choices t ≃ (mul e f).Choices t :=
      { toFun := fun r => (φ r.1, ψ r.2.1, fun j => r.2.2 j + d r.1 r.2.1 j)
        invFun := fun r => (φ.symm r.1, ψ.symm r.2.1,
          fun j => r.2.2 j - d (φ.symm r.1) (ψ.symm r.2.1) j)
        left_inv := fun r => by
          change (_, _, _) = (r.1, r.2.1, r.2.2)
          simp
        right_inv := fun r => by
          change (_, _, _) = (r.1, r.2.1, r.2.2)
          simp }
    have hrec (r : (mul e f).Choices t) (i : ι) (hi : i ∈ U) :
        (view v x' (mul e f) (χ r) i).2.2.2 = (view v x (mul e f) r i).2.2.2 :=
      funext fun j => hd r.1 r.2.1 j (r.2.2 j) i hi
    refine ⟨χ, fun r => ⟨fun i hi => ?_, fun i hi => ?_⟩⟩
    · refine Prod.ext ((hφ r.1).1 i hi) (Prod.ext ((hψ r.2.1).1 i hi) (Prod.ext ?_ ?_))
      · change r.2.2 i + d r.1 r.2.1 i = r.2.2 i
        rw [hd0 r.1 r.2.1 i hi, add_zero]
      · exact hrec r i (hTU hi)
    · exact sum_congr rfl fun j _ => by rw [hrec r i hi]

omit [Fintype ι] [DecidableEq ι] in
/-- Over a finite field, each function is the value of a formula. -/
theorem exists_eval_eq [Finite ι] [Finite F] (f : (ι → F) → F) :
    ∃ e : Formula ι F, ∀ x, e.eval x = f x := by
  have := Fintype.ofFinite F
  obtain ⟨p, hp⟩ : ∃ p : MvPolynomial ι F, ∀ x, MvPolynomial.eval x p = f x := by
    have hf : f ∈ (MvPolynomial.restrictDegree ι F (Fintype.card F - 1)).map
        (MvPolynomial.evalₗ F ι) := by
      rw [MvPolynomial.map_restrict_dom_evalₗ]
      exact Submodule.mem_top
    obtain ⟨p, -, hp⟩ := hf
    exact ⟨p, fun x => congrFun hp x⟩
  obtain ⟨e, he⟩ : ∃ e : Formula ι F, ∀ x, e.eval x = MvPolynomial.eval x p := by
    clear hp
    induction p using MvPolynomial.induction_on with
    | C a => exact ⟨const a, fun x => by simp [eval]⟩
    | add p q hp hq =>
      obtain ⟨e, he⟩ := hp
      obtain ⟨e', he'⟩ := hq
      exact ⟨add e e', fun x => by simp [eval, he, he']⟩
    | mul_X p i hp =>
      obtain ⟨e, he⟩ := hp
      exact ⟨mul e (input i), fun x => by simp [eval, he]⟩
  exact ⟨e, fun x => (he x).trans (hp x)⟩

end Formula

/-! ### The whole computation -/

section PrivateComputation

variable {ι F : Type u} [Field F] [Fintype ι] [DecidableEq ι] {t : ℕ}

/-- Everything that player `i` sees if the players compute the formula `e k` for each player `k`:
the own secret number, the views in all computations, and at the end all shares of the own
result. -/
@[expose]
noncomputable def finalView (v : ι → F) (e : ι → Formula ι F) (x : ι → F)
    (r : ∀ k, (e k).Choices t) (i : ι) : F × (∀ k, (e k).View t) × (ι → F) :=
  (x i, fun k => (e k).view v x (r k) i, fun j => (e i).ownShare v ((e i).view v x (r i) j))

/-- **The result is right.** At the end, each player can compute the own result from the shares.

Reference: Linial, *Game-Theoretic Aspects of Computing*, in *Handbook of Game Theory* 2 (1994),
§3.3. -/
theorem sum_revealWeight_mul_finalView {v : ι → F} (hv : Function.Injective v)
    (ht : 2 * t < Fintype.card ι) (e : ι → Formula ι F) (x : ι → F) (r : ∀ k, (e k).Choices t)
    (i : ι) : ∑ j, revealWeight v univ j * (finalView v e x r i).2.2 j = (e i).eval x := by
  obtain ⟨c, hc⟩ := (e i).exists_ownShare_eq hv ht x (r i)
  simp only [finalView, hc]
  exact sum_revealWeight_mul_secretShare hv (by rw [card_univ]; omega) _ _

/-- **A few players learn nothing else.** Let the group `T` have at most `t` of more than `2 * t`
players. Let `x` and `x'` be two lists of secret numbers such that the players in `T` have the same
numbers and the same results. Then there is a one-to-one map between the random choices such that
`T` sees the same. So everything that `T` sees has the same probability for `x` and `x'`.

Reference: Linial, *Game-Theoretic Aspects of Computing*, in *Handbook of Game Theory* 2 (1994),
Theorem 3.5, the first part (Ben-Or, Goldwasser and Wigderson; Chaum, Crépeau and Damgård). -/
theorem exists_equiv_finalView_eq {v : ι → F} (hv : Function.Injective v) (hv0 : ∀ i, v i ≠ 0)
    (ht : 2 * t < Fintype.card ι) (e : ι → Formula ι F) {T : Finset ι} (hT : #T ≤ t)
    {x x' : ι → F} (hx : ∀ i ∈ T, x i = x' i) (he : ∀ i ∈ T, (e i).eval x = (e i).eval x') :
    ∃ φ : (∀ k, (e k).Choices t) ≃ (∀ k, (e k).Choices t),
      ∀ r, ∀ i ∈ T, finalView v e x' (φ r) i = finalView v e x r i := by
  -- Add players to `T` until there are `t` of them. Their shares and the result fix all shares.
  obtain ⟨U, hTU, -, hU⟩ := exists_subsuperset_card_eq (subset_univ T) hT
    (show t ≤ #(univ : Finset ι) by rw [card_univ]; omega)
  choose φ hφ using fun k => (e k).exists_equiv_view_eq hv hv0 hTU hU.le hx
  refine ⟨Equiv.piCongrRight φ, fun r i hi => ?_⟩
  refine Prod.ext (hx i hi).symm (Prod.ext (funext fun k => (hφ k (r k)).1 i hi) ?_)
  obtain ⟨c, hc⟩ := (e i).exists_ownShare_eq hv ht x (r i)
  obtain ⟨c', hc'⟩ := (e i).exists_ownShare_eq hv ht x' (φ i (r i))
  funext j
  change (e i).ownShare v ((e i).view v x' (φ i (r i)) j) =
    (e i).ownShare v ((e i).view v x (r i) j)
  rw [hc, hc', ← he i hi]
  refine secretShare_eq_of_forall_mem hv hv0 hU.ge (fun l hl => ?_) j
  have := (hφ i (r i)).2 l hl
  rwa [hc, hc', ← he i hi] at this

/-- The number of random choices that lead to the same views is the same for `x` and `x'`. So if the
choices are uniform, then the probabilities are the same. -/
theorem card_finalView_eq {v : ι → F} (hv : Function.Injective v) (hv0 : ∀ i, v i ≠ 0)
    (ht : 2 * t < Fintype.card ι) (e : ι → Formula ι F) {T : Finset ι} (hT : #T ≤ t)
    {x x' : ι → F} (hx : ∀ i ∈ T, x i = x' i) (he : ∀ i ∈ T, (e i).eval x = (e i).eval x')
    (w : ι → F × (∀ k, (e k).View t) × (ι → F)) :
    Nat.card {r : ∀ k, (e k).Choices t // ∀ i ∈ T, finalView v e x r i = w i} =
      Nat.card {r : ∀ k, (e k).Choices t // ∀ i ∈ T, finalView v e x' r i = w i} := by
  obtain ⟨φ, hφ⟩ := exists_equiv_finalView_eq hv hv0 ht e hT hx he
  exact Nat.card_congr (φ.subtypeEquiv fun r => forall₂_congr fun i hi => by rw [hφ r i hi])

/-- **Every function can be computed in private.** Let `f k` be the function that player `k` wants
to know, for more than `2 * t` players and a finite field with more elements than players. Then the
players have formulas such that each player learns the own value, and such that no group of at most
`t` players learns anything else.

Reference: Linial, *Game-Theoretic Aspects of Computing*, in *Handbook of Game Theory* 2 (1994),
Theorem 3.5, the first part (Ben-Or, Goldwasser and Wigderson; Chaum, Crépeau and Damgård). -/
theorem exists_private_computation [Finite F] (hF : Fintype.card ι < Nat.card F)
    (ht : 2 * t < Fintype.card ι) (f : ι → (ι → F) → F) :
    ∃ (v : ι → F) (e : ι → Formula ι F),
      (∀ x (r : ∀ k, (e k).Choices t) i,
        ∑ j, revealWeight v univ j * (finalView v e x r i).2.2 j = f i x) ∧
      ∀ T : Finset ι, #T ≤ t → ∀ x x' : ι → F, (∀ i ∈ T, x i = x' i) →
        (∀ i ∈ T, f i x = f i x') → ∃ φ : (∀ k, (e k).Choices t) ≃ (∀ k, (e k).Choices t),
          ∀ r, ∀ i ∈ T, finalView v e x' (φ r) i = finalView v e x r i := by
  classical
  have := Fintype.ofFinite F
  obtain ⟨v⟩ : Nonempty (ι ↪ {a : F // a ≠ 0}) := by
    refine Function.Embedding.nonempty_of_card_le ?_
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    rw [Nat.card_eq_fintype_card] at hF
    omega
  have hv : Function.Injective fun i => (v i : F) := Subtype.val_injective.comp v.injective
  choose e he using fun k => Formula.exists_eval_eq (f k)
  refine ⟨fun i => v i, e, fun x r i => ?_, fun T hT x x' hx hf => ?_⟩
  · rw [sum_revealWeight_mul_finalView hv ht, he]
  · exact exists_equiv_finalView_eq hv (fun i => (v i).2) ht e hT hx
      fun i hi => by rw [he, he, hf i hi]

end PrivateComputation

end

end GameTheoryLib
