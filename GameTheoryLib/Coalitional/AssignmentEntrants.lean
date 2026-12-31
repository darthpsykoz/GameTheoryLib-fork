module

public import GameTheoryLib.Coalitional.AssignmentPrices

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Tactic.Linarith

/-!
# New players in an assignment game

A new buyer comes to a market of buyers `P` and sellers `Q`. The buyers are now `Option P`, and
`none` is the new one.

* The best payoff and the worst payoff in the core cannot go down for any seller, and they cannot go
  up for any old buyer. With a new seller, the roles are the other way around.
* If the new buyer is in a pair, then some players can be compared in all stable outcomes. The
  partner of the new buyer cannot lose, the old partner of this seller cannot gain, the next partner
  of that buyer cannot lose, and so on. For these players, the best payoff in one of the two markets
  is the worst payoff in the other one.

The proofs combine a payoff `x` from the old core and a payoff `y` from the new core. If each seller
takes the larger payoff and each old buyer the smaller one, then no pair can earn more. The same
holds for the other choices without the new buyer. The sum of all these payoffs does not change. So
both combinations are in the core of their markets.
-/

namespace GameTheoryLib.Assignment

public section

open Finset

variable {P Q : Type*} {a : Option P → Q → ℝ} {M : Finset (P × Q)} {M' : Finset (Option P × Q)}
  {x : P ⊕ Q → ℝ} {y : Option P ⊕ Q → ℝ}

/-- The market before the new buyer comes. -/
@[expose]
def withoutNew (a : Option P → Q → ℝ) (i : P) (j : Q) : ℝ := a (some i) j

/-- Payoffs for the new market. Each seller takes the larger payoff, each old buyer the smaller
payoff, and the new buyer the only payoff. -/
@[expose]
def sellerJoin (x : P ⊕ Q → ℝ) (y : Option P ⊕ Q → ℝ) : Option P ⊕ Q → ℝ :=
  Sum.elim (fun i => i.elim (y (.inl none)) fun i => min (x (.inl i)) (y (.inl (some i))))
    fun j => max (x (.inr j)) (y (.inr j))

/-- Payoffs for the old market. Each seller takes the smaller payoff, and each buyer the larger
payoff. -/
@[expose]
def sellerMeet (x : P ⊕ Q → ℝ) (y : Option P ⊕ Q → ℝ) : P ⊕ Q → ℝ :=
  Sum.elim (fun i => max (x (.inl i)) (y (.inl (some i)))) fun j => min (x (.inr j)) (y (.inr j))

variable [Fintype P] [Fintype Q]

/-- **Payoffs from two markets.** Take a payoff from the core of the old market and one from the
core of the new market. Then the larger payoffs for the sellers with the smaller payoffs for the
buyers are in the core of the new market, and the other payoffs are in the core of the old
market. -/
theorem sellerJoin_mem_core_and (hx : x ∈ (game (withoutNew a)).core) (hy : y ∈ (game a).core) :
    sellerJoin x y ∈ (game a).core ∧ sellerMeet x y ∈ (game (withoutNew a)).core := by
  obtain ⟨hx₀, hxa, hxs⟩ := mem_core_iff.1 hx
  obtain ⟨hy₀, hya, hys⟩ := mem_core_iff.1 hy
  have hz₀ : ∀ k, 0 ≤ sellerJoin x y k := by
    rintro ((_ | i) | j)
    exacts [hy₀ _, le_min (hx₀ _) (hy₀ _), le_max_of_le_left (hx₀ _)]
  have hw₀ : ∀ k, 0 ≤ sellerMeet x y k := by
    rintro (i | j)
    exacts [le_max_of_le_left (hx₀ _), le_min (hx₀ _) (hy₀ _)]
  have hza (i : Option P) (j : Q) : a i j ≤ sellerJoin x y (.inl i) + sellerJoin x y (.inr j) := by
    have h₁ := le_max_left (x (.inr j)) (y (.inr j))
    have h₂ := le_max_right (x (.inr j)) (y (.inr j))
    have h₃ := hya i j
    rcases i with _ | i
    · simp only [sellerJoin, Sum.elim_inl, Sum.elim_inr, Option.elim_none]
      linarith
    · have h₄ : a (some i) j ≤ _ := hxa i j
      simp only [sellerJoin, Sum.elim_inl, Sum.elim_inr, Option.elim_some]
      rcases min_choice (x (.inl i)) (y (.inl (some i))) with h | h <;> rw [h] <;> linarith
  have hwa (i : P) (j : Q) :
      withoutNew a i j ≤ sellerMeet x y (.inl i) + sellerMeet x y (.inr j) := by
    have h₁ := le_max_left (x (.inl i)) (y (.inl (some i)))
    have h₂ := le_max_right (x (.inl i)) (y (.inl (some i)))
    have h₃ := hxa i j
    have h₄ : withoutNew a i j ≤ _ := hya (some i) j
    simp only [sellerMeet, Sum.elim_inl, Sum.elim_inr]
    rcases min_choice (x (.inr j)) (y (.inr j)) with h | h <;> rw [h] <;> linarith
  have hz := worth_le_sum (S := univ) hz₀ fun i j _ _ => hza i j
  have hw := worth_le_sum (S := univ) hw₀ fun i j _ _ => hwa i j
  have hsum : ∑ k, sellerJoin x y k + ∑ k, sellerMeet x y k = ∑ k, x k + ∑ k, y k := by
    have h₁ : ∑ i, min (x (.inl i)) (y (.inl (some i))) +
        ∑ i, max (x (.inl i)) (y (.inl (some i))) = ∑ i, x (.inl i) + ∑ i, y (.inl (some i)) := by
      simp only [← sum_add_distrib, min_add_max]
    have h₂ : ∑ j, max (x (.inr j)) (y (.inr j)) + ∑ j, min (x (.inr j)) (y (.inr j)) =
        ∑ j, x (.inr j) + ∑ j, y (.inr j) := by
      simp only [← sum_add_distrib, max_add_min]
    simp only [sellerJoin, sellerMeet, Fintype.sum_sum_type, Fintype.sum_option, Sum.elim_inl,
      Sum.elim_inr, Option.elim_none, Option.elim_some]
    linarith
  exact ⟨mem_core_iff.2 ⟨hz₀, hza, by linarith⟩, mem_core_iff.2 ⟨hw₀, hwa, by linarith⟩⟩

/-- **More buyers are good for the sellers.** In the best outcome for the buyers, a new buyer cannot
lower the payoff of a seller, and cannot raise the payoff of an old buyer.

Reference: Roth & Sotomayor, *Two-Sided Matching*, in: *Handbook of Game Theory*, vol. 1 (1992),
§4.3. The source states this without a proof. -/
theorem IsBuyerOptimal.compare_new (hx : IsBuyerOptimal (withoutNew a) x)
    (hy : IsBuyerOptimal a y) :
    (∀ j, x (.inr j) ≤ y (.inr j)) ∧ ∀ i, y (.inl (some i)) ≤ x (.inl i) := by
  have h := hx.2 _ (sellerJoin_mem_core_and hx.1 hy.1).2
  exact ⟨fun j => (h.2 j).trans (min_le_right _ _), fun i => (le_max_right _ _).trans (h.1 i)⟩

/-- The best payoff in the core for all sellers, which is the worst one for all buyers.

Reference: Roth & Sotomayor, *Two-Sided Matching*, in: *Handbook of Game Theory*, vol. 1 (1992),
Theorem 12. -/
@[expose]
def IsSellerOptimal {P : Type*} [Fintype P] (a : P → Q → ℝ) (x : P ⊕ Q → ℝ) : Prop :=
  x ∈ (game a).core ∧ ∀ y ∈ (game a).core,
    (∀ j, y (.inr j) ≤ x (.inr j)) ∧ ∀ i, x (.inl i) ≤ y (.inl i)

/-- In the best outcome for the sellers, a new buyer cannot lower the payoff of a seller, and cannot
raise the payoff of an old buyer.

Reference: Roth & Sotomayor, *Two-Sided Matching*, in: *Handbook of Game Theory*, vol. 1 (1992),
§4.3. The source states this without a proof. -/
theorem IsSellerOptimal.compare_new (hx : IsSellerOptimal (withoutNew a) x)
    (hy : IsSellerOptimal a y) :
    (∀ j, x (.inr j) ≤ y (.inr j)) ∧ ∀ i, y (.inl (some i)) ≤ x (.inl i) := by
  have h := hy.2 _ (sellerJoin_mem_core_and hx.1 hy.1).1
  exact ⟨fun j => (le_max_left _ _).trans (h.1 j), fun i => (h.2 (some i)).trans (min_le_left _ _)⟩

/-- The two groups can change their roles. -/
theorem isBuyerOptimal_swap_iff {P : Type*} [Fintype P] {a : P → Q → ℝ} {x : P ⊕ Q → ℝ} :
    IsBuyerOptimal (fun j i => a i j) (x ∘ Sum.swap) ↔ IsSellerOptimal a x := by
  constructor
  · rintro ⟨hx, h⟩
    exact ⟨by simpa [Function.comp_def] using swap_mem_core hx, fun y hy => h _ (swap_mem_core hy)⟩
  · rintro ⟨hx, h⟩
    refine ⟨swap_mem_core hx, fun y hy => ?_⟩
    exact h (y ∘ Sum.swap) (swap_mem_core hy)

/-- The two groups can change their roles. -/
theorem isSellerOptimal_swap_iff {P : Type*} [Fintype P] {a : P → Q → ℝ} {x : P ⊕ Q → ℝ} :
    IsSellerOptimal (fun j i => a i j) (x ∘ Sum.swap) ↔ IsBuyerOptimal a x := by
  rw [← isBuyerOptimal_swap_iff]
  simp [Function.comp_def]

/-- **More sellers are good for the buyers.** In the best outcome for the buyers, a new seller
cannot lower the payoff of a buyer, and cannot raise the payoff of an old seller.

Reference: Roth & Sotomayor, *Two-Sided Matching*, in: *Handbook of Game Theory*, vol. 1 (1992),
§4.3. The source states this without a proof. -/
theorem IsBuyerOptimal.compare_new_seller {b : P → Option Q → ℝ} {y : P ⊕ Option Q → ℝ}
    (hx : IsBuyerOptimal (fun i j => b i (some j)) x) (hy : IsBuyerOptimal b y) :
    (∀ i, x (.inl i) ≤ y (.inl i)) ∧ ∀ j, y (.inr (some j)) ≤ x (.inr j) :=
  IsSellerOptimal.compare_new (a := fun j i => b i j) (isSellerOptimal_swap_iff.2 hx)
    (isSellerOptimal_swap_iff.2 hy)

/-! ### Comparing all stable outcomes -/

/-- The players that a new buyer affects: the partner of the new buyer, the old partner of an
affected seller, and the new partner of an affected buyer. Here `M` is the old matching, and
`M'` the new one. -/
inductive IsAffected (M : Finset (P × Q)) (M' : Finset (Option P × Q)) : P ⊕ Q → Prop
  /-- The partner of the new buyer. -/
  | first {j : Q} : (none, j) ∈ M' → IsAffected M M' (.inr j)
  /-- A buyer whose old partner is affected. -/
  | buyer {i : P} {j : Q} : IsAffected M M' (.inr j) → (i, j) ∈ M → IsAffected M M' (.inl i)
  /-- A seller whose new partner is affected. -/
  | seller {i : P} {j : Q} : IsAffected M M' (.inl i) → (some i, j) ∈ M' → IsAffected M M' (.inr j)

private theorem IsStable.pair_eq {P : Type*} [Fintype P] {a : P → Q → ℝ} {M : Finset (P × Q)}
    {x z : P ⊕ Q → ℝ} (hx : IsStable a M x) (hz : z ∈ (game a).core) {i : P} {j : Q}
    (h : (i, j) ∈ M) : z (.inl i) + z (.inr j) = a i j := by
  have hz' : IsStable a M z := isStable_iff.2 ⟨hz, (isStable_iff.1 hx).2⟩
  exact ((isStable_iff_forall hz'.isMatching hz'.nonneg hz'.le).1 hz').1 _ h

/-- **Strong dominance.** In all stable outcomes of the new market, affected sellers get at least as
much as in all stable outcomes of the old market, and affected buyers get at most as much.

Reference: Roth & Sotomayor, *Two-Sided Matching*, in: *Handbook of Game Theory*, vol. 1 (1992),
Theorem 28. The source states this without a proof. -/
theorem IsAffected.compare (hM : IsStable (withoutNew a) M x) (hM' : IsStable a M' y)
    {k : P ⊕ Q} (hk : IsAffected M M' k) :
    Sum.elim (fun i => y (.inl (some i)) ≤ x (.inl i)) (fun j => x (.inr j) ≤ y (.inr j)) k := by
  obtain ⟨hz, hw⟩ := sellerJoin_mem_core_and (isStable_iff.1 hM).1 (isStable_iff.1 hM').1
  induction hk with
  | first h =>
    have h₁ := hM'.pair_eq hz h
    have h₂ := hM'.pair_eq (isStable_iff.1 hM').1 h
    simp only [sellerJoin, Sum.elim_inl, Sum.elim_inr, Option.elim_none] at h₁ ⊢
    exact max_eq_right_iff.1 (by linarith)
  | buyer _ h ih =>
    have h₁ := hM.pair_eq hw h
    have h₂ := hM.pair_eq (isStable_iff.1 hM).1 h
    simp only [sellerMeet, Sum.elim_inl, Sum.elim_inr] at h₁ ih ⊢
    rw [min_eq_left ih] at h₁
    exact max_eq_left_iff.1 (by linarith)
  | seller _ h ih =>
    have h₁ := hM'.pair_eq hz h
    have h₂ := hM'.pair_eq (isStable_iff.1 hM').1 h
    simp only [sellerJoin, Sum.elim_inl, Sum.elim_inr, Option.elim_some] at h₁ ih ⊢
    rw [min_eq_right ih] at h₁
    exact max_eq_right_iff.1 (by linarith)

omit [Fintype P] [Fintype Q] in
/-- The object that the new buyer gets cannot become cheaper.

Reference: Roth & Sotomayor, *Two-Sided Matching*, in: *Handbook of Game Theory*, vol. 1 (1992),
Theorem 28. -/
theorem IsCompetitive.le_of_new [Finite P] [Finite Q] {p p' : Q → ℝ}
    (h : IsCompetitive (withoutNew a) M p)
    (h' : IsCompetitive a M' p') {j : Q} (hj : (none, j) ∈ M') : p j ≤ p' j := by
  let := Fintype.ofFinite P
  let := Fintype.ofFinite Q
  obtain ⟨x, hx, hp⟩ := isCompetitive_iff.1 h
  obtain ⟨y, hy, hp'⟩ := isCompetitive_iff.1 h'
  rw [← hp, ← hp']
  exact (IsAffected.first hj).compare hx hy

private theorem IsSellerOptimal.le_of_new (hx : IsSellerOptimal (withoutNew a) x)
    (hy : IsBuyerOptimal a y) (hM' : IsStable a M' y)
    {j : Q} (hj : (none, j) ∈ M') : y (.inr j) ≤ x (.inr j) := by
  classical
  obtain ⟨hx₀, hxa, hxs⟩ := mem_core_iff.1 hx.1
  obtain ⟨hy₀, hya, hys⟩ := mem_core_iff.1 hy.1
  have h₁ := hM'.pair_eq hy.1 hj
  -- The new buyer and the partner get their marginal contributions.
  have h₂ := hy.eq_sub none
  have hx' := isBuyerOptimal_swap_iff.2 hx
  have h₃ : x (.inr j) = _ := hx'.eq_sub j
  -- Bound the worths without them by the payoffs in the other market.
  have h₄ := worth_le_sum (a := a) (S := univ.erase (.inl none))
    (x := Sum.elim (fun i => i.elim 0 fun i => x (.inl i)) fun j => x (.inr j)) (by
      rintro ((_ | i) | j)
      exacts [le_rfl, hx₀ _, hx₀ _]) (by
      rintro (_ | i) j hi -
      · simp at hi
      · exact hxa i j)
  have h₅ := worth_le_sum (a := fun j i => withoutNew a i j) (S := univ.erase (.inl j))
    (x := Sum.elim (fun j => y (.inr j)) fun i => y (.inl (some i))) (by
      rintro (j | i)
      exacts [hy₀ _, hy₀ _]) fun j i _ _ => (hya (some i) j).trans_eq (add_comm _ _)
  rw [sum_erase_eq_sub (mem_univ _)] at h₄ h₅
  have h₆ := (mem_core_iff.1 hx'.1).2.2
  simp only [Fintype.sum_sum_type, Fintype.sum_option, Sum.elim_inl, Sum.elim_inr,
    Option.elim_none, Option.elim_some, Function.comp_apply, Sum.swap_inl, Sum.swap_inr]
    at hxs hys h₄ h₅ h₆
  linarith

/-- **How far the core moves.** For an affected player, the best payoff in one market is the worst
payoff in the other one.

Reference: Roth & Sotomayor, *Two-Sided Matching*, in: *Handbook of Game Theory*, vol. 1 (1992),
Corollary 29. The source states this without a proof. -/
theorem IsAffected.eq (hx : IsSellerOptimal (withoutNew a) x) (hy : IsBuyerOptimal a y)
    (hM : IsStable (withoutNew a) M x) (hM' : IsStable a M' y) {k : P ⊕ Q}
    (hk : IsAffected M M' k) :
    Sum.elim (fun i => y (.inl (some i)) = x (.inl i)) (fun j => y (.inr j) = x (.inr j)) k := by
  classical
  have hle := fun k (hk : IsAffected M M' k) => hk.compare hM hM'
  induction hk with
  | first h => exact (hx.le_of_new hy hM' h).antisymm (hle _ (.first h))
  | @buyer i j hk h ih =>
    have h₁ := hM.pair_eq hx.1 h
    have h₂ : withoutNew a i j ≤ _ := hM'.le (some i) j
    have h₃ := hle _ (.buyer hk h)
    simp only [Sum.elim_inl, Sum.elim_inr] at ih h₃ ⊢
    linarith
  | @seller i j hk h ih =>
    have h₁ := hM'.pair_eq hy.1 h
    have h₂ : a (some i) j ≤ _ := hM.le i j
    have h₃ := hle _ (.seller hk h)
    simp only [Sum.elim_inl, Sum.elim_inr] at ih h₃ ⊢
    linarith

end

end GameTheoryLib.Assignment
