module

public import GameTheoryLib.Coalitional.Assignment

import Mathlib.Tactic.Linarith

/-!
# Prices and honest buyers in assignment games

Each seller has one object, and each buyer wants at most one. The number `a i j` is what the object
of `j` is worth for the buyer `i`, and the sellers do not need their objects.

* At **competitive prices**, each buyer gets the best offer, and only objects without a price stay
  unsold. These prices are exactly the payoffs of the sellers in the core. So they exist, and they
  lead to a best matching.
* In the best payoff for the buyers, each buyer gets the **marginal contribution**: the worth of all
  players minus the worth without this buyer.
* So at the lowest competitive prices, no buyer can gain from a **false report** of the own values.
  With one object, this is the second-price auction.
-/

namespace GameTheoryLib.Assignment

public section

open Finset

variable {P Q : Type*} {a a' : P → Q → ℝ} {M M' : Finset (P × Q)} {x x' : P ⊕ Q → ℝ} {p : Q → ℝ}

/-! ### Competitive prices -/

/-- Prices and a matching of buyers and objects such that nobody wants to change. -/
structure IsCompetitive (a : P → Q → ℝ) (M : Finset (P × Q)) (p : Q → ℝ) : Prop where
  /-- Each buyer gets at most one object, and each object is sold at most once. -/
  isMatching : IsMatching M
  /-- Prices are not negative. -/
  nonneg : ∀ j, 0 ≤ p j
  /-- A buyer with an object does not prefer to have none. -/
  le_value : ∀ i j, (i, j) ∈ M → p j ≤ a i j
  /-- A buyer with an object does not prefer another one. -/
  best : ∀ i j, (i, j) ∈ M → ∀ k, a i k - p k ≤ a i j - p j
  /-- For a buyer without an object, all of them are too expensive. -/
  too_expensive : ∀ i, (∀ j, (i, j) ∉ M) → ∀ j, a i j ≤ p j
  /-- An object that is not sold costs nothing. -/
  unsold : ∀ j, (∀ i, (i, j) ∉ M) → p j = 0

variable [Fintype P] [Fintype Q]

/-- **Competitive prices and stable outcomes.** Prices are competitive for a matching if and only if
they are the payoffs of the sellers in a stable outcome with this matching. -/
theorem isCompetitive_iff : IsCompetitive a M p ↔ ∃ x, IsStable a M x ∧ ∀ j, x (.inr j) = p j := by
  classical
  constructor
  · intro h
    let u (i : P) : ℝ := if hi : ∃ j, (i, j) ∈ M then a i hi.choose - p hi.choose else 0
    have hu {i : P} {j : Q} (hij : (i, j) ∈ M) : u i = a i j - p j := by
      have hi : ∃ j, (i, j) ∈ M := ⟨j, hij⟩
      have he : (i, hi.choose) = (i, j) := h.isMatching.1 hi.choose_spec hij rfl
      simp only [u, dite_eq_left hi]
      rw [show hi.choose = j from congrArg Prod.snd he]
    have hu' {i : P} (hi : ∀ j, (i, j) ∉ M) : u i = 0 :=
      dite_eq_right (not_exists.2 hi)
    refine ⟨Sum.elim u p, (isStable_iff_forall h.isMatching ?_ fun i j => ?_).2
      ⟨fun e he => ?_, fun i hi => hu' hi, h.unsold⟩, fun j => rfl⟩
    · rintro (i | j)
      · by_cases hi : ∃ j, (i, j) ∈ M
        · obtain ⟨j, hij⟩ := hi
          exact (sub_nonneg.2 (h.le_value i j hij)).trans_eq (hu hij).symm
        · exact (hu' (not_exists.1 hi)).ge
      · exact h.nonneg j
    · simp only [Sum.elim_inl, Sum.elim_inr]
      by_cases hi : ∃ j, (i, j) ∈ M
      · obtain ⟨k, hik⟩ := hi
        rw [hu hik]
        linarith [h.best i k hik j]
      · rw [hu' (not_exists.1 hi), zero_add]
        exact h.too_expensive i (not_exists.1 hi) j
    · simp only [Sum.elim_inl, Sum.elim_inr, hu (i := e.1) (j := e.2) he, sub_add_cancel]
  · rintro ⟨x, hx, hp⟩
    obtain ⟨h₁, h₂, h₃⟩ := (isStable_iff_forall hx.isMatching hx.nonneg hx.le).1 hx
    refine ⟨hx.isMatching, fun j => hp j ▸ hx.nonneg _, fun i j hij => ?_, fun i j hij k => ?_,
      fun i hi j => ?_, fun j hj => (hp j).symm.trans (h₃ j hj)⟩
    · have := h₁ _ hij
      dsimp only at this
      linarith [hx.nonneg (.inl i), hp j]
    · have := h₁ _ hij
      dsimp only at this
      linarith [hx.le i k, hp j, hp k]
    · linarith [hx.le i j, h₂ i hi, hp j]

/-- **Competitive prices exist.** The matching is a best one. -/
theorem exists_isCompetitive (a : P → Q → ℝ) :
    ∃ M p, IsCompetitive a M p ∧ earnings a M = (game a).worth univ := by
  obtain ⟨x, hx⟩ := core_nonempty a
  obtain ⟨M, hM, hMa⟩ := (isGreatest_worth a univ).1
  exact ⟨M, _, isCompetitive_iff.2 ⟨x, isStable_iff.2 ⟨hx, hM.1, hMa⟩, fun j => rfl⟩, hMa⟩

/-- **Competitive prices are efficient.** The buyers and objects are matched in the best way. -/
theorem IsCompetitive.earnings_eq (h : IsCompetitive a M p) :
    earnings a M = (game a).worth univ := by
  obtain ⟨x, hx, -⟩ := isCompetitive_iff.1 h
  exact (isStable_iff.1 hx).2.2

/-! ### Marginal contributions -/

omit [Fintype P] [Fintype Q] in
private theorem worth_mono (a : P → Q → ℝ) {S T : Finset (P ⊕ Q)} (h : S ⊆ T) :
    (game a).worth S ≤ (game a).worth T := by
  obtain ⟨M, hM, hMa⟩ := (isGreatest_worth a S).1
  exact hMa.symm.trans_le ((isGreatest_worth a T).2
    ⟨M, ⟨hM.1, fun e he => ⟨h (hM.2 e he).1, h (hM.2 e he).2⟩⟩, rfl⟩)

omit [Fintype P] [Fintype Q] in
/-- One more pair. -/
private theorem add_worth_le [DecidableEq P] [DecidableEq Q] (a : P → Q → ℝ)
    {S : Finset (P ⊕ Q)} {i : P} {j : Q} (hi : .inl i ∈ S) (hj : .inr j ∈ S) :
    a i j + (game a).worth ((S.erase (.inl i)).erase (.inr j)) ≤ (game a).worth S := by
  obtain ⟨M, hM, hMa⟩ := (isGreatest_worth a ((S.erase (.inl i)).erase (.inr j))).1
  have hi' (e : P × Q) (he : e ∈ M) : e.1 ≠ i := fun h => by
    have := (hM.2 e he).1
    simp [h] at this
  have hj' (e : P × Q) (he : e ∈ M) : e.2 ≠ j := fun h => by
    have := (hM.2 e he).2
    simp [h] at this
  have hnot : (i, j) ∉ M := fun h => hi' _ h rfl
  rw [← hMa]
  refine (isGreatest_worth a S).2 ⟨insert (i, j) M, ⟨⟨?_, ?_⟩, ?_⟩, sum_insert hnot⟩
  · rw [coe_insert, Set.injOn_insert (by exact_mod_cast hnot)]
    exact ⟨hM.1.1, fun ⟨e, he, h⟩ => hi' e he h⟩
  · rw [coe_insert, Set.injOn_insert (by exact_mod_cast hnot)]
    exact ⟨hM.1.2, fun ⟨e, he, h⟩ => hj' e he h⟩
  · intro e he
    rcases mem_insert.1 he with rfl | he
    · exact ⟨hi, hj⟩
    · exact ⟨mem_of_mem_erase (mem_of_mem_erase (hM.2 e he).1),
        mem_of_mem_erase (mem_of_mem_erase (hM.2 e he).2)⟩

/-- The player `k` gets the marginal contribution somewhere in the core for the players in `S`. -/
private def GetsMarginal [DecidableEq P] [DecidableEq Q] (a : P → Q → ℝ) (S : Finset (P ⊕ Q))
    (k : P ⊕ Q) : Prop :=
  ∃ x ∈ (game (restrict a S)).core, x k = (game a).worth S - (game a).worth (S.erase k)

private theorem GetsMarginal.swap [DecidableEq P] [DecidableEq Q] {S : Finset (P ⊕ Q)} {k : P ⊕ Q}
    (h : GetsMarginal a S k) :
    GetsMarginal (fun j i => a i j) (S.map (Equiv.sumComm P Q).toEmbedding) k.swap := by
  obtain ⟨x, hx, hk⟩ := h
  have hres : restrict (fun j i => a i j) (S.map (Equiv.sumComm P Q).toEmbedding) =
      fun j i => restrict a S i j := by
    ext j i
    simp only [restrict]
    congr 1
    simp [and_comm]
  have herase : (S.map (Equiv.sumComm P Q).toEmbedding).erase k.swap =
      (S.erase k).map (Equiv.sumComm P Q).toEmbedding := (map_erase _ _ _).symm
  refine ⟨x ∘ Sum.swap, hres ▸ swap_mem_core hx, ?_⟩
  rw [herase, worth_swap, worth_swap, ← hk, Function.comp_apply, Sum.swap_swap]

/-- If the sellers can get their marginal contribution without the buyer `i`, then `i` can get the
own marginal contribution. -/
private theorem getsMarginal_step [DecidableEq P] [DecidableEq Q] (a : P → Q → ℝ)
    {S : Finset (P ⊕ Q)} {i : P} (hi : .inl i ∈ S)
    (h : ∀ j, .inr j ∈ S.erase (.inl i) → GetsMarginal a (S.erase (.inl i)) (.inr j)) :
    GetsMarginal a S (.inl i) := by
  obtain ⟨y, hy, hopt⟩ := exists_sellerOptimal (restrict a (S.erase (.inl i)))
  obtain ⟨hy₀, hya, hsum, hout⟩ := mem_core_restrict_iff.1 hy
  have hmono := worth_mono a (S.erase_subset (.inl i))
  refine ⟨Function.update y (.inl i) ((game a).worth S - (game a).worth (S.erase (.inl i))),
    mem_core_restrict_iff.2 ⟨fun k => ?_, fun i' j hi' hj => ?_, ?_, fun k hk => ?_⟩,
    Function.update_self _ _ _⟩
  · rcases eq_or_ne k (.inl i) with rfl | hk
    · rw [Function.update_self]
      exact sub_nonneg.2 hmono
    · rw [Function.update_of_ne hk]
      exact hy₀ k
  · have hj' : (.inr j : P ⊕ Q) ∈ S.erase (.inl i) := mem_erase.2 ⟨Sum.inr_ne_inl, hj⟩
    rw [Function.update_of_ne (Sum.inr_ne_inl : (.inr j : P ⊕ Q) ≠ .inl i)]
    rcases eq_or_ne i' i with rfl | hne
    · rw [Function.update_self]
      obtain ⟨z, hz, hzj⟩ := h j hj'
      have h₁ := (hopt z hz).1 j
      have h₂ := add_worth_le a hi hj
      linarith
    · have hne' : (.inl i' : P ⊕ Q) ≠ .inl i := fun h => hne (Sum.inl.inj h)
      rw [Function.update_of_ne hne']
      exact hya i' j (mem_erase.2 ⟨hne', hi'⟩) hj'
  · rw [← add_sum_erase _ _ hi, Function.update_self, sum_congr rfl fun k hk =>
      Function.update_of_ne (ne_of_mem_erase hk) _ _, hsum, sub_add_cancel]
  · rw [Function.update_of_ne fun h => hk (by rwa [h])]
    exact hout k fun h => hk (mem_of_mem_erase h)

private theorem getsMarginal [DecidableEq P] [DecidableEq Q] (a : P → Q → ℝ)
    (S : Finset (P ⊕ Q)) : ∀ k ∈ S, GetsMarginal a S k := by
  induction S using Finset.strongInduction with
  | H S ih =>
    rintro (i | j) hk
    · exact getsMarginal_step a hk fun j hj => ih _ (erase_ssubset hk) _ hj
    · have hk' : (.inl j : Q ⊕ P) ∈ S.map (Equiv.sumComm P Q).toEmbedding :=
        mem_map.2 ⟨_, hk, rfl⟩
      have herase : (S.map (Equiv.sumComm P Q).toEmbedding).erase (.inl j) =
          (S.erase (.inr j)).map (Equiv.sumComm P Q).toEmbedding :=
        (map_erase (Equiv.sumComm P Q).toEmbedding S (.inr j)).symm
      have h := getsMarginal_step (fun j i => a i j) hk' fun i hi => by
        rw [herase] at hi ⊢
        obtain ⟨k, hkS, hki⟩ := mem_map.1 hi
        obtain rfl : k = .inl i := by
          rcases k with i' | j' <;> simp_all
        exact (ih _ (erase_ssubset hk) _ hkS).swap
      have h' := h.swap
      rwa [map_map, show (Equiv.sumComm P Q).toEmbedding.trans (Equiv.sumComm Q P).toEmbedding =
        .refl _ by ext k; simp, map_refl] at h'

/-- **Buyers get their marginal contributions.** In the best payoff for the buyers, each buyer gets
the worth of all players minus the worth without this buyer.

Reference: Roth & Sotomayor, *Two-Sided Matching*, in: *Handbook of Game Theory*, vol. 1 (1992),
Lemma 34. -/
theorem IsBuyerOptimal.eq_sub [DecidableEq P] [DecidableEq Q] (hx : IsBuyerOptimal a x) (i : P) :
    x (.inl i) = (game a).worth univ - (game a).worth (univ.erase (.inl i)) := by
  have hres : restrict a univ = a := by
    ext i j
    simp [restrict]
  refine le_antisymm ?_ ?_
  · have h₁ := hx.1.1
    have h₂ := hx.1.2 (univ.erase (.inl i))
    rw [← add_sum_erase _ _ (mem_univ (.inl i))] at h₁
    linarith
  · obtain ⟨y, hy, hyi⟩ := getsMarginal a univ (.inl i) (mem_univ _)
    rw [hres] at hy
    exact hyi.symm.trans_le ((hx.2 y hy).1 i)

/-- **Honest reports.** The buyers report values, and the outcome is a best one for the buyers with
these values. Suppose that only the buyer `i` changes the report from `a` to `a'`. If `i` then gets
the object `j`, then its true value minus the new price is not more than the payoff of `i` with the
honest report. Without an object, `i` gets nothing, which is not better either, because payoffs are
not negative.

Reference: Roth & Sotomayor, *Two-Sided Matching*, in: *Handbook of Game Theory*, vol. 1 (1992),
Theorem 35. -/
theorem IsBuyerOptimal.sub_le {i : P} (h : ∀ k ≠ i, a' k = a k) (hx : IsBuyerOptimal a x)
    (hx' : IsBuyerOptimal a' x') (hM' : IsStable a' M' x') {j : Q} (hij : (i, j) ∈ M') :
    a i j - x' (.inr j) ≤ x (.inl i) := by
  classical
  have hsplit (b : P → Q → ℝ) : earnings b M' = b i j + ∑ e ∈ M'.erase (i, j), b e.1 e.2 :=
    (add_sum_erase _ _ hij).symm
  have hrest : ∑ e ∈ M'.erase (i, j), a' e.1 e.2 = ∑ e ∈ M'.erase (i, j), a e.1 e.2 :=
    sum_congr rfl fun e he => by
      rw [h e.1 fun hi => ne_of_mem_erase he (hM'.isMatching.1 (mem_of_mem_erase he) hij hi)]
  -- The worth without `i` does not depend on the report of `i`.
  have hwithout : (game a').worth (univ.erase (.inl i)) = (game a).worth (univ.erase (.inl i)) := by
    have : Set.EqOn (earnings a') (earnings a) (matchings (univ.erase (.inl i))) := fun N hN =>
      sum_congr rfl fun e he => by
        rw [h e.1 fun hi => by simpa [hi] using (hN.2 e he).1]
    exact congrArg sSup this.image_eq
  have h₁ := hx.eq_sub i
  have h₂ := hx'.eq_sub i
  have h₃ := ((isStable_iff_forall hM'.isMatching hM'.nonneg hM'.le).1 hM').1 _ hij
  have h₄ := (isStable_iff.1 hM').2.2
  have h₅ : earnings a M' ≤ (game a).worth univ :=
    (isGreatest_worth a univ).2 ⟨M', ⟨hM'.isMatching, by simp⟩, rfl⟩
  rw [hsplit] at h₄ h₅
  dsimp only at h₃
  linarith

end

end GameTheoryLib.Assignment
