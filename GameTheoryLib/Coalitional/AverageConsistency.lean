module

public import GameTheoryLib.Coalitional.ConsistentValue
public import Mathlib.Data.Nat.Choose.Basic

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The consistent value is consistent on average

Some players leave, and every coalition of the other players can still work with them, if it pays
them by the rule. This is the *reduced game* of Hart and Mas-Colell. If utility is transferable and
the rule is the Shapley value, then nobody gets another payoff in the reduced game.

In a hyperplane game, the consistent value can change. But the average over all reduced games with
the same number of players does not change (`sum_consistentValue_reduced`).

The consistent value is the only rule that is efficient, symmetric, covariant, and consistent on
average (`satisfiesAverageAxioms_iff`).
-/

namespace GameTheoryLib

open Finset

namespace HyperplaneGame

@[expose] public section

variable {N : Type*} [DecidableEq N]

/-- The **reduced game**, in which the players in `C` are outside. A coalition `T` works with them
and pays them according to the rule `φ`. Here `φ G S` are the payoffs in the game of the players in
`S`. -/
noncomputable def reduced (φ : HyperplaneGame N → Finset N → N → ℝ) (G : HyperplaneGame N)
    (C : Finset N) : HyperplaneGame N where
  weight T := G.weight (T ∪ C)
  worth T := G.worth (T ∪ C) - ∑ j ∈ C, G.weight (T ∪ C) j * φ G (T ∪ C) j
  weight_pos _ _ hi := G.weight_pos _ _ (mem_union_left _ hi)

/-- The game after each player `i` changes the unit and the origin of the payoffs to
`c i * x i + a i`. -/
noncomputable def affine (G : HyperplaneGame N) (c a : N → ℝ) (hc : ∀ i, 0 < c i) :
    HyperplaneGame N where
  weight S i := G.weight S i / c i
  worth S := G.worth S + ∑ i ∈ S, G.weight S i / c i * a i
  weight_pos S i hi := div_pos (G.weight_pos S i hi) (hc i)

/-- Two players are **substitutes** among the players in `U` if nothing changes when they exchange
their roles and their payoffs.

Reference: McLean, *Values of Non-Transferable Utility Games*, in: Handbook of Game Theory 3 (2002),
§8.3. The chapter only asks this for coalitions that contain one of the two players. Then the
consistent value does not have to be symmetric, see `Examples.CoinExchange`. -/
def AreSubstitutes (G : HyperplaneGame N) (U : Finset N) (i j : N) : Prop :=
  ∀ S ⊆ U, ∀ x, x ∘ Equiv.swap i j ∈ G.feasible (S.map (Equiv.swap i j).toEmbedding) ↔
    x ∈ G.feasible S

/-- The properties of the consistent value in the theorem of Maschler and Owen, and of Orshan. The
rule `φ` gives the payoffs `φ G S` in the game of the players in `S`.

Reference: McLean, *Values of Non-Transferable Utility Games*, in: Handbook of Game Theory 3 (2002),
Theorem 8.3.3, with the corrected notion of substitutes. -/
structure SatisfiesAverageAxioms (φ : HyperplaneGame N → Finset N → N → ℝ) : Prop where
  /-- Nothing is wasted. -/
  efficient : ∀ G S, S.Nonempty → ∑ i ∈ S, G.weight S i * φ G S i = G.worth S
  /-- Substitutes get the same. -/
  symmetric : ∀ G S, ∀ i ∈ S, ∀ j ∈ S, G.AreSubstitutes S i j → φ G S i = φ G S j
  /-- The units and the origins of the payoffs do not matter. -/
  covariant : ∀ G c a hc S, ∀ i ∈ S, φ (G.affine c a hc) S i = c i * φ G S i + a i
  /-- A player gets the average of the payoffs in all reduced games. -/
  globallyConsistent : ∀ G U, ∀ i ∈ U, ∑ S ∈ U.powerset with i ∈ S, φ (reduced φ G (U \ S)) S i =
    2 ^ (U.card - 1) * φ G U i

end

variable {N : Type*} [DecidableEq N] {G : HyperplaneGame N} {S U : Finset N} {i j : N}

/-! ### The average over reduced games -/

private theorem sum_powersetCard_succ (A : Finset N) (n : ℕ) (f : N → Finset N → ℝ) :
    ∑ T ∈ A.powersetCard (n + 1), ∑ j ∈ T, f j T =
      ∑ j ∈ A, ∑ T ∈ (A.erase j).powersetCard n, f j (insert j T) := by
  rw [sum_sigma', sum_sigma']
  refine sum_bij' (fun p _ => ⟨p.2, p.1.erase p.2⟩) (fun p _ => ⟨insert p.1 p.2, p.1⟩)
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨T, j⟩ h
    simp only [mem_sigma, mem_powersetCard] at h ⊢
    obtain ⟨⟨hT, hn⟩, hj⟩ := h
    exact ⟨hT hj, erase_subset_erase _ hT, by rw [card_erase_of_mem hj, hn, Nat.add_sub_cancel]⟩
  · rintro ⟨j, T⟩ h
    simp only [mem_sigma, mem_powersetCard] at h ⊢
    obtain ⟨hj, hT, hn⟩ := h
    have hjT : j ∉ T := fun h => notMem_erase _ _ (hT h)
    exact ⟨⟨insert_subset hj (hT.trans (erase_subset _ _)), by rw [card_insert_of_notMem hjT, hn]⟩,
      mem_insert_self _ _⟩
  · rintro ⟨T, j⟩ h
    simp only [mem_sigma] at h
    simp only [insert_erase h.2]
  · rintro ⟨j, T⟩ h
    simp only [mem_sigma, mem_powersetCard] at h
    have hjT : j ∉ T := fun h' => notMem_erase _ _ (h.2.1 h')
    simp only [erase_insert hjT]
  · rintro ⟨T, j⟩ h
    simp only [mem_sigma] at h
    simp only [insert_erase h.2]

/-- The average over all coalitions with `m` other players. -/
private theorem sum_reduced (G : HyperplaneGame N) (U : Finset N) {i : N} (hi : i ∈ U) (m : ℕ) :
    ∑ T ∈ (U.erase i).powersetCard m,
      (reduced consistentValue G (U.erase i \ T)).consistentValue (insert i T) i =
        ((U.erase i).card.choose m : ℝ) * G.consistentValue U i := by
  induction U using Finset.strongInduction generalizing i m with
  | H U ih =>
    set A := U.erase i with hA
    have hiA : i ∉ A := notMem_erase _ _
    have hw := G.weight_pos U i hi
    have heff := G.sum_weight_mul_consistentValue ⟨i, hi⟩
    rw [← add_sum_erase U _ hi, ← hA] at heff
    -- The recursion in a reduced game.
    have hrec (T : Finset N) (hT : T ∈ A.powersetCard m) :
        ((m : ℝ) + 1) * (reduced consistentValue G (A \ T)).consistentValue (insert i T) i =
          G.consistentValue U i + ∑ j ∈ T, (G.weight U j / G.weight U i *
            (G.consistentValue U j -
              (reduced consistentValue G (A \ T)).consistentValue T j) +
            (reduced consistentValue G (A \ T)).consistentValue (insert i (T.erase j)) i) := by
      obtain ⟨hTA, hm⟩ := mem_powersetCard.1 hT
      have hiT : i ∉ T := fun h => hiA (hTA h)
      have hU : insert i T ∪ A \ T = U := by
        rw [insert_union, union_sdiff_of_subset hTA, insert_erase hi]
      have h := (reduced consistentValue G (A \ T)).card_mul_consistentValue (mem_insert_self i T)
      rw [card_insert_of_notMem hiT, hm, Nat.cast_add, Nat.cast_one, erase_insert hiT] at h
      rw [h, sum_add_distrib, ← add_assoc]
      congr 1
      · have hwt : (reduced consistentValue G (A \ T)).weight (insert i T) = G.weight U := by
          rw [← hU]
          rfl
        have hwo : (reduced consistentValue G (A \ T)).worth (insert i T) =
            G.worth U - ∑ j ∈ A \ T, G.weight U j * G.consistentValue U j := by
          rw [← hU]
          rfl
        rw [marginal, hwt, hwo, erase_insert hiT, div_eq_iff hw.ne',
          add_mul, sum_mul, ← heff, ← sum_sdiff hTA]
        have : ∑ j ∈ T, G.weight U j / G.weight U i * (G.consistentValue U j -
            (reduced consistentValue G (A \ T)).consistentValue T j) * G.weight U i =
            ∑ j ∈ T, (G.weight U j * G.consistentValue U j -
              G.weight U j * (reduced consistentValue G (A \ T)).consistentValue T j) :=
          sum_congr rfl fun j _ => by field_simp
        rw [this, sum_sub_distrib]
        ring
      · exact sum_congr rfl fun j hj => by
          rw [erase_insert_of_ne (ne_of_mem_of_not_mem hj hiT).symm]
    have hm₀ : (m : ℝ) + 1 ≠ 0 := by positivity
    refine mul_left_cancel₀ hm₀ ?_
    rw [mul_sum, sum_congr rfl hrec, sum_add_distrib, sum_const, card_powersetCard, nsmul_eq_mul]
    cases m with
    | zero => simp
    | succ n =>
      rw [sum_powersetCard_succ]
      -- Use the claim for the coalitions without one player.
      have hj (j : N) (hj : j ∈ A) : ∑ T ∈ (A.erase j).powersetCard n,
          (G.weight U j / G.weight U i * (G.consistentValue U j -
              (reduced consistentValue G (A \ insert j T)).consistentValue (insert j T) j) +
            (reduced consistentValue G (A \ insert j T)).consistentValue
              (insert i ((insert j T).erase j)) i) =
          ((A.card - 1).choose n : ℝ) * (G.weight U j / G.weight U i *
            (G.consistentValue U j - G.consistentValue A j) + G.consistentValue (U.erase j) i) := by
        have hjU := mem_of_mem_erase hj
        have hji := ne_of_mem_erase hj
        have h₁ := ih A (erase_ssubset hi) hj n
        have h₂ := ih (U.erase j) (erase_ssubset hjU) (mem_erase.2 ⟨hji.symm, hi⟩) n
        rw [erase_right_comm, ← hA] at h₂
        rw [card_erase_of_mem hj] at h₁ h₂
        have hset (T : Finset N) : A \ insert j T = A.erase j \ T := by
          rw [erase_eq, sdiff_sdiff_left, insert_eq]
        have hT (T : Finset N) (hT : T ∈ (A.erase j).powersetCard n) : (insert j T).erase j = T :=
          erase_insert fun h => notMem_erase _ _ ((mem_powersetCard.1 hT).1 h)
        rw [sum_add_distrib, ← mul_sum, sum_sub_distrib, sum_const, card_powersetCard,
          card_erase_of_mem hj, nsmul_eq_mul, mul_add, ← h₂]
        simp only [hset]
        rw [h₁]
        congr 1
        · ring
        · exact sum_congr rfl fun T h => by rw [hT T h]
      rw [sum_congr rfl hj, ← mul_sum, sum_add_distrib]
      rcases A.eq_empty_or_nonempty with h₀ | h₀
      · simp [h₀]
      have hU := G.card_mul_consistentValue hi
      rw [marginal, ← hA, div_add' _ _ _ hw.ne', eq_div_iff hw.ne'] at hU
      have hcard : (U.card : ℝ) = A.card + 1 := by
        rw [hA, card_erase_of_mem hi, Nat.cast_sub (card_pos.2 ⟨i, hi⟩)]
        simp
      have hch : (A.card : ℝ) * ((A.card - 1).choose n : ℝ) =
          (A.card.choose (n + 1) : ℝ) * (n + 1) := by
        obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h₀.card_pos.ne'
        rw [hk]
        exact_mod_cast Nat.add_one_mul_choose_eq k n
      have hsum : ∑ j ∈ A, G.weight U j / G.weight U i *
          (G.consistentValue U j - G.consistentValue A j) +
            ∑ j ∈ A, G.consistentValue (U.erase j) i = A.card * G.consistentValue U i := by
        have : ∑ j ∈ A, G.weight U j / G.weight U i *
            (G.consistentValue U j - G.consistentValue A j) =
            (∑ j ∈ A, G.weight U j * G.consistentValue U j -
              ∑ j ∈ A, G.weight U j * G.consistentValue A j) / G.weight U i := by
          rw [← sum_sub_distrib, sum_div]
          exact sum_congr rfl fun j _ => by ring
        rw [this, div_add' _ _ _ hw.ne', div_eq_iff hw.ne']
        rw [hcard] at hU
        linear_combination heff - hU
      rw [hsum]
      push_cast
      linear_combination G.consistentValue U i * hch

private theorem sum_filter_mem (U : Finset N) (hi : i ∈ U) (f : Finset N → ℝ) :
    ∑ S ∈ U.powerset with i ∈ S, f S = ∑ T ∈ (U.erase i).powerset, f (insert i T) := by
  refine sum_bij' (fun S _ => S.erase i) (fun T _ => insert i T) ?_ ?_ ?_ ?_ ?_
  · intro S hS
    obtain ⟨hS, -⟩ := mem_filter.1 hS
    exact mem_powerset.2 (erase_subset_erase _ (mem_powerset.1 hS))
  · intro T hT
    exact mem_filter.2 ⟨mem_powerset.2 (insert_subset hi
      ((mem_powerset.1 hT).trans (erase_subset _ _))), mem_insert_self _ _⟩
  · intro S hS
    exact insert_erase (mem_filter.1 hS).2
  · intro T hT
    exact erase_insert fun h => notMem_erase _ _ (mem_powerset.1 hT h)
  · intro S hS
    rw [insert_erase (mem_filter.1 hS).2]

private theorem sdiff_insert_eq (U T : Finset N) (i : N) : U \ insert i T = U.erase i \ T := by
  rw [erase_eq, sdiff_sdiff_left, insert_eq]

/-- **The consistent value is consistent on average.** Look at all reduced games with `k + 1`
players, one of whom is `i`. The average payoff of player `i` is the consistent value.

Reference: McLean, *Values of Non-Transferable Utility Games*, in: Handbook of Game Theory 3 (2002),
Definition 8.3.1, after Maschler and Owen (1989). -/
public theorem sum_consistentValue_reduced (G : HyperplaneGame N) (hi : i ∈ U) (k : ℕ) :
    ∑ S ∈ U.powersetCard (k + 1) with i ∈ S,
      (reduced consistentValue G (U \ S)).consistentValue S i =
        ((U.card - 1).choose k : ℝ) * G.consistentValue U i := by
  rw [← card_erase_of_mem hi, ← sum_reduced G U hi k]
  refine sum_bij' (fun S _ => S.erase i) (fun T _ => insert i T) ?_ ?_ ?_ ?_ ?_
  · intro S hS
    obtain ⟨hS, hiS⟩ := mem_filter.1 hS
    obtain ⟨hS, hk⟩ := mem_powersetCard.1 hS
    exact mem_powersetCard.2 ⟨erase_subset_erase _ hS, by
      rw [card_erase_of_mem hiS, hk, Nat.add_sub_cancel]⟩
  · intro T hT
    obtain ⟨hT, hk⟩ := mem_powersetCard.1 hT
    exact mem_filter.2 ⟨mem_powersetCard.2 ⟨insert_subset hi (hT.trans (erase_subset _ _)), by
      rw [card_insert_of_notMem fun h => notMem_erase _ _ (hT h), hk]⟩, mem_insert_self _ _⟩
  · intro S hS
    exact insert_erase (mem_filter.1 hS).2
  · intro T hT
    exact erase_insert fun h => notMem_erase _ _ ((mem_powersetCard.1 hT).1 h)
  · intro S hS
    have h := insert_erase (mem_filter.1 hS).2
    rw [h, ← sdiff_insert_eq, h]

/-! ### The characterization -/

private theorem consistentValue_affine (G : HyperplaneGame N) (c a : N → ℝ) (hc : ∀ i, 0 < c i)
    (hi : i ∈ S) :
    (G.affine c a hc).consistentValue S i = c i * G.consistentValue S i + a i := by
  have hmul (S : Finset N) (j : N) (y : ℝ) :
      (G.affine c a hc).weight S j * (c j * y + a j) =
        G.weight S j * y + G.weight S j / c j * a j := by
    have := (hc j).ne'
    simp only [affine]
    field_simp
  have hbal := (eq_consistentValue_iff (G := G) (x := G.consistentValue)).1 fun _ _ _ => rfl
  refine ((eq_consistentValue_iff (x := fun S i => c i * G.consistentValue S i + a i)).2
    ⟨fun S hS => ?_, fun S i hi => ?_⟩ S i hi).symm
  · rw [sum_congr rfl fun j _ => hmul S j _, sum_add_distrib, G.sum_weight_mul_consistentValue hS]
    rfl
  · have h (j : N) (y z : ℝ) : (G.affine c a hc).weight S j * (c j * y + a j - (c j * z + a j)) =
        G.weight S j * (y - z) := by
      rw [mul_sub, hmul, hmul]
      ring
    simp only [h]
    exact hbal.2 S i hi

private theorem consistentValue_eq_of_areSubstitutes (h : G.AreSubstitutes S i j)
    (hi : i ∈ S) (hj : j ∈ S) : G.consistentValue S i = G.consistentValue S j := by
  let σ := Equiv.swap i j
  let H : HyperplaneGame N :=
    { weight := fun T k => G.weight (T.map σ.toEmbedding) (σ k)
      worth := fun T => G.worth (T.map σ.toEmbedding)
      weight_pos := fun T k hk => G.weight_pos _ _ (mem_map_of_mem _ hk) }
  have hσ (T : Finset N) (x : N → ℝ) :
      x ∈ H.feasible T ↔ x ∘ σ ∈ G.feasible (T.map σ.toEmbedding) := by
    simp only [feasible, Set.mem_ofPred_eq, sum_map, H, Function.comp_apply, Equiv.coe_toEmbedding]
    simp only [show ∀ k, σ (σ k) = k from Equiv.swap_apply_self i j]
  have hmap (T : Finset N) (k : N) :
      (T.erase k).map σ.toEmbedding = (T.map σ.toEmbedding).erase (σ k) := map_erase _ _ _
  have hbal := (eq_consistentValue_iff (G := G) (x := G.consistentValue)).1 fun _ _ _ => rfl
  have hH : ∀ T : Finset N, ∀ k ∈ T,
      G.consistentValue (T.map σ.toEmbedding) (σ k) = H.consistentValue T k := by
    refine eq_consistentValue_iff.2 ⟨fun T hT => ?_, fun T k hk => ?_⟩
    · have := G.sum_weight_mul_consistentValue (hT.map (f := σ.toEmbedding))
      rwa [sum_map] at this
    · have := hbal.2 (T.map σ.toEmbedding) (σ k) (mem_map_of_mem _ hk)
      have he : (T.map σ.toEmbedding).erase (σ k) = (T.erase k).map σ.toEmbedding :=
        (hmap T k).symm
      rw [he, sum_map, sum_map] at this
      simp only [hmap]
      simpa only [Equiv.coe_toEmbedding, hmap] using this
  have hS : S.map σ.toEmbedding = S := by
    ext k
    rw [mem_map_equiv]
    by_cases h₁ : k = i
    · subst h₁
      simp [σ, hi, hj]
    by_cases h₂ : k = j
    · subst h₂
      simp [σ, hi, hj]
    · simp [σ, Equiv.swap_apply_of_ne_of_ne h₁ h₂]
  have h₁ : G.consistentValue S i = H.consistentValue S i :=
    consistentValue_congr (fun T hT _ => Set.ext fun x => ((hσ T x).trans (h T hT x)).symm) hi
  rw [h₁, ← hH S i hi, hS, show σ i = j from Equiv.swap_apply_left i j]

/-- The consistent value has the properties. -/
public theorem satisfiesAverageAxioms_consistentValue :
    SatisfiesAverageAxioms (consistentValue (N := N)) where
  efficient G _ hS := G.sum_weight_mul_consistentValue hS
  symmetric _ _ _ hi _ hj h := consistentValue_eq_of_areSubstitutes h hi hj
  covariant G c a hc _ _ hi := G.consistentValue_affine c a hc hi
  globallyConsistent G U i hi := by
    rw [sum_filter, Finset.sum_powerset, sum_range_succ', powersetCard_zero, sum_singleton,
      ite_eq_right (notMem_empty i), add_zero]
    simp only [← sum_filter]
    rw [sum_congr rfl fun k _ => G.sum_consistentValue_reduced hi k, ← sum_mul,
      ← Nat.sub_add_cancel (card_pos.2 ⟨i, hi⟩), Nat.add_sub_cancel]
    congr 1
    exact_mod_cast Nat.sum_range_choose _

/-- Two players share the surplus equally, after a change of the units. -/
private theorem SatisfiesAverageAxioms.pair {φ : HyperplaneGame N → Finset N → N → ℝ}
    (h : SatisfiesAverageAxioms φ) (G : HyperplaneGame N) (hij : i ≠ j) :
    G.weight {i, j} i * (φ G {i, j} i - G.worth {i} / G.weight {i} i) =
      G.weight {i, j} j * (φ G {i, j} j - G.worth {j} / G.weight {j} j) := by
  have hi : i ∈ ({i, j} : Finset N) := by simp
  have hj : j ∈ ({i, j} : Finset N) := by simp
  let c (k : N) : ℝ := if k ∈ ({i, j} : Finset N) then G.weight {i, j} k else 1
  have hc (k : N) : 0 < c k := by
    by_cases hk : k ∈ ({i, j} : Finset N)
    · simpa only [c, ite_eq_left hk] using G.weight_pos _ k hk
    · simp only [c, ite_eq_right hk, one_pos]
  have hci : c i = G.weight {i, j} i := ite_eq_left hi
  have hcj : c j = G.weight {i, j} j := ite_eq_left hj
  let a (k : N) : ℝ := -(c k * (G.worth {k} / G.weight {k} k))
  have hone (k : N) (x : N → ℝ) : x ∈ (G.affine c a hc).feasible {k} ↔ x k ≤ 0 := by
    have hw := G.weight_pos {k} k (mem_singleton_self k)
    have hk := hc k
    have e : G.worth {k} + G.weight {k} k / c k * a k = 0 := by
      simp only [a]
      field_simp
      ring
    simp only [feasible, affine, sum_singleton, Set.mem_ofPred_eq, e]
    have hp := div_pos hw hk
    exact ⟨fun h => nonpos_of_mul_nonpos_right h hp, mul_nonpos_of_nonneg_of_nonpos hp.le⟩
  have hsym := h.symmetric (G.affine c a hc) {i, j} i hi j hj fun S hS x => by
    have hSi (hS : S = {i}) : S.map (Equiv.swap i j).toEmbedding = {j} := by simp [hS]
    have hSj (hS : S = {j}) : S.map (Equiv.swap i j).toEmbedding = {i} := by simp [hS]
    have hS' : S = ∅ ∨ S = {i} ∨ S = {j} ∨ S = {i, j} := by
      have := Set.subset_pair_iff_eq.1 ((coe_subset.2 hS).trans (coe_pair).subset)
      exact_mod_cast this
    rcases hS' with h₀ | h₀ | h₀ | h₀
    · subst h₀
      simp [feasible]
    · rw [hSi h₀, h₀, hone, hone, Function.comp_apply, Equiv.swap_apply_right]
    · rw [hSj h₀, h₀, hone, hone, Function.comp_apply, Equiv.swap_apply_left]
    · have hm : S.map (Equiv.swap i j).toEmbedding = {j, i} := by
        rw [h₀, map_insert, map_singleton]
        simp
      have hw (k : N) (hk : k ∈ ({i, j} : Finset N)) : (G.affine c a hc).weight {i, j} k = 1 := by
        simp only [affine, c, ite_eq_left hk]
        exact div_self (G.weight_pos _ k hk).ne'
      rw [hm, h₀, pair_comm j i]
      simp only [feasible, Set.mem_ofPred_eq, sum_pair hij, hw i hi, hw j hj, one_mul,
        Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right, add_comm]
  rw [h.covariant _ _ _ _ _ i hi, h.covariant _ _ _ _ _ j hj] at hsym
  simp only [a, hci, hcj] at hsym
  linear_combination hsym

private theorem reduced_self (φ : HyperplaneGame N → Finset N → N → ℝ) (G : HyperplaneGame N)
    (S : Finset N) : reduced φ G (S \ S) = G := by
  cases G
  simp [reduced]

/-- Every rule with the properties is the consistent value. -/
private theorem SatisfiesAverageAxioms.eq {φ : HyperplaneGame N → Finset N → N → ℝ}
    (h : SatisfiesAverageAxioms φ) (G : HyperplaneGame N) (hi : i ∈ U) :
    φ G U i = G.consistentValue U i := by
  induction U using Finset.strongInduction generalizing G i with
  | H U ih =>
    have hK := satisfiesAverageAxioms_consistentValue (N := N)
    have hne : U.Nonempty := ⟨i, hi⟩
    have hφ := h.efficient G U hne
    have hv := hK.efficient G U hne
    rcases (U.erase i).eq_empty_or_nonempty with h₀ | ⟨j, hj⟩
    · -- One player.
      rw [← add_sum_erase U _ hi, h₀, sum_empty, add_zero] at hφ hv
      exact mul_left_cancel₀ (G.weight_pos U i hi).ne' (hφ.trans hv.symm)
    by_cases hU : U = {i, j}
    · -- Two players.
      have hij : i ≠ j := (ne_of_mem_erase hj).symm
      have h₁ := h.pair G hij
      have h₂ := hK.pair G hij
      subst hU
      rw [sum_pair hij] at hφ hv
      refine mul_left_cancel₀ (G.weight_pos _ i hi).ne' ?_
      linear_combination (h₁ - h₂ + hφ - hv) / 2
    -- More than two players. Look at the differences between both rules.
    set d : N → ℝ := fun k => G.weight U k * (φ G U k - G.consistentValue U k) with hd
    have hsum : ∑ k ∈ U, d k = 0 := by
      simp only [hd, mul_sub, sum_sub_distrib, hφ, hv, sub_self]
    have hred (S : Finset N) (hS : S ⊂ U) {k : N} (hk : k ∈ S) :
        φ (reduced φ G (U \ S)) S k -
          (reduced consistentValue G (U \ S)).consistentValue S k =
            (∑ l ∈ S, d l) / (S.card * G.weight U k) := by
      have hSU : S ∪ U \ S = U := union_sdiff_of_subset hS.subset
      have hworth (T : Finset N) (hT : T ⊂ S) :
          (reduced φ G (U \ S)).feasible T = (reduced consistentValue G (U \ S)).feasible T := by
        have hTU : T ∪ U \ S ⊂ U := by
          refine ⟨union_subset (hT.subset.trans hS.subset) sdiff_subset, fun h' => ?_⟩
          obtain ⟨l, hl, hlT⟩ := exists_of_ssubset hT
          rcases mem_union.1 (h' (hS.subset hl)) with h' | h'
          exacts [hlT h', (mem_sdiff.1 h').2 hl]
        simp only [feasible, reduced]
        rw [sum_congr rfl fun l hl => by rw [ih _ hTU G (mem_union_right T hl)]]
      rw [ih S hS _ hk, consistentValue_sub (G := reduced φ G (U \ S))
        (H := reduced consistentValue G (U \ S)) rfl (fun T hT _ => hworth T hT) hk]
      have hw : (reduced φ G (U \ S)).weight S = G.weight U := congrArg G.weight hSU
      have h₁ : (reduced φ G (U \ S)).worth S =
          G.worth U - ∑ l ∈ U \ S, G.weight U l * φ G U l := by
        simp only [reduced, hSU]
      have h₂ : (reduced consistentValue G (U \ S)).worth S =
          G.worth U - ∑ l ∈ U \ S, G.weight U l * G.consistentValue U l := by
        simp only [reduced, hSU]
      rw [hw, h₁, h₂]
      congr 1
      rw [← sum_sdiff hS.subset] at hsum
      have : ∑ l ∈ U \ S, d l = ∑ l ∈ U \ S, G.weight U l * φ G U l -
          ∑ l ∈ U \ S, G.weight U l * G.consistentValue U l := by
        simp only [hd, mul_sub, sum_sub_distrib]
      linear_combination this - hsum
    -- The player with the largest difference.
    obtain ⟨m, hm, hmax⟩ := U.exists_max_image d hne
    have hw := G.weight_pos U m hm
    have hterm (S : Finset N) (hS : S ∈ U.powerset.filter (m ∈ ·)) :
        φ (reduced φ G (U \ S)) S m - (reduced consistentValue G (U \ S)).consistentValue S m ≤
          φ G U m - G.consistentValue U m := by
      obtain ⟨hS, hmS⟩ := mem_filter.1 hS
      rcases (mem_powerset.1 hS).eq_or_ssubset with rfl | hS
      · rw [reduced_self, reduced_self]
      · rw [hred S hS hmS, div_le_iff₀ (mul_pos (by exact_mod_cast card_pos.2 ⟨m, hmS⟩) hw)]
        calc ∑ l ∈ S, d l ≤ S.card • d m :=
              sum_le_card_nsmul _ _ _ fun l hl => hmax l (hS.subset hl)
          _ = _ := by
            rw [nsmul_eq_mul, hd]
            ring
    have hcard : ((U.powerset.filter (m ∈ ·)).card : ℝ) = 2 ^ (U.card - 1) := by
      have := sum_filter_mem U hm fun _ => 1
      simp only [sum_const, nsmul_eq_mul, mul_one, card_powerset, card_erase_of_mem hm] at this
      exact_mod_cast this
    have htotal : ∑ S ∈ U.powerset with m ∈ S, (φ (reduced φ G (U \ S)) S m -
        (reduced consistentValue G (U \ S)).consistentValue S m) =
          ∑ S ∈ U.powerset with m ∈ S, (φ G U m - G.consistentValue U m) := by
      rw [sum_sub_distrib, h.globallyConsistent G U m hm, hK.globallyConsistent G U m hm, sum_const,
        nsmul_eq_mul, hcard, mul_sub]
    have hall := (sum_eq_sum_iff_of_le hterm).1 htotal
    have heq (l : N) (hl : l ∈ U) : d l = d m := by
      rcases eq_or_ne l m with rfl | hlm
      · rfl
      have hS : ({m, l} : Finset N) ⊂ U := by
        refine Finset.ssubset_iff_subset_ne.2
          ⟨insert_subset hm (singleton_subset_iff.2 hl), fun h' => ?_⟩
        have hij : i ≠ j := (ne_of_mem_erase hj).symm
        refine hU (eq_of_subset_of_card_le
          (insert_subset hi (singleton_subset_iff.2 (mem_of_mem_erase hj))) ?_).symm
        rw [card_pair hij, ← h', card_pair hlm.symm]
      have h₁ := hall _ (mem_filter.2 ⟨mem_powerset.2 hS.subset, mem_insert_self m {l}⟩)
      rw [hred _ hS (mem_insert_self m {l}), card_pair hlm.symm, sum_pair hlm.symm,
        div_eq_iff (by positivity)] at h₁
      push_cast at h₁
      have h₂ : d m = G.weight U m * (φ G U m - G.consistentValue U m) := rfl
      linear_combination h₁ - 2 * h₂
    have hzero : d m = 0 := by
      rw [sum_congr rfl heq, sum_const, nsmul_eq_mul] at hsum
      exact (mul_eq_zero.1 hsum).resolve_left (by exact_mod_cast hne.card_pos.ne')
    exact sub_eq_zero.1 ((mul_eq_zero.1 ((heq i hi).trans hzero)).resolve_left
      (G.weight_pos U i hi).ne')

/-- **The theorem of Maschler and Owen, and of Orshan.** The consistent value is the only rule for
hyperplane games that is efficient, symmetric, covariant, and consistent on average.

Reference: McLean, *Values of Non-Transferable Utility Games*, in: Handbook of Game Theory 3 (2002),
Theorem 8.3.3, with the corrected notion of substitutes. -/
public theorem satisfiesAverageAxioms_iff {φ : HyperplaneGame N → Finset N → N → ℝ} :
    SatisfiesAverageAxioms φ ↔ ∀ G S, ∀ i ∈ S, φ G S i = G.consistentValue S i := by
  refine ⟨fun h G S i hi => h.eq G hi, fun h => ?_⟩
  have hK := satisfiesAverageAxioms_consistentValue (N := N)
  have hred (G : HyperplaneGame N) (C : Finset N) :
      reduced φ G C = reduced consistentValue G C := by
    have (T : Finset N) : ∑ j ∈ C, G.weight (T ∪ C) j * φ G (T ∪ C) j =
        ∑ j ∈ C, G.weight (T ∪ C) j * G.consistentValue (T ∪ C) j :=
      sum_congr rfl fun j hj => by rw [h G _ j (mem_union_right T hj)]
    simp only [reduced, this]
  exact
    { efficient := fun G S hS => by
        rw [sum_congr rfl fun i hi => by rw [h G S i hi], hK.efficient G S hS]
      symmetric := fun G S i hi j hj hs => by
        rw [h G S i hi, h G S j hj, hK.symmetric G S i hi j hj hs]
      covariant := fun G c a hc S i hi => by
        rw [h _ S i hi, h G S i hi, hK.covariant G c a hc S i hi]
      globallyConsistent := fun G U i hi => by
        rw [h G U i hi, ← hK.globallyConsistent G U i hi]
        exact sum_congr rfl fun S hS => by rw [hred, h _ S i (mem_filter.1 hS).2] }

end HyperplaneGame

end GameTheoryLib
