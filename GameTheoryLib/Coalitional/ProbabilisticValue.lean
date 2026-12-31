module

public import GameTheoryLib.Coalitional.WeberSet
public import GameTheoryLib.Coalitional.WeightedShapley

import GameTheoryLib.MathlibExtras.StdSimplex
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Probabilistic values

A probabilistic value gives each player the expected marginal contribution to a random coalition of
the others. Each player can have different probabilities for the coalitions. These values are the
linear rules that are nonnegative in monotone games and give a player who always adds the same
amount exactly this amount.

If the payoffs also share the worth of all players, then one random order of the players gives all
these probabilities. This is a theorem of Weber. So all weighted Shapley values belong to the
Weber set, and in a convex game they belong to the core.

If the names of the players do not matter, then the probability of a coalition only depends on the
number of its members. These values are called semivalues. The Shapley value is the only one that
shares the worth of all players.
-/

namespace GameTheoryLib.CoalitionalGame

public section

variable {N : Type*} [Fintype N] [DecidableEq N]

section Defs

/-- The game in which a coalition is worth `1` if it contains `S` and at least one more player, and
`0` otherwise. -/
@[expose]
def enlargementGame (S : Finset N) : CoalitionalGame N ℝ where
  worth T := if S ⊂ T then 1 else 0
  worth_empty := ite_eq_right (Finset.not_ssubset_empty S)

/-- The game in which only the coalition `T` is worth `1`. For `T = ∅` this is the zero game. -/
@[expose]
def singleCoalitionGame (T : Finset N) : CoalitionalGame N ℝ where
  worth S := if S = T ∧ T.Nonempty then 1 else 0
  worth_empty := ite_eq_right fun h => h.2.ne_empty h.1.symm

/-- The probabilistic value for the weights `p`. Player `i` receives the sum of the marginal
contributions to all coalitions `S` of the others, with the weights `p i S`.

Reference: Monderer & Samet, *Variations on the Shapley Value* (2002), equation (3.1). -/
@[expose]
def probabilisticValue (p : N → Finset N → ℝ) (G : CoalitionalGame N ℝ) (i : N) : ℝ :=
  ∑ S ∈ (Finset.univ.erase i).powerset, p i S * (G.worth (insert i S) - G.worth S)

/-- For each player `i`, the numbers `p i S` are probabilities for the coalitions `S` of the
others. -/
structure IsCoalitionProbability (p : N → Finset N → ℝ) : Prop where
  /-- The probabilities are nonnegative. -/
  nonneg : ∀ i S, i ∉ S → 0 ≤ p i S
  /-- The probabilities of each player add up to one. -/
  sum_eq_one : ∀ i, ∑ S ∈ (Finset.univ.erase i).powerset, p i S = 1

end Defs

variable {p : N → Finset N → ℝ} {φ : CoalitionalGame N ℝ →ₗ[ℝ] N → ℝ}

omit [Fintype N] in
/-- Player `i` changes the worth in the enlargement game of `S` only by joining `S` itself. -/
private theorem enlargementGame_marginal {i : N} {S T : Finset N} (hS : i ∉ S) :
    (enlargementGame S).worth (insert i T) - (enlargementGame S).worth T =
      if T = S then 1 else 0 := by
  have h : S ⊂ insert i T ↔ S ⊆ T := by
    rw [Finset.ssubset_iff_subset_ne, Finset.subset_insert_iff_of_notMem hS]
    exact and_iff_left fun h => hS (h ▸ Finset.mem_insert_self i T)
  simp only [enlargementGame, h]
  by_cases hTS : T = S
  · simp [hTS]
  · by_cases h' : S ⊆ T
    · simp [hTS, h', h'.ssubset_of_ne (Ne.symm hTS)]
    · have h'' : ¬ S ⊂ T := fun h => h' h.subset
      simp [hTS, h', h'']

private theorem mem_powerset_erase {i : N} {S : Finset N} :
    S ∈ (Finset.univ.erase i).powerset ↔ i ∉ S := by
  simp [Finset.subset_erase]

/-- The enlargement games show the weights of a probabilistic value. So the value determines its
weights. -/
theorem probabilisticValue_enlargementGame (p : N → Finset N → ℝ) {i : N} {S : Finset N}
    (hS : i ∉ S) : probabilisticValue p (enlargementGame S) i = p i S := by
  rw [probabilisticValue, Finset.sum_congr rfl fun T hT => by
    rw [enlargementGame_marginal hS], Finset.sum_eq_single S]
  · simp
  · intro T _ h
    simp [h]
  · exact fun h => (h (mem_powerset_erase.2 hS)).elim

omit [Fintype N] in
/-- An enlargement game is monotone. -/
private theorem monotone_enlargementGame (S : Finset N) : Monotone (enlargementGame S).worth := by
  intro T T' h
  simp only [enlargementGame]
  split_ifs with h₁ h₂
  · exact le_rfl
  · exact (h₂ (h₁.trans_subset h)).elim
  · exact zero_le_one
  · exact le_rfl

/-- If every marginal contribution of a player is at least `c`, then so is a probabilistic value.

Reference: Monderer & Samet, *Variations on the Shapley Value* (2002), axiom (A.8). -/
theorem IsCoalitionProbability.le_probabilisticValue (hp : IsCoalitionProbability p)
    {G : CoalitionalGame N ℝ} {i : N} {c : ℝ}
    (h : ∀ S, i ∉ S → c ≤ G.worth (insert i S) - G.worth S) : c ≤ probabilisticValue p G i := by
  rw [← one_mul c, ← hp.sum_eq_one i, Finset.sum_mul]
  exact Finset.sum_le_sum fun S hS => mul_le_mul_of_nonneg_left (h S (mem_powerset_erase.1 hS))
    (hp.nonneg i S (mem_powerset_erase.1 hS))

/-- **Characterization of probabilistic values.** For a linear rule, three conditions are
equivalent. The first one says that the rule is a probabilistic value. The second one says that
payoffs are nonnegative in monotone games, and that a player who always adds the amount `c` receives
`c`. The third one says that each payoff is at least every lower bound for the marginal
contributions of the player. With `-G` instead of `G`, this also covers upper bounds.

Reference: Monderer & Samet, *Variations on the Shapley Value* (2002), Theorem 1. -/
theorem probabilisticValue_tfae (φ : CoalitionalGame N ℝ →ₗ[ℝ] N → ℝ) : List.TFAE [
    ∃ p, IsCoalitionProbability p ∧ ∀ G, φ G = probabilisticValue p G,
    (∀ G : CoalitionalGame N ℝ, Monotone G.worth → ∀ i, 0 ≤ φ G i) ∧
      ∀ (G : CoalitionalGame N ℝ) (i : N) (c : ℝ),
        (∀ S, i ∉ S → G.worth (insert i S) - G.worth S = c) → φ G i = c,
    ∀ (G : CoalitionalGame N ℝ) (i : N) (c : ℝ),
      (∀ S, i ∉ S → c ≤ G.worth (insert i S) - G.worth S) → c ≤ φ G i] := by
  tfae_have 1 → 3 := by
    rintro ⟨p, hp, h⟩ G i c hc
    rw [h]
    exact hp.le_probabilisticValue hc
  tfae_have 3 → 2 := by
    refine fun h => ⟨fun G hG i => h G i 0 fun S _ => sub_nonneg.2 (hG (Finset.subset_insert i S)),
      fun G i c hc => le_antisymm ?_ (h G i c fun S hS => (hc S hS).ge)⟩
    have := h (-G) i (-c) fun S hS => by
      rw [worth_neg, worth_neg, ← hc S hS]
      exact le_of_eq (by ring)
    rw [map_neg, Pi.neg_apply] at this
    exact neg_le_neg_iff.1 this
  tfae_have 2 → 1 := by
    rintro ⟨hpos, hdummy⟩
    have key (G : CoalitionalGame N ℝ) (i : N) :
        φ G i = probabilisticValue (fun i S => φ (enlargementGame S) i) G i := by
      -- Without this combination of enlargement games, player `i` never adds anything.
      have h := hdummy (G - ∑ S ∈ (Finset.univ.erase i).powerset,
        (G.worth (insert i S) - G.worth S) • enlargementGame S) i 0 fun T hT => by
          simp only [worth_sub, worth_sum, worth_smul, smul_eq_mul]
          have h : ∑ S ∈ (Finset.univ.erase i).powerset, (G.worth (insert i S) - G.worth S) *
              (enlargementGame S).worth (insert i T) -
              ∑ S ∈ (Finset.univ.erase i).powerset, (G.worth (insert i S) - G.worth S) *
                (enlargementGame S).worth T = G.worth (insert i T) - G.worth T := by
            rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl fun S hS => by
              rw [← mul_sub, enlargementGame_marginal (mem_powerset_erase.1 hS)],
              Finset.sum_eq_single T]
            · simp
            · intro S _ h
              simp [h.symm]
            · exact fun h => (h (mem_powerset_erase.2 hT)).elim
          linarith
      rw [map_sub, map_sum, Pi.sub_apply, Finset.sum_apply, sub_eq_zero] at h
      rw [h, probabilisticValue]
      exact Finset.sum_congr rfl fun S _ => by
        rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
    refine ⟨fun i S => φ (enlargementGame S) i,
      ⟨fun i S _ => hpos _ (monotone_enlargementGame S) i, fun i => ?_⟩, fun G => funext (key G)⟩
    -- In the game that counts the members, player `i` always adds one.
    let G : CoalitionalGame N ℝ := ⟨fun S => S.card, by simp⟩
    have hG (S : Finset N) (hS : i ∉ S) : G.worth (insert i S) - G.worth S = 1 := by
      simp [G, Finset.card_insert_of_notMem hS]
    rw [← hdummy G i 1 hG, key, probabilisticValue]
    exact Finset.sum_congr rfl fun S hS => by rw [hG S (mem_powerset_erase.1 hS), mul_one]
  tfae_finish

/-! ### Weber's theorem on random orders -/

/-- The weights that belong to one order of the players. Player `i` surely meets the players who
come before. -/
private def orderWeight (e : N ≃ Fin (Fintype.card N)) (q : N × Finset N) : ℝ :=
  if q.2 = ({j | e j < e q.1} : Finset N) then 1 else 0

private theorem sum_orderWeight_mul (e : N ≃ Fin (Fintype.card N)) (i : N) (f : Finset N → ℝ) :
    ∑ S ∈ (Finset.univ.erase i).powerset, orderWeight e (i, S) * f S = f {j | e j < e i} := by
  rw [Finset.sum_eq_single ({j | e j < e i} : Finset N)]
  · simp [orderWeight]
  · intro S _ h
    simp [orderWeight, h]
  · exact fun h => (h (mem_powerset_erase.2 (by simp))).elim

/-- For every cost `c i S` of adding player `i` to the coalition `S`, some order of the players
costs at most as much as the weights of an efficient rule. The least cost of building a coalition
defines a game, and the rule shares its worth. -/
private theorem exists_order_cost_le (hp : ∀ i S, i ∉ S → 0 ≤ p i S)
    (h : ∀ G, ∑ i, probabilisticValue p G i = G.worth Finset.univ) (c : N → Finset N → ℝ) :
    ∃ e : N ≃ Fin (Fintype.card N), ∑ i, c i {j | e j < e i} ≤
      ∑ i, ∑ S ∈ (Finset.univ.erase i).powerset, p i S * c i S := by
  let cost (e : N ≃ Fin (Fintype.card N)) (T : Finset N) : ℝ := ∑ i ∈ T, c i {j ∈ T | e j < e i}
  have hne : (Finset.univ : Finset (N ≃ Fin (Fintype.card N))).Nonempty :=
    ⟨Fintype.equivFin N, Finset.mem_univ _⟩
  let G : CoalitionalGame N ℝ := ⟨fun T => Finset.univ.inf' hne fun e => cost e T, by simp [cost]⟩
  have hG (i : N) (S : Finset N) (hS : i ∉ S) : G.worth (insert i S) - G.worth S ≤ c i S := by
    obtain ⟨e, -, he⟩ := Finset.exists_mem_eq_inf' hne fun e => cost e S
    -- Let `i` enter after all others.
    let e' : N → ℕ := fun j => if j = i then Fintype.card N else e j
    have he' : Function.Injective e' := by
      intro j k hjk
      have hj := (e j).isLt
      have hk := (e k).isLt
      simp only [e'] at hjk
      split_ifs at hjk with h₁ h₂ h₂
      · exact h₁.trans h₂.symm
      · omega
      · omega
      · exact e.injective (Fin.ext hjk)
    obtain ⟨g, hg⟩ := exists_equiv_fin_le_iff he'
    have hgi (j : N) (hj : j ≠ i) : g j < g i := by
      rw [← not_le, hg, not_le]
      simp [e', hj]
    have hgj (j k : N) (hj : j ≠ i) (hk : k ≠ i) : g j < g k ↔ e j < e k := by
      rw [← not_le, hg, not_le]
      simp [e', hj, hk]
    have hcost : cost g (insert i S) = c i S + cost e S := by
      simp only [cost]
      rw [Finset.sum_insert hS]
      congr 1
      · congr 1
        ext j
        simp only [Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hj, h⟩
          · exact (lt_irrefl _ h).elim
          · exact hj
        · exact fun hj => ⟨Or.inr hj, hgi j (ne_of_mem_of_not_mem hj hS)⟩
      · refine Finset.sum_congr rfl fun k hk => ?_
        have hki := ne_of_mem_of_not_mem hk hS
        congr 1
        ext j
        simp only [Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hj, h⟩
          · exact (lt_asymm h (hgi k hki)).elim
          · exact ⟨hj, (hgj j k (ne_of_mem_of_not_mem hj hS) hki).1 h⟩
        · exact fun ⟨hj, h⟩ => ⟨Or.inr hj, (hgj j k (ne_of_mem_of_not_mem hj hS) hki).2 h⟩
    have h₁ : G.worth (insert i S) ≤ cost g (insert i S) :=
      Finset.inf'_le (fun e => cost e (insert i S)) (Finset.mem_univ g)
    have h₂ : G.worth S = cost e S := he
    linarith
  obtain ⟨e, -, he⟩ := Finset.exists_mem_eq_inf' hne fun e => cost e Finset.univ
  refine ⟨e, ?_⟩
  have h₁ : G.worth Finset.univ = ∑ i, c i {j | e j < e i} := he
  rw [← h₁, ← h G]
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun S hS =>
    mul_le_mul_of_nonneg_left (hG i S (mem_powerset_erase.1 hS))
      (hp i S (mem_powerset_erase.1 hS))

/-- **Weber's theorem on random orders.** Let the weights of a rule be nonnegative. The rule shares
the worth of all players in every game if and only if it gives the expected marginal contributions
for some random order of the players.

Reference: Monderer & Samet, *Variations on the Shapley Value* (2002), Theorem 3. The proof here is
different. It finds the random order with a separation theorem. -/
theorem sum_probabilisticValue_eq_iff_exists_random_order (hp : ∀ i S, i ∉ S → 0 ≤ p i S) :
    (∀ G, ∑ i, probabilisticValue p G i = G.worth Finset.univ) ↔
      ∃ b : (N ≃ Fin (Fintype.card N)) → ℝ, (∀ e, 0 ≤ b e) ∧ ∑ e, b e = 1 ∧
        ∀ G i, probabilisticValue p G i = ∑ e, b e * G.marginalVector e i := by
  constructor
  · intro h
    let q : N × Finset N → ℝ := fun x => if x.1 ∈ x.2 then 0 else p x.1 x.2
    have hq : q ∈ convexHull ℝ (Set.range (orderWeight (N := N))) := by
      by_contra hq
      obtain ⟨f, u, hfq, hf⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ _)
        ((Set.finite_range (orderWeight (N := N))).isCompact_convexHull ℝ).isClosed hq
      let c (i : N) (S : Finset N) : ℝ := f (Pi.single (i, S) 1)
      -- The functional is a cost for adding players to coalitions.
      have hfc (z : N × Finset N → ℝ) (hz : ∀ i S, i ∈ S → z (i, S) = 0) :
          f z = ∑ i, ∑ S ∈ (Finset.univ.erase i).powerset, z (i, S) * c i S := by
        conv_lhs => rw [pi_eq_sum_univ' z]
        rw [map_sum, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i _ => ?_
        symm
        refine Finset.sum_subset_zero_on_sdiff (Finset.subset_univ _) (fun S hS => ?_)
          fun S _ => by rw [map_smul, smul_eq_mul]
        rw [map_smul, hz i S (by simpa [Finset.subset_erase] using hS), zero_smul]
      obtain ⟨e, he⟩ := exists_order_cost_le hp h c
      have h₁ := hf _ (subset_convexHull ℝ _ ⟨e, rfl⟩)
      rw [hfc _ fun i S hi => ?_] at h₁
      · rw [hfc _ fun i S hi => by simp [q, hi]] at hfq
        simp only [sum_orderWeight_mul] at h₁
        have h₂ : ∑ i, ∑ S ∈ (Finset.univ.erase i).powerset, q (i, S) * c i S =
            ∑ i, ∑ S ∈ (Finset.univ.erase i).powerset, p i S * c i S :=
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun S hS => by
            simp [q, mem_powerset_erase.1 hS]
        linarith
      · refine ite_eq_right fun h => ?_
        simp [show S = _ from h] at hi
    obtain ⟨b, hb, hb1, hbq⟩ := MathlibExtras.mem_convexHull_range_iff.1 hq
    refine ⟨b, hb, hb1, fun G i => ?_⟩
    have hbq' (S : Finset N) (hS : i ∉ S) : p i S = ∑ e, b e * orderWeight e (i, S) := by
      have := congrFun hbq (i, S)
      simp only [q, hS, ite_false, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
      exact this.symm
    rw [probabilisticValue, Finset.sum_congr rfl fun S hS => by
      rw [hbq' S (mem_powerset_erase.1 hS), Finset.sum_mul], Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only [mul_assoc]
    rw [← Finset.mul_sum, sum_orderWeight_mul e i fun S => G.worth (insert i S) - G.worth S,
      marginalVector, filter_le_eq_insert e.injective]
  · rintro ⟨b, -, hb1, h⟩ G
    simp only [h]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, G.sum_marginalVector (Equiv.injective _), ← Finset.sum_mul, hb1,
      one_mul]

/-- If the payoffs lie above all lower bounds for the marginal contributions and share the worth of
all players, then a linear rule always chooses from the Weber set. -/
theorem mem_weberSet_of_forall_le (φ : CoalitionalGame N ℝ →ₗ[ℝ] N → ℝ)
    (h : ∀ (G : CoalitionalGame N ℝ) (i : N) (c : ℝ),
      (∀ S, i ∉ S → c ≤ G.worth (insert i S) - G.worth S) → c ≤ φ G i)
    (hφ : ∀ G, ∑ i, φ G i = G.worth Finset.univ) (G : CoalitionalGame N ℝ) :
    φ G ∈ G.weberSet := by
  obtain ⟨p, hp, hφp⟩ := ((probabilisticValue_tfae φ).out 3 1).1 h
  simp only [hφp] at hφ ⊢
  obtain ⟨b, hb, hb1, hbG⟩ := (sum_probabilisticValue_eq_iff_exists_random_order hp.nonneg).1 hφ
  exact mem_weberSet_iff.2 ⟨b, hb, hb1, hbG G⟩

/-- A weighted Shapley value with positive weights belongs to the Weber set.

Reference: Monderer & Samet, *Variations on the Shapley Value* (2002), §§4 and 5. -/
theorem weightedShapleyValue_mem_weberSet {w : N → ℝ} (hw : ∀ i, 0 < w i)
    (G : CoalitionalGame N ℝ) : weightedShapleyValue w G ∈ G.weberSet :=
  mem_weberSet_of_forall_le
    { toFun := weightedShapleyValue w
      map_add' := weightedShapleyValue_add w
      map_smul' := fun c G => weightedShapleyValue_smul w G c }
    (fun _ _ _ h => le_weightedShapleyValue hw h) (fun G => sum_weightedShapleyValue G hw) G

/-- In a convex game, all weighted Shapley values with positive weights belong to the core.

Reference: Monderer & Samet, *Variations on the Shapley Value* (2002), §5, Remark (1) after
Theorem 8, where the weights can also be zero. -/
theorem IsConvex.weightedShapleyValue_mem_core {G : CoalitionalGame N ℝ} (hG : G.IsConvex)
    {w : N → ℝ} (hw : ∀ i, 0 < w i) : weightedShapleyValue w G ∈ G.core :=
  hG.core_eq_weberSet ▸ weightedShapleyValue_mem_weberSet hw G

/-! ### Semivalues -/

/-- The value whose weights only depend on the number of members of a coalition.

Reference: Monderer & Samet, *Variations on the Shapley Value* (2002), equation (6.3). -/
@[expose]
def semivalue (β : ℕ → ℝ) (G : CoalitionalGame N ℝ) (i : N) : ℝ :=
  probabilisticValue (fun _ S => β S.card) G i

omit [Fintype N] in
/-- The game with new names for the players. In the new game, player `i` has the role of player
`σ i`. -/
@[expose]
def rename (G : CoalitionalGame N ℝ) (σ : Equiv.Perm N) : CoalitionalGame N ℝ where
  worth S := G.worth (S.map σ.toEmbedding)
  worth_empty := by simp

/-- Sums over the coalitions of the others, sorted by the number of members. -/
private theorem sum_powerset_erase_card (i : N) (f : ℕ → ℝ) :
    ∑ S ∈ (Finset.univ.erase i).powerset, f S.card =
      ∑ s ∈ Finset.range (Fintype.card N), (Fintype.card N - 1).choose s * f s := by
  rw [Finset.sum_powerset_apply_card, Finset.card_erase_of_mem (Finset.mem_univ i),
    Finset.card_univ, Nat.sub_add_cancel (Fintype.card_pos_iff.2 ⟨i⟩)]
  simp only [nsmul_eq_mul]

/-- **Characterization of semivalues.** A rule is a probabilistic value that does not depend on the
names of the players if and only if its weights only depend on the number of members of a coalition.

Reference: Monderer & Samet, *Variations on the Shapley Value* (2002), Theorem 9. -/
theorem exists_semivalue_iff [Nonempty N] {φ : CoalitionalGame N ℝ → N → ℝ} :
    ((∃ p, IsCoalitionProbability p ∧ φ = probabilisticValue p) ∧
      ∀ G σ i, φ (G.rename σ) i = φ G (σ i)) ↔
    ∃ β : ℕ → ℝ, (∀ s < Fintype.card N, 0 ≤ β s) ∧
      ∑ s ∈ Finset.range (Fintype.card N), (Fintype.card N - 1).choose s * β s = 1 ∧
        φ = semivalue β := by
  have hlt {i : N} {S : Finset N} (hS : i ∉ S) : S.card < Fintype.card N :=
    Finset.card_lt_univ_of_notMem hS
  constructor
  · rintro ⟨⟨p, hp, rfl⟩, hσ⟩
    -- Two coalitions of the same size have the same weight, even for different players.
    have key (i j : N) (S T : Finset N) (hS : i ∉ S) (hT : j ∉ T) (h : S.card = T.card) :
        p i S = p j T := by
      let σ₁ : Equiv.Perm N := (Finset.equivOfCardEq h).extendSubtype
      have h₁ (k : N) (hk : k ∈ S) : σ₁ k ∈ T :=
        Equiv.extendSubtype_mem (Finset.equivOfCardEq h) k hk
      have h₂ (k : N) (hk : k ∉ S) : σ₁ k ∉ T :=
        Equiv.extendSubtype_not_mem (Finset.equivOfCardEq h) k hk
      let σ : Equiv.Perm N := σ₁.trans (Equiv.swap (σ₁ i) j)
      have hi : σ i = j := by simp [σ]
      have hmem (k : N) : σ k ∈ T ↔ k ∈ S := by
        have hfix (l : N) (hl : l ∈ T) : Equiv.swap (σ₁ i) j l = l :=
          Equiv.swap_apply_of_ne_of_ne (ne_of_mem_of_not_mem hl (h₂ i hS))
            (ne_of_mem_of_not_mem hl hT)
        constructor
        · intro hk
          by_contra hkS
          have h' : Equiv.swap (σ₁ i) j (σ k) = σ k := hfix _ hk
          simp only [σ, Equiv.trans_apply, Equiv.swap_apply_self] at h' hk
          exact h₂ k hkS (h' ▸ hk)
        · intro hk
          simpa [σ, hfix _ (h₁ k hk)] using h₁ k hk
      have hST : S.map σ.toEmbedding = T := by
        ext k
        rw [Finset.mem_map_equiv, ← hmem, Equiv.apply_symm_apply]
      have hG : (enlargementGame T).rename σ = enlargementGame S := by
        ext R
        simp only [rename, enlargementGame, ← hST, Finset.map_ssubset_map]
      rw [← probabilisticValue_enlargementGame p hS, ← probabilisticValue_enlargementGame p hT,
        ← hG, hσ, hi]
    classical
    let β (s : ℕ) : ℝ := if h : ∃ x : N × Finset N, x.1 ∉ x.2 ∧ x.2.card = s then
      p h.choose.1 h.choose.2 else 0
    have hβ (i : N) (S : Finset N) (hS : i ∉ S) : β S.card = p i S := by
      have h : ∃ x : N × Finset N, x.1 ∉ x.2 ∧ x.2.card = S.card := ⟨(i, S), hS, rfl⟩
      simp only [β, h, dite_true]
      exact key _ _ _ _ h.choose_spec.1 hS h.choose_spec.2
    refine ⟨β, fun s _ => ?_, ?_, ?_⟩
    · simp only [β]
      split_ifs with h
      · exact hp.nonneg _ _ h.choose_spec.1
      · exact le_rfl
    · obtain ⟨i⟩ := ‹Nonempty N›
      rw [← sum_powerset_erase_card i β, ← hp.sum_eq_one i]
      exact Finset.sum_congr rfl fun S hS => hβ i S (mem_powerset_erase.1 hS)
    · ext G i
      exact Finset.sum_congr rfl fun S hS =>
        congrArg (· * _) (hβ i S (mem_powerset_erase.1 hS)).symm
  · rintro ⟨β, hβ, hβ1, rfl⟩
    refine ⟨⟨fun _ S => β S.card, ⟨fun i S hS => hβ _ (hlt hS), fun i => ?_⟩, rfl⟩,
      fun G σ i => ?_⟩
    · rw [sum_powerset_erase_card i β, hβ1]
    · refine Finset.sum_equiv σ.finsetCongr (fun S => ?_) fun S _ => ?_
      · rw [mem_powerset_erase, mem_powerset_erase]
        simp
      · simp [rename, Finset.map_insert]

/-- The payoffs of all players in the game where only `T` is worth something. -/
private theorem sum_semivalue_singleCoalitionGame (β : ℕ → ℝ) {T : Finset N} (hT : T.Nonempty) :
    ∑ i, semivalue β (singleCoalitionGame T) i =
      T.card * β (T.card - 1) - Tᶜ.card * β T.card := by
  have h (i : N) : semivalue β (singleCoalitionGame T) i =
      if i ∈ T then β (T.card - 1) else -β T.card := by
    simp only [semivalue, probabilisticValue, singleCoalitionGame, hT, and_true]
    split_ifs with hi
    · rw [Finset.sum_eq_single (T.erase i)]
      · rw [Finset.insert_erase hi, Finset.card_erase_of_mem hi]
        simp [hi]
      · intro S hS hne
        have hiS := mem_powerset_erase.1 hS
        have h₁ : insert i S ≠ T := fun h => hne (by rw [← h, Finset.erase_insert hiS])
        have h₂ : S ≠ T := fun h => hiS (h ▸ hi)
        simp [h₁, h₂]
      · exact fun h => (h (mem_powerset_erase.2 (Finset.notMem_erase i T))).elim
    · have h₁ (S : Finset N) : insert i S ≠ T := fun h => hi (h ▸ Finset.mem_insert_self i S)
      rw [Finset.sum_eq_single T]
      · simp [h₁]
      · intro S _ hne
        simp [h₁, hne]
      · exact fun h => (h (mem_powerset_erase.2 hi)).elim
  simp only [h]
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, Finset.filter_mem_eq_inter,
    Finset.univ_inter, Finset.filter_not, Finset.filter_mem_eq_inter, Finset.univ_inter,
    ← Finset.compl_eq_univ_sdiff, nsmul_eq_mul, nsmul_eq_mul]
  ring

/-- A semivalue is determined by the sums of its payoffs. The weights can be negative here.

Reference: Monderer & Samet, *Variations on the Shapley Value* (2002), Theorem 10. -/
theorem semivalue_eq_of_sum_eq {β γ : ℕ → ℝ}
    (h : ∀ G : CoalitionalGame N ℝ, ∑ i, semivalue β G i = ∑ i, semivalue γ G i) :
    (semivalue β : CoalitionalGame N ℝ → N → ℝ) = semivalue γ := by
  have key (k s : ℕ) (hs : s + k + 1 = Fintype.card N) : β s = γ s := by
    induction k generalizing s with
    | zero =>
      obtain ⟨T, -, hT⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset N))
        (n := s + 1) (by rw [Finset.card_univ]; omega)
      have h' := h (singleCoalitionGame T)
      have hne : T.Nonempty := Finset.card_pos.1 (by omega)
      have hc : Tᶜ.card = 0 := by rw [Finset.card_compl]; omega
      rw [sum_semivalue_singleCoalitionGame β hne, sum_semivalue_singleCoalitionGame γ hne, hT,
        hc] at h'
      simp only [Nat.cast_zero, zero_mul, sub_zero, Nat.add_sub_cancel] at h'
      exact mul_left_cancel₀ (Nat.cast_ne_zero.2 (Nat.succ_ne_zero s)) h'
    | succ k ih =>
      obtain ⟨T, -, hT⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset N))
        (n := s + 1) (by rw [Finset.card_univ]; omega)
      have h' := h (singleCoalitionGame T)
      have hne : T.Nonempty := Finset.card_pos.1 (by omega)
      rw [sum_semivalue_singleCoalitionGame β hne, sum_semivalue_singleCoalitionGame γ hne, hT,
        ih (s + 1) (by omega), Nat.add_sub_cancel] at h'
      exact mul_left_cancel₀ (Nat.cast_ne_zero.2 (Nat.succ_ne_zero s)) (sub_left_injective h')
  ext G i
  refine Finset.sum_congr rfl fun S hS => ?_
  have := Finset.card_lt_univ_of_notMem (mem_powerset_erase.1 hS)
  exact congrArg (· * _) (key (Fintype.card N - 1 - S.card) S.card (by omega))

open scoped Nat in
/-- The Shapley value is a semivalue.

Reference: Monderer & Samet, *Variations on the Shapley Value* (2002), after Theorem 9. -/
theorem semivalue_eq_shapleyValue :
    semivalue (fun s => (s ! * (Fintype.card N - s - 1)! / (Fintype.card N)! : ℝ)) =
      (shapleyValue : CoalitionalGame N ℝ → N → ℝ) := by
  ext G i
  rw [shapleyValue_eq_sum_erase]
  rfl

/-- The Banzhaf value is a semivalue. All coalitions of the others have the same weight.

Reference: Monderer & Samet, *Variations on the Shapley Value* (2002), after Theorem 9. -/
theorem semivalue_eq_banzhafValue : semivalue (fun _ => 1 / 2 ^ (Fintype.card N - 1)) =
    (banzhafValue : CoalitionalGame N ℝ → N → ℝ) := by
  ext G i
  rw [banzhafValue, Finset.sum_div]
  exact Finset.sum_congr rfl fun S _ => one_div_mul_eq_div _ _

/-- The Shapley value is the only semivalue that shares the worth of all players.

Reference: Monderer & Samet, *Variations on the Shapley Value* (2002), Theorem 2. -/
theorem semivalue_eq_shapleyValue_iff {β : ℕ → ℝ} :
    (semivalue β : CoalitionalGame N ℝ → N → ℝ) = shapleyValue ↔
      ∀ G : CoalitionalGame N ℝ, ∑ i, semivalue β G i = G.worth Finset.univ := by
  constructor
  · intro h G
    rw [h, G.sum_shapleyValue]
  · intro h
    rw [← semivalue_eq_shapleyValue]
    refine semivalue_eq_of_sum_eq fun G => ?_
    rw [h, semivalue_eq_shapleyValue, G.sum_shapleyValue]

end

end GameTheoryLib.CoalitionalGame
