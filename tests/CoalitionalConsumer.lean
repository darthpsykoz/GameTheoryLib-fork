import GameTheoryLib.Coalitional
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Real.Lemmas

open GameTheoryLib

section Model

variable {N U : Type*}

-- Players can form an infinite type, and games are added and scaled coalition by coalition.
example [AddCommGroup U] (G H : CoalitionalGame N U) (S : Finset N) :
    (G - (2 : ℕ) • H).worth S = G.worth S - 2 • H.worth S := by simp

example {K : Type*} [Semiring K] [AddCommMonoid U] [Module K U] (a b : K)
    (G H : CoalitionalGame N U) : (a + b) • (G + H) = a • G + a • H + (b • G + b • H) := by
  rw [add_smul, smul_add, smul_add]

-- Finite sums of games are available, which the unanimity decomposition will need.
example [AddCommMonoid U] (s : Finset ℕ) (G : ℕ → CoalitionalGame N U) :
    (∑ k ∈ s, G k).worth ∅ = 0 := by simp

end Model

section Core

variable {N U : Type*} [Fintype N]

-- The core of a sum contains the sums of core vectors.
example [AddCommMonoid U] [PartialOrder U] [IsOrderedAddMonoid U] {G H : CoalitionalGame N U}
    {x y : N → U} (hx : x ∈ G.core) (hy : y ∈ H.core) : x + y ∈ (G + H).core := by
  refine ⟨?_, fun S => ?_⟩
  · simp only [Pi.add_apply, Finset.sum_add_distrib, hx.1, hy.1, CoalitionalGame.worth_add]
  · simp only [Pi.add_apply, Finset.sum_add_distrib, CoalitionalGame.worth_add]
    exact add_le_add (hx.2 S) (hy.2 S)

-- If the players are worth more alone than together, the core is empty.
example [AddCommGroup U] [LinearOrder U] [IsOrderedAddMonoid U] {G : CoalitionalGame N U}
    (h : G.worth Finset.univ < ∑ i, G.worth {i}) : G.core = ∅ := by
  by_contra hne
  exact h.not_ge (CoalitionalGame.imputations_nonempty_iff.mp
    ((Set.nonempty_iff_ne_empty.mpr hne).mono CoalitionalGame.core_subset_imputations))

-- Without players the only payoff vector is in the core.
example [AddCommGroup U] [PartialOrder U] (G : CoalitionalGame (Fin 0) U) : 0 ∈ G.core := by
  refine ⟨by simp, fun S => ?_⟩
  rw [Finset.eq_empty_of_isEmpty S]
  simp

-- The average of two core vectors is in the core.
example (G : CoalitionalGame N ℝ) {x y : N → ℝ} (hx : x ∈ G.core) (hy : y ∈ G.core) :
    (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y ∈ G.core :=
  G.convex_core hx hy (by norm_num) (by norm_num) (by norm_num)

-- A nonempty core has a vector that is best for player `i`.
example (G : CoalitionalGame N ℝ) (h : G.core.Nonempty) (i : N) :
    ∃ x ∈ G.core, ∀ y ∈ G.core, y i ≤ x i :=
  G.isCompact_core.exists_isMaxOn h (continuous_apply i).continuousOn

-- The assumptions of Bondareva (1963): single players are worth nothing, and no coalition is worth
-- more than all players.
example [DecidableEq N] {G : CoalitionalGame N ℝ} (h₁ : ∀ i, G.worth {i} = 0)
    (hG : ∀ S, G.worth S ≤ G.worth Finset.univ) :
    G.core = {x ∈ G.imputations | ∀ y ∈ G.imputations, ¬G.Dominates y x} :=
  Set.ext fun _ => CoalitionalGame.mem_core_iff_not_dominates fun S => by simpa [h₁] using hG S

end Core

section HartMasColell

variable {N K : Type*} [DecidableEq N] [Field K] [CharZero K] (G : CoalitionalGame N K)

-- For one player, the Hart–Mas-Colell potential is the worth.
example (i : N) : G.hartMasColellPotential {i} = G.worth {i} := by
  simpa using G.sum_hartMasColellPotential_sub_erase {i}

-- Any function with the defining property gives the Shapley values, whatever its formula is.
example {P : Finset N → K} (h₀ : P ∅ = 0)
    (h : ∀ A, ∑ i ∈ A, (P A - P (A.erase i)) = G.worth A) (A : Finset N) (i : N) :
    G.shapleyValueOn A i = P A - P (A.erase i) := by
  rw [← G.hartMasColellPotential_sub_erase_eq_shapleyValueOn,
    CoalitionalGame.eq_hartMasColellPotential h₀ fun B _ => h B,
    CoalitionalGame.eq_hartMasColellPotential h₀ fun B _ => h B]

-- Without the condition `P ∅ = 0`, the potential is not unique: a constant can be added.
example (c : K) (A : Finset N) :
    ∑ i ∈ A, ((G.hartMasColellPotential A + c) - (G.hartMasColellPotential (A.erase i) + c)) =
      G.worth A := by
  simpa using G.sum_hartMasColellPotential_sub_erase A

-- In an additive game, everyone receives what they are worth alone.
example (x : N → K) (h : ∀ S, G.worth S = ∑ i ∈ S, x i) {A : Finset N} {i : N} (hi : i ∈ A) :
    G.shapleyValueOn A i = x i := by
  have hP (B : Finset N) : ∑ j ∈ B, x j = G.hartMasColellPotential B :=
    CoalitionalGame.eq_hartMasColellPotential (P := fun B => ∑ j ∈ B, x j) (by simp) fun C _ => by
      rw [h C]
      exact Finset.sum_congr rfl fun j hj => by rw [← Finset.add_sum_erase C x hj]; ring
  rw [← G.hartMasColellPotential_sub_erase_eq_shapleyValueOn, ← hP, ← hP,
    ← Finset.add_sum_erase A x hi]
  ring

end HartMasColell

section ShapleyValue

variable {N K : Type*} [DecidableEq N] [Field K] [CharZero K]

-- The value of a player in a subgame depends only on the worths of its coalitions.
example [Fintype N] (G : CoalitionalGame N K) (A : Finset N) :
    ∑ i, (G.restrict A).shapleyValue i = G.worth A := by
  rw [CoalitionalGame.sum_shapleyValue]
  simp [CoalitionalGame.restrict]

-- Homogeneity follows from the axioms, although it is not one of them.
example [Fintype N] {φ : CoalitionalGame N K → N → K}
    (h : CoalitionalGame.SatisfiesShapleyAxioms φ) (c : K) (R : Finset N) (i : N) :
    φ (c • CoalitionalGame.unanimityGame R) i = c * φ (CoalitionalGame.unanimityGame R) i := by
  have h₁ := h.smul_unanimityGame 1 R i
  rw [one_smul] at h₁
  rw [h.smul_unanimityGame, h₁]
  split_ifs <;> ring

-- Paying everyone what they are worth alone is not efficient, so it is not the Shapley value.
example : ¬ CoalitionalGame.SatisfiesShapleyAxioms
    fun (G : CoalitionalGame (Fin 2) ℚ) i => G.worth {i} := by
  intro h
  have := h.sum_eq (CoalitionalGame.unanimityGame Finset.univ)
  simp [CoalitionalGame.unanimityGame, Finset.univ_fin2, Finset.insert_subset_iff] at this
  exact absurd this (by decide)

-- Efficient and symmetric rules that depend only on marginal contributions are additive.
example [Fintype N] {φ : CoalitionalGame N K → N → K} (h : CoalitionalGame.SatisfiesYoungAxioms φ)
    (G H : CoalitionalGame N K) : φ (G + H) = φ G + φ H := by
  rw [CoalitionalGame.satisfiesYoungAxioms_iff.1 h]
  exact CoalitionalGame.satisfiesShapleyAxioms_shapleyValue.map_add G H

-- The equal split does not depend only on marginal contributions, so it is not the Shapley value.
example : ¬ CoalitionalGame.DependsOnMarginals
    fun (G : CoalitionalGame (Fin 2) ℚ) _ => G.worth Finset.univ / 2 := by
  intro h
  have := h (CoalitionalGame.additiveGame ![1, 0]) 0 1 fun S hS => by
    simp [CoalitionalGame.additiveGame, Finset.sum_insert hS]
  simp [CoalitionalGame.additiveGame] at this

-- In the reduced game of one player, this player is worth the Shapley value.
example (G : CoalitionalGame N K) {A : Finset N} {i : N} (hi : i ∈ A) :
    (CoalitionalGame.hartMasColellReduced CoalitionalGame.shapleyValueOn G A {i}).worth {i} =
      G.shapleyValueOn A i := by
  rw [← G.shapleyValueOn_hartMasColellReduced (Finset.singleton_subset_iff.2 hi)
    (Finset.mem_singleton_self i), ← CoalitionalGame.sum_shapleyValueOn, Finset.sum_singleton]

end ShapleyValue

section PotentialGames

open CoalitionalGame StrategicGame

variable {N K : Type*} [DecidableEq N] [Fintype N] [Field K] [CharZero K]

-- If the members share by the Shapley value, the payoffs for staying out do not matter.
example (G : CoalitionalGame N K) (c : N → K) :
    (participationGame G.shapleyValueOn c).IsExactPotentialGame :=
  (isExactPotentialGame_participationGame_iff G.sum_shapleyValueOn c).mpr fun _ _ _ => rfl

-- Changing the payoffs for staying out never creates or destroys an exact potential.
example {G : CoalitionalGame N K} {ψ : Finset N → N → K} (hψ : ∀ S, ∑ i ∈ S, ψ S i = G.worth S)
    (c c' : N → K) (h : (participationGame ψ c).IsExactPotentialGame) :
    (participationGame ψ c').IsExactPotentialGame :=
  (isExactPotentialGame_participationGame_iff hψ c').mpr
    ((isExactPotentialGame_participationGame_iff hψ c).mp h)

-- A game in which all players have the same payoff has an exact potential.
example (S : N → Type*) (u : (∀ i, S i) → K) :
    ∃ v : (∀ i, S i) → CoalitionalGame N K,
      (∀ T : Finset N, DependsOn (fun σ => (v σ).worth T) T) ∧
        ∀ σ i, u σ = (v σ).shapleyValue i :=
  isExactPotentialGame_iff_exists_shapleyValue (G := ⟨S, fun σ _ => u σ⟩).mp
    ⟨u, fun _ _ _ => rfl⟩

end PotentialGames

section ConvexGames

variable {N U : Type*} [AddCommGroup U] [PartialOrder U] [IsOrderedAddMonoid U]
  {G : CoalitionalGame N U}

-- Convexity does not need finitely many players.
example [DecidableEq N] (h : G.IsConvex) {S : Finset N} {i : N} (hi : i ∉ S) :
    G.worth {i} ≤ G.worth (insert i S) - G.worth S := by
  simpa using CoalitionalGame.isConvex_iff_marginal_le.mp h (Finset.empty_subset S) i hi

-- In a convex game, some vector in the core gives a coalition exactly its worth.
example [DecidableEq N] [Fintype N] (h : G.IsConvex) (S : Finset N) :
    ∃ x ∈ G.core, ∑ i ∈ S, x i = G.worth S :=
  let ⟨x, hx, hS, _⟩ := CoalitionalGame.isConvex_iff_forall_exists_mem_core.mp h
    (Finset.Subset.refl S)
  ⟨x, hx, hS⟩

-- In a convex game, two coalitions that receive exactly their worths leave none to be gained
-- together.
example {V : Type*} [AddCommGroup V] [LinearOrder V] [IsOrderedAddMonoid V] [DecidableEq N]
    [Fintype N] {G : CoalitionalGame N V} (h : G.IsConvex) {x : N → V} (hx : x ∈ G.core)
    {S T : Finset N} (hS : ∑ i ∈ S, x i = G.worth S) (hT : ∑ i ∈ T, x i = G.worth T) :
    ∑ i ∈ S ∪ T, x i = G.worth (S ∪ T) :=
  ((CoalitionalGame.isConvex_iff_core_regular.mp h).2 x hx S T hS hT).1

-- If a game is not convex but has a nonempty core, some vector in the core gives two coalitions
-- exactly their worths, but not both their union and their intersection.
example {V : Type*} [AddCommGroup V] [LinearOrder V] [IsOrderedAddMonoid V] [DecidableEq N]
    [Fintype N] {G : CoalitionalGame N V} (h : ¬ G.IsConvex) (hne : G.core.Nonempty) :
    ∃ x ∈ G.core, ∃ S T, ∑ i ∈ S, x i = G.worth S ∧ ∑ i ∈ T, x i = G.worth T ∧
      ¬ (∑ i ∈ S ∪ T, x i = G.worth (S ∪ T) ∧ ∑ i ∈ S ∩ T, x i = G.worth (S ∩ T)) := by
  by_contra hreg
  exact h (CoalitionalGame.isConvex_iff_core_regular.mpr ⟨hne, fun x hx S T hS hT =>
    by_contra fun hn => hreg ⟨x, hx, S, T, hS, hT, hn⟩⟩)

-- The player who enters first receives what they are worth alone.
example [Fintype N] {e : N → ℕ} (he : Function.Injective e) {i : N} (hi : ∀ j, e i ≤ e j) :
    G.marginalVector e i = G.worth {i} := by
  simpa using G.sum_marginalVector_of_forall_le he (S := {i}) fun k hk j hj => by
    rw [Finset.mem_singleton] at hk ⊢
    exact he (le_antisymm (hk ▸ hj) (hi j))

-- In a convex game, a feasible vector is in the core exactly if no vector of the core
-- dominates it.
example {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq N] [Fintype N]
    {G : CoalitionalGame N K} (h : G.IsConvex) {x : N → K}
    (hx : ∑ i, x i ≤ G.worth Finset.univ) : x ∈ G.core ↔ ∀ y ∈ G.core, ¬G.Dominates y x :=
  (h.isStableSet_iff.mpr rfl x).trans (and_iff_right hx)

-- An empty core shows that a game is not convex.
example [DecidableEq N] [Fintype N] (h : G.core = ∅) : ¬ G.IsConvex := fun hG =>
  hG.core_nonempty.ne_empty h

end ConvexGames

section BalancedGames

variable {N : Type*} [Fintype N] [DecidableEq N] {G : CoalitionalGame N ℝ}

-- A game whose core is empty has balanced weights with a larger total worth.
example (h : G.core = ∅) : ∃ w : Finset N → ℝ, CoalitionalGame.IsBalancedWeights w ∧
    G.worth Finset.univ < ∑ S, w S * G.worth S := by
  have h' : ¬ G.IsBalanced := fun hG =>
    (CoalitionalGame.core_nonempty_iff_isBalanced.mpr hG).ne_empty h
  simpa [CoalitionalGame.IsBalanced] using h'

-- Convex games are balanced.
example (h : G.IsConvex) : G.IsBalanced :=
  CoalitionalGame.isBalanced_of_core_nonempty h.core_nonempty

-- Balanced weights share an additive worth exactly.
example {w : Finset N → ℝ} (hw : CoalitionalGame.IsBalancedWeights w) :
    ∑ S, w S * (S.card : ℝ) = Fintype.card N := by
  simpa using hw.sum_mul_sum fun _ => 1

-- In a balanced game, a coalition and the other players gain by joining.
example (h : G.IsBalanced) (S : Finset N) :
    G.worth S + G.worth Sᶜ ≤ G.worth Finset.univ := by
  obtain ⟨x, hx, hle⟩ := CoalitionalGame.core_nonempty_iff_isBalanced.mpr h
  rw [← hx, ← Finset.sum_add_sum_compl S]
  exact add_le_add (hle S) (hle Sᶜ)

-- An empty core is shown by reduced weights, and there are finitely many of them.
example (h : G.core = ∅) : ∃ w ∈ {w : Finset N → ℝ | CoalitionalGame.IsReducedWeights w},
    G.worth Finset.univ < ∑ S, w S * G.worth S := by
  by_contra! h'
  exact (CoalitionalGame.core_nonempty_iff_forall_isReducedWeights.mpr h').ne_empty h

-- Finiteness needs no field: there are finitely many reduced weights in the natural numbers.
example : {w : Finset N → ℕ | CoalitionalGame.IsReducedWeights w}.Finite :=
  CoalitionalGame.finite_setOf_isReducedWeights

-- Reduced weights give nothing to the empty coalition.
example {w : Finset N → ℝ} (hw : CoalitionalGame.IsReducedWeights w) : w ∅ = 0 := by
  have h := hw.eq_of_forall (fun S => if S = ∅ then 0 else w S)
    ⟨fun S => by split_ifs; exacts [le_rfl, hw.isBalancedWeights.nonneg S], fun i => by
      rw [← hw.isBalancedWeights.sum_eq_one i]
      exact Finset.sum_congr rfl fun S hS =>
        ite_eq_right (Finset.ne_empty_of_mem (Finset.mem_filter.mp hS).2)⟩
    fun S hS => by simp [hS]
  simpa using (congrFun h ∅).symm

end BalancedGames

section Nucleolus

open CoalitionalGame MathlibExtras

variable {N : Type*} [Fintype N] [DecidableEq N] {G : CoalitionalGame N ℝ} {x y : N → ℝ}

-- The nucleolus also makes the largest excess as small as possible, so it finds a vector of the core.
example (h : G.core.Nonempty) : ∃ x ∈ G.nucleolus, x ∈ G.core := by
  obtain ⟨x, hx, -⟩ := G.existsUnique_mem_prenucleolus
  exact ⟨x, nucleolus_eq_prenucleolus h ▸ hx, mem_core_of_mem_prenucleolus h hx⟩

-- Every other efficient vector has a larger list of excesses.
example (hx : x ∈ G.prenucleolus) (hy : ∑ i, y i = G.worth Finset.univ) (h : y ≠ x) :
    sortedValues (G.excess x) < sortedValues (G.excess y) :=
  (hx.2 y hy).lt_of_not_ge fun hle =>
    h (prenucleolus_subsingleton ⟨hy, fun z hz => hle.trans (hx.2 z hz)⟩ hx)

-- Zero is the prenucleolus of the zero game: every level is empty or consists of all coalitions.
example [Nonempty N] : (0 : N → ℝ) ∈ (0 : CoalitionalGame N ℝ).prenucleolus := by
  refine mem_prenucleolus_iff.mpr ⟨by simp, fun a ⟨S, hS⟩ => ?_⟩
  refine (isBalancedCollection_iff ⟨S, hS, (mem_excessLevel.mp hS).1⟩).mpr fun y hy h T _ => ?_
  have ha : a ≤ 0 := by simpa [excess] using (mem_excessLevel.mp hS).2
  have hle (i : N) : 0 ≤ y i := by
    simpa using h {i} (mem_excessLevel.mpr ⟨Finset.singleton_nonempty i, by simpa [excess] using ha⟩)
  exact Finset.sum_eq_zero fun i _ =>
    (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hle i).mp hy i (Finset.mem_univ i)

-- Creditors with equal claims receive equal amounts.
example {E : ℝ} {d : N → ℝ} (h₀ : 0 ≤ E) (hd : ∀ i, 0 ≤ d i) {hE : E ≤ ∑ i, d i}
    (hx : x ∈ (bankruptcy E d hE).nucleolus) {i j : N} (hij : i ≠ j) (h : d i = d j) :
    x i = x j := by
  have hc := ((mem_nucleolus_bankruptcy_iff h₀ hd).mp hx).2
  have h₁ := hc i j hij
  have h₂ := hc j i hij.symm
  rw [h] at h₁
  rw [h, add_comm] at h₂
  exact h₁.trans h₂.symm

-- A small estate pays nobody more than half of their claim.
example {E : ℝ} {d : N → ℝ} (h₀ : 0 ≤ E) (hd : ∀ i, 0 ≤ d i) {hE : E ≤ ∑ i, d i}
    (h : E ≤ (∑ i, d i) / 2) : ∃ x ∈ (bankruptcy E d hE).nucleolus, ∀ i, x i ≤ d i / 2 :=
  let ⟨_, hl⟩ := exists_mem_nucleolus_bankruptcy_of_le h₀ hd h
  ⟨_, hl, fun _ => min_le_left _ _⟩

end Nucleolus

section Bargaining

open BargainingGame

variable {N : Type*} [Fintype N] {G : BargainingGame N}

-- Any solution with Nash's properties gives everybody more than no agreement.
example {φ : BargainingGame N → N → ℝ} (h : SatisfiesNashAxioms φ) (i : N) :
    G.disagreement i < φ G i := by
  rw [satisfiesNashAxioms_iff.1 h]
  exact G.isNashSolution_nashSolution.lt i

-- Doubling the utility of everybody doubles the payoffs at the Nash solution.
example : (G.rescale (fun _ => 2) 0 fun _ => two_pos).nashSolution =
    fun i => 2 * G.nashSolution i := by
  rw [nashSolution_rescale, add_zero]
  rfl

-- In a symmetric game, all players get the same share of the utopia point.
example [Nonempty N] (hG : G.IsSymmetric) (i j : N) :
    G.kalaiSmorodinsky i = G.kalaiSmorodinsky j :=
  kalaiSmorodinsky_apply_eq hG i j

-- For two players in a symmetric game, both solutions agree.
example {G : BargainingGame (Fin 2)} (hG : G.IsComprehensive) (hs : G.IsSymmetric) :
    G.nashSolution = G.kalaiSmorodinsky := by
  have h₁ (i : Fin 2) := nashSolution_apply_eq hs i 0
  have h₂ (i : Fin 2) := kalaiSmorodinsky_apply_eq hs i 0
  rcases le_total (G.nashSolution 0) (G.kalaiSmorodinsky 0) with h | h
  · exact (G.isEfficient_nashSolution _ G.kalaiSmorodinsky_mem fun i => by
      rwa [h₁, h₂]).symm
  · exact isEfficient_kalaiSmorodinsky hG _ G.isNashSolution_nashSolution.1 fun i => by
      rwa [h₁, h₂]

-- A solution with Kalai's properties never reverses the order of the gains of two players.
example [Nonempty N] {φ : BargainingGame N → N → ℝ} (h : SatisfiesKalaiAxioms φ) {i j : N}
    {H : BargainingGame N} (hG : G.IsComprehensive) (hG₀ : G.disagreement = 0)
    (hH : H.IsComprehensive) (hH₀ : H.disagreement = 0) (hij : φ G i ≤ φ G j) :
    φ H i ≤ φ H j := by
  obtain ⟨p, hp, hφ⟩ := satisfiesKalaiAxioms_iff.1 h
  have hle : p i ≤ p j := by
    have := hφ G hG hG₀ ▸ hij
    simp only [proportional_apply, hG₀, Pi.zero_apply, zero_add] at this
    exact le_of_mul_le_mul_left this (maxGain_pos hG hp)
  simp only [hφ H hH hH₀, proportional_apply, hH₀, Pi.zero_apply, zero_add]
  exact mul_le_mul_of_nonneg_left hle (maxGain_pos hH hp).le

-- If equal gains also have the largest sum, then they are the Nash solution.
example {x : N → ℝ} (hx : x ∈ G.alternatives)
    (heq : ∀ i j, x i - G.disagreement i = x j - G.disagreement j)
    (hmax : ∀ y ∈ G.alternatives, ∑ i, y i ≤ ∑ i, x i) : x = G.nashSolution :=
  isEgalitarianUtilitarian_iff.1 ⟨hx, 1, fun _ => one_pos, by simpa using heq,
    by simpa using hmax⟩

-- If one player leaves with the payoff from the Nash solution, the others keep theirs.
example (hG : G.IsComprehensive) (k : N) [Fintype ({k}ᶜ : Set N)] (i : ({k}ᶜ : Set N)) :
    (G.renegotiate hG G.nashSolution G.isNashSolution_nashSolution.1
      G.isNashSolution_nashSolution.lt {k}ᶜ).nashSolution i = G.nashSolution i :=
  congrFun (nashSolution_renegotiate hG _) i

-- Without symmetry, there are still weights with which the Nash solution is the only candidate.
example {φ : BargainingGame N → N → ℝ} (h : SatisfiesNashAxiomsWithoutSymmetry φ) :
    ∃ w : N → ℝ, ∀ x ∈ G.alternatives, (∀ i, G.disagreement i < x i) →
      (∀ y ∈ G.alternatives,
        ∑ i, w i * ((y i - G.disagreement i) / (x i - G.disagreement i)) ≤ ∑ i, w i) →
      φ G = x := by
  obtain ⟨w, hw, rfl⟩ := satisfiesNashAxiomsWithoutSymmetry_iff.1 h
  exact ⟨w, fun x hx hlt hy => ((eq_weightedNashSolution_iff_sum_le hw hx hlt).2 hy).symm⟩

-- An agreement with the largest welfare stays the solution if other agreements are ruled out.
example {W : (N → ℝ) → ℝ} (hW : IsWelfare W) {H : BargainingGame N}
    (hd : G.disagreement = H.disagreement) (h : G.alternatives ⊆ H.alternatives)
    (hmem : H.welfareSolution W ∈ G.alternatives) :
    H.IsEfficient (G.welfareSolution W) :=
  hW.welfareSolution_eq_of_subset hd h hmem ▸ hW.isEfficient H

end Bargaining

section CoalitionStructures

open CoalitionalGame

variable {N : Type*} [Fintype N] [DecidableEq N] {G : CoalitionalGame N ℝ}

-- If there is an imputation, the bargaining set for all players is not empty.
example (h : G.imputations.Nonempty) : ∃ x ∈ G.imputations, x ∈ G.bargainingSet ⊤ := by
  rw [← imputationsFor_top] at h
  obtain ⟨x, hx⟩ := bargainingSet_nonempty h
  exact ⟨x, imputationsFor_top G ▸ hx.1, hx⟩

-- In a superadditive game, only structures that lose nothing can have a nonempty core.
example (hG : G.IsSuperadditive) {P : Finpartition (Finset.univ : Finset N)}
    (h : (G.coreFor P).Nonempty) : ∑ B ∈ P.parts, G.worth B = G.worth Finset.univ := by
  rw [sum_parts_eq_of_coreFor_nonempty h, superadditiveCover_eq_iff.2 hG]

-- Two players at a time are enough to recognize the core.
example {x : N → ℝ} (hx : ∑ i, x i = G.worth Finset.univ) :
    x ∈ G.core ↔ ∀ i j, i ≠ j →
      (fun k : ({i, j} : Finset N) => x k) ∈ (G.reducedGame {i, j} x).core :=
  ⟨fun h _ _ _ => restrict_mem_core_reducedGame h _, mem_core_of_forall_pair hx⟩

end CoalitionStructures

section CoreAxioms

open CoalitionalSolution

variable {N : Type*} [Fintype N] [DecidableEq N]

-- An efficient payoff vector gives the reduced game of Davis and Maschler.
example {G : CoalitionalGame N ℝ} {x : N → ℝ} (hx : x ∈ G.core) (S : Finset N) :
    (fun i : S => x i) ∈ (G.reducedAlong (Function.Embedding.subtype (· ∈ S)) x).core := by
  rw [CoalitionalGame.reducedAlong_subtype hx.1]
  exact CoalitionalGame.restrict_mem_core_reducedGame hx S

-- For infinitely many people, two solutions with these properties agree.
example {σ τ : CoalitionalSolution ℕ} (hσ : SatisfiesCoreAxioms σ) (hτ : SatisfiesCoreAxioms τ)
    {N : Finset ℕ} {G : CoalitionalGame N ℝ} (hG : G.core.Nonempty) : σ N G = τ N G := by
  have hU : ∃ T : Finset ℕ, T.card = 3 := ⟨Finset.range 3, by simp⟩
  rw [(satisfiesCoreAxioms_iff hU).1 hσ N G hG, (satisfiesCoreAxioms_iff hU).1 hτ N G hG]

end CoreAxioms

section Markets

open CoalitionalGame

variable {N : Type*} [Finite N] {G H : CoalitionalGame N ℝ}

-- Every convex game comes from a market.
example [DecidableEq N] (h : G.IsConvex) : ∃ m : Market N N, m.game = G :=
  isTotallyBalanced_iff_exists_market.1 h.isTotallyBalanced

-- Other goods do not lead to other games: the players can always be the goods.
example {L : Type*} (m : Market N L) : ∃ m' : Market N N, m'.game = m.game :=
  isTotallyBalanced_iff_exists_market.1 m.isTotallyBalanced_game

-- The minimum of two market games is a market game.
example {F : CoalitionalGame N ℝ} (m m' : Market N N)
    (h : ∀ S, F.worth S = min (m.game.worth S) (m'.game.worth S)) :
    ∃ m'' : Market N N, m''.game = F :=
  isTotallyBalanced_iff_exists_market.1 (m.isTotallyBalanced_game.of_worth_eq_min
    m'.isTotallyBalanced_game h)

end Markets

section AssignmentGames

open Assignment

variable {P Q : Type*} [Fintype P] [Fintype Q] {a : P → Q → ℝ}

-- Two matchings with competitive prices earn the same.
example {M M' : Finset (P × Q)} {p p' : Q → ℝ} (h : IsCompetitive a M p)
    (h' : IsCompetitive a M' p') : earnings a M = earnings a M' :=
  h.earnings_eq.trans h'.earnings_eq.symm

-- Prices stay competitive for each best matching.
example {M M' : Finset (P × Q)} {p : Q → ℝ} (h : IsCompetitive a M p) (hM' : IsMatching M')
    (he : earnings a M' = earnings a M) : IsCompetitive a M' p := by
  obtain ⟨x, hx, hp⟩ := isCompetitive_iff.1 h
  exact isCompetitive_iff.2
    ⟨x, isStable_iff.2 ⟨(isStable_iff.1 hx).1, hM', he.trans h.earnings_eq⟩, hp⟩

-- All players together earn enough for all marginal contributions of the buyers.
example [DecidableEq P] [DecidableEq Q] : ∑ i : P, ((game a).worth Finset.univ -
    (game a).worth (Finset.univ.erase (.inl i))) ≤ (game a).worth Finset.univ := by
  obtain ⟨x, hx⟩ := exists_isBuyerOptimal a
  obtain ⟨h₀, -, hsum⟩ := mem_core_iff.1 hx.1
  rw [← Finset.sum_congr rfl fun i _ => hx.eq_sub i, ← hsum, Fintype.sum_sum_type]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => h₀ _)

-- A new buyer does not lower the best payoff of all sellers together.
example {b : Option P → Q → ℝ} {x : P ⊕ Q → ℝ} {y : Option P ⊕ Q → ℝ}
    (hx : IsSellerOptimal (withoutNew b) x) (hy : IsSellerOptimal b y) :
    ∑ j, x (.inr j) ≤ ∑ j, y (.inr j) :=
  Finset.sum_le_sum fun j _ => (hx.compare_new hy).1 j

-- An old buyer who loses the object to the new buyer does not get more afterwards.
example {b : Option P → Q → ℝ} {M : Finset (P × Q)} {M' : Finset (Option P × Q)} {x : P ⊕ Q → ℝ}
    {y : Option P ⊕ Q → ℝ} (h : IsStable (withoutNew b) M x) (h' : IsStable b M' y) {i : P} {j : Q}
    (hj : (i, j) ∈ M) (hj' : (none, j) ∈ M') : y (.inl (some i)) ≤ x (.inl i) :=
  IsAffected.compare h h' (.buyer (.first hj') hj)

end AssignmentGames

section Covers

open CoalitionalGame

variable {N : Type*} [Fintype N] [DecidableEq N] {G : CoalitionalGame N ℝ}

-- If all players together get the missing amount from outside, then a stable split exists.
example : ∃ x : N → ℝ, (∀ S, G.worth S ≤ ∑ i ∈ S, x i) ∧
    ∑ i, x i = G.worth Finset.univ + (G.stableWorth - G.worth Finset.univ) := by
  obtain ⟨⟨x, hx, hsum⟩, -⟩ := G.isLeast_stableWorth
  exact ⟨x, hx, hsum.trans (by ring)⟩

-- The totally balanced cover of a cover is the cover itself.
example : G.totallyBalancedCover.totallyBalancedCover = G.totallyBalancedCover :=
  totallyBalancedCover_eq_iff.2 G.isTotallyBalanced_totallyBalancedCover

-- If leaving is expensive enough, then some split is stable.
example [Nontrivial N] : ∃ ε, (G.epsilonCore ε).Nonempty := ⟨_, G.leastCore_nonempty⟩

end Covers

section WithoutTransfers

variable {N L : Type*} [Fintype N]

-- Nobody gets less than alone in the core.
example {V : NTUGame N} {b x : N → ℝ} (hb : ∀ i, V.feasible {i} = {x | x i ≤ b i})
    (hx : x ∈ V.core) (i : N) : b i ≤ x i := by
  obtain ⟨k, hk, h⟩ := hx.2 {i} (Finset.singleton_nonempty i) b (by rw [hb]; exact le_refl (b i))
  obtain rfl := Finset.mem_singleton.1 hk
  exact h

-- After the exchange, nobody is worse off than before.
example [Nonempty N] (E : ExchangeEconomy N L) : ∃ z ∈ E.allocations Finset.univ,
    ∀ i, E.utility i (E.endowment i) ≤ E.utility i (z i) := by
  classical
  obtain ⟨z, hz, h⟩ := E.exists_stable_allocation
  refine ⟨z, hz, fun i => ?_⟩
  have h₀ (k : N) : 0 ≤ (Pi.single i (E.endowment i) : N → L → ℝ) k := by
    rcases eq_or_ne k i with rfl | hk
    · simpa using E.endowment_nonneg k
    · simp [Pi.single_eq_of_ne hk]
  obtain ⟨k, hk, h⟩ := h {i} (Finset.singleton_nonempty i) (Pi.single i (E.endowment i))
    ⟨h₀, fun k hk => Pi.single_eq_of_ne (by simpa using hk) _, by simp⟩
  obtain rfl := Finset.mem_singleton.1 hk
  simpa using h

end WithoutTransfers

section Networks

open CoalitionalGame

-- Every flow game is a market game.
example {N V E : Type*} [Finite N] [DecidableEq N] [DecidableEq V] [Finite V] [Fintype E]
    (P : FlowProblem N V E) : ∃ m : Market N N, m.game = P.game :=
  isTotallyBalanced_iff_exists_market.1 P.isTotallyBalanced_game

-- A convex game without negative worths comes from a flow problem.
example {N : Type*} [Fintype N] [DecidableEq N] {G : CoalitionalGame N ℝ} (h : G.IsConvex)
    (hG : ∀ i, 0 ≤ G.worth {i}) :
    ∃ (k : ℕ) (P : FlowProblem N (Fin (k + 2)) (Fin (k + 1) × N)), P.game = G :=
  isTotallyBalanced_and_nonneg_iff_exists_flowProblem.1 ⟨h.isTotallyBalanced, hG⟩

-- The cost of the whole network can be shared such that no coalition pays more than alone.
example {N : Type*} [Fintype N] (T : SpanningTreeSystem N) : ∃ y : N → ℝ, 0 ≤ y ∧
    ∑ i, y i = T.minCost Finset.univ ∧ ∀ S, ∑ i ∈ S, y i ≤ T.minCost S := by
  obtain ⟨x, ⟨hx, hS⟩, hx₀⟩ := T.exists_mem_core
  refine ⟨-x, neg_nonneg.2 hx₀, ?_, fun S => ?_⟩
  · simp only [Pi.neg_apply, Finset.sum_neg_distrib, hx, SpanningTreeSystem.game, neg_neg]
  · simp only [Pi.neg_apply, Finset.sum_neg_distrib]
    exact neg_le.1 (hS S)

end Networks

section VotingGames

open CoalitionalGame

variable {N : Type*} [Fintype N] [DecidableEq N]

-- A dictator has all the power, by both indices.
example (i : N) : (unanimityGame {i} : CoalitionalGame N ℚ).banzhafValue i = 1 ∧
    (unanimityGame {i} : CoalitionalGame N ℚ).shapleyValue i = 1 := by
  refine ⟨by simp [banzhafValue_unanimityGame], ?_⟩
  have := satisfiesShapleyAxioms_shapleyValue.smul_unanimityGame (K := ℚ) 1 {i} i
  simpa using this

-- If one member can be replaced, then nobody has a veto, and the core is empty.
example {G : CoalitionalGame N ℝ} (hG : G.IsVotingGame) (h : G.worth Finset.univ = 1)
    (hrep : ∀ i, ∃ S, i ∉ S ∧ G.worth S = 1) : G.core = ∅ := by
  rw [← Set.not_nonempty_iff_eq_empty, hG.core_nonempty_iff h]
  rintro ⟨i, hi⟩
  obtain ⟨S, hS, h₁⟩ := hrep i
  exact zero_ne_one ((hi S hS).symm.trans h₁)

-- The index of Banzhaf does not share one unit: with three players who must agree, each has `1 / 4`.
example (i : Fin 3) :
    (unanimityGame Finset.univ : CoalitionalGame (Fin 3) ℚ).banzhafValue i = 1 / 4 := by
  rw [banzhafValue_unanimityGame]
  norm_num

end VotingGames

section WeightedMajority

open CoalitionalGame

variable {N : Type*} [Fintype N] [DecidableEq N]

-- If all players have one vote, then the nucleolus gives them the same weight.
example {m : ℕ} (hN : Fintype.card N = 2 * m + 1) :
    (majorityGame (m + 1) m.succ_pos fun _ : N => 1).nucleolus =
      {fun _ => (1 / Fintype.card N : ℝ)} := by
  have hG := isStrongVotingGame_majorityGame (N := N) (votes := fun _ => 1) m.succ_pos
    (by simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, hN]; omega)
  obtain ⟨x, hx, -⟩ := hG.existsUnique_mem_nucleolus
  refine nucleolus_subsingleton.eq_singleton_of_mem ?_
  have hx₁ : ∑ i, x i = 1 := hx.1.1.trans hG.worth_univ
  suffices x = fun _ => 1 / (Fintype.card N : ℝ) from this ▸ hx
  funext i
  have h (j : N) : x j = x i := by
    refine AreInterchangeable.eq_of_mem_nucleolus (fun S hj hi => ?_) hx
    simp only [majorityGame, Finset.sum_insert hj, Finset.sum_insert hi]
  simp only [h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hx₁
  rw [eq_div_iff (by simp [hN]; positivity), mul_comm]
  exact hx₁

-- Two vectors of homogeneous weights with sum one are equal, if null players have no weight.
example {G : CoalitionalGame N ℝ} (hG : G.IsStrongVotingGame) {p q : ℝ} {x y : N → ℝ}
    (hx : G.IsRepresentation p x) (hy : G.IsRepresentation q y) (hx' : G.IsHomogeneous x)
    (hy' : G.IsHomogeneous y) (hn : ∀ i, G.IsNullPlayer i → x i = 0 ∧ y i = 0)
    (hx₁ : ∑ i, x i = 1) (hy₁ : ∑ i, y i = 1) : x = y :=
  nucleolus_subsingleton
    (hG.mem_nucleolus_of_isHomogeneous hx hx' (fun i hi => (hn i hi).1) hx₁)
    (hG.mem_nucleolus_of_isHomogeneous hy hy' (fun i hi => (hn i hi).2) hy₁)

end WeightedMajority

section CostsAndSavings

open CoalitionalGame

variable {N : Type*} [Fintype N]

-- If everybody uses all parts, then all pay the same.
example {E : Type*} [Fintype E] [DecidableEq N] (cost : E → ℝ) (i : N) :
    (costGame cost fun _ => Finset.univ).shapleyValue i = (∑ e, cost e) / Fintype.card N := by
  simp [shapleyValue_costGame, Finset.sum_div]

-- If the queue is already sorted by loss divided by time, then nobody can save anything.
example [LinearOrder N] [LocallyFiniteOrder N] {time loss : N → ℝ}
    (h : ∀ i j, i < j → loss j * time i ≤ loss i * time j) : sequencingGame time loss = 0 := by
  ext S
  rw [sequencingGame_worth, worth_zero]
  refine Finset.sum_eq_zero fun q hq => max_eq_left (sub_nonpos.2 (h _ _ ?_))
  exact (Finset.mem_filter.1 hq).2.1

end CostsAndSavings

section SeveralOptions

open CoalitionalGame

variable {N : Type*} [Fintype N]

-- If two winning coalitions always have a common member, then a vote over two options is safe.
example {G : CoalitionalGame N ℝ} (h : (2 : ℕ∞) < G.nakamuraNumber) (u : N → Bool → ℝ) :
    ∃ b, ∀ a, ¬ G.Defeats u a b := by
  obtain ⟨b, -, hb⟩ := exists_forall_not_defeats (B := Finset.univ) Finset.univ_nonempty
    (by simpa using h) u
  exact ⟨b, fun a => hb a (Finset.mem_univ a)⟩

-- With a veto, no chain of defeats leads back to its start.
example {G : CoalitionalGame N ℝ} {i : N} (hi : G.HasVeto i) {A : Type*} [Fintype A]
    (u : N → A → ℝ) (a : A) : ¬ Relation.TransGen (G.Defeats u) a a :=
  not_transGen_defeats (by rw [hi.nakamuraNumber_eq_top]; exact ENat.natCast_lt_top _) u a

end SeveralOptions

section Links

open CoalitionalGame

variable {N : Type*} [Fintype N] [DecidableEq N]

-- A player without links receives what the player is worth alone.
example (G : CoalitionalGame N ℝ) {g : SimpleGraph N} {i : N} (h : ∀ j, ¬ g.Adj i j) :
    G.myersonValue g i = G.worth {i} := by
  rw [G.myersonValue_eq_shapleyValueOn_of_complete (S := {i}) (by simp [h]) (by simp) (by simp)]
  simpa using G.sum_shapleyValueOn {i}

-- If two rules are fair, then each of them gives the Shapley value for the complete graph.
example {G : CoalitionalGame N ℝ} {φ : SimpleGraph N → N → ℝ} (h : G.IsFairAllocation φ) :
    φ ⊤ = G.shapleyValue := by
  rw [G.isFairAllocation_iff.1 h, myersonValue_top]

end Links

section Unions

open CoalitionalGame

variable {N B : Type*} [Fintype N] [DecidableEq N] [Fintype B] [DecidableEq B]

-- If a union never adds anything, then its members receive nothing in total.
example (u : N → B) {G : CoalitionalGame N ℝ} {b : B} (h : (unionGame u G).IsNullPlayer b) :
    ∑ i with u i = b, owenValue u G i = 0 := by
  rw [sum_owenValue_eq_shapleyValue]
  exact h.shapleyValueOn_eq_zero Finset.univ

-- If the core of a convex game has one vector, then the unions do not matter.
example {G : CoalitionalGame N ℝ} (hG : G.IsConvex) (h : G.core.Subsingleton) (u v : N → B) :
    owenValue u G = owenValue v G :=
  h (hG.owenValue_mem_core u) (hG.owenValue_mem_core v)

end Unions

section Weights

open CoalitionalGame

variable {N : Type*} [Fintype N] [DecidableEq N]

-- If each player always adds the same amount, then the weights do not matter.
example {G : CoalitionalGame N ℝ} {a w : N → ℝ} (hw : ∀ i, 0 < w i)
    (h : ∀ i S, i ∉ S → G.worth (insert i S) - G.worth S = a i) : weightedShapleyValue w G = a :=
  funext fun i => le_antisymm (weightedShapleyValue_le hw fun S hS => (h i S hS).le)
    (le_weightedShapleyValue hw fun S hS => (h i S hS).ge)

-- If the Weber set has one vector and the core is not empty, then the core has the same vector.
example {G : CoalitionalGame N ℝ} {x : N → ℝ} (h : G.weberSet = {x}) (hG : G.core.Nonempty) :
    G.core = {G.shapleyValue} := by
  have hx : G.shapleyValue = x := by simpa [h] using G.shapleyValue_mem_weberSet
  rw [hx]
  exact hG.subset_singleton_iff.1 (h ▸ G.core_subset_weberSet)

-- If the core of a convex game has one vector, then the weights do not matter.
example {G : CoalitionalGame N ℝ} (hG : G.IsConvex) (h : G.core.Subsingleton) {v w : N → ℝ}
    (hv : ∀ i, 0 < v i) (hw : ∀ i, 0 < w i) : weightedShapleyValue v G = weightedShapleyValue w G :=
  h (hG.weightedShapleyValue_mem_core hv) (hG.weightedShapleyValue_mem_core hw)

-- A semivalue can be read off from the sums of its payoffs. For example, this holds for the Banzhaf
-- value.
example {β : ℕ → ℝ}
    (h : ∀ G : CoalitionalGame N ℝ, ∑ i, semivalue β G i = ∑ i, G.banzhafValue i) :
    (semivalue β : CoalitionalGame N ℝ → N → ℝ) = banzhafValue := by
  rw [← semivalue_eq_banzhafValue] at h ⊢
  exact semivalue_eq_of_sum_eq h

end Weights

section BatonGame

open GameTheoryLib.Coalitional

-- Two of five players work together, and another player starts. Their chance is `3 / 4`.
example : BatonGame.chance 2 2 = 3 / 4 := by
  norm_num [BatonGame.chance]

-- If a group cannot win with more than the probability `1 / 2`, then a smaller one cannot either.
example {s t t' : ℕ} (h : t' ≤ t) (hs : BatonGame.chance s t ≤ 1 / 2) :
    BatonGame.chance s t' ≤ 1 / 2 :=
  (BatonGame.chance_mono s h).trans hs

end BatonGame

section CoinFlipping

open GameTheoryLib.Coalitional

-- Two players flip one coin each, and the answer is yes if both coins show heads. Player 0 can
-- change the probability of yes from `1 / 4` to `1 / 2`.
private def twoCoins : CoinGame (Fin 2) :=
  .node 0 (.node 1 (.leaf true) (.leaf false)) (.leaf false)

example : twoCoins.best ∅ true = 1 / 4 ∧ twoCoins.best {0} true = 1 / 2 := by
  constructor <;> norm_num [twoCoins, CoinGame.best]

-- For two complementary groups, the product of the best probabilities is at least `p`.
example {N : Type*} [Fintype N] [DecidableEq N] (S : Finset N) (G : CoinGame N) :
    G.best ∅ true ≤ G.best S true * G.best Sᶜ true := by
  have h := CoinGame.pow_le_prod_best (fun b : Bool => if b then S else Sᶜ) one_ne_zero
    (fun i => by by_cases hi : i ∈ S <;> simp [Finset.card_filter, hi]) true G
  simpa using h

end CoinFlipping

section Committees

open GameTheoryLib.Coalitional

-- With nine voters in three committees, two voters have at most the influence `1 / 2`.
example (T : Finset (Voter 2)) (hT : T.card = 2) : influence (iteratedMajority 2) T ≤ 1 / 2 := by
  have h := influence_iteratedMajority_le 2 T
  rw [hT] at h
  norm_num at h ⊢
  exact h

end Committees

section EqualityGame

open GameTheoryLib.Coalitional

-- With numbers from a set with 100 elements, a cheating second player succeeds for at most ten.
example (reply : Fin 10 → Fin 10 × Fin 10) :
    Finset.card {x : Fin 10 × Fin 10 | reply x.1 = x} ≤ 10 := by
  simpa using EqualityGame.card_second_cheats_le reply

-- If yes has the probability `1 / 4`, then one of the two players can raise it to `1 / 2`.
example (G : CoinGame (Fin 2)) (h : G.best ∅ true = 1 / 4) : ∃ i, 1 / 2 ≤ G.best {i} true := by
  obtain ⟨i, hi⟩ := CoinGame.exists_sqrt_le_best true G
  refine ⟨i, le_trans (le_of_eq ?_) hi⟩
  rw [h, show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

end EqualityGame

section HardToRig

open GameTheoryLib.Coalitional

-- A thousand players can flip a coin such that no ten of them get more than `52 %` for an answer.
example : ∃ G : CoinGame (Fin 1000), ∀ y (S : Finset (Fin 1000)), S.card = 10 →
    G.best S y ≤ 52 / 100 := by
  obtain ⟨G, hG⟩ := CoinGame.exists_best_le_two (Fin 1000)
  refine ⟨G, fun y S hS => ((hG y).2 S (by simp [hS])).trans ?_⟩
  norm_num [hS]

-- If one player decides alone, then the election is not fair.
example : (ElectionTree.node 0 (.leaf 0) (.leaf 1) : ElectionTree (Fin 2)).win {0} = 1 := by
  norm_num [ElectionTree.win]

end HardToRig

section Influence

open GameTheoryLib.Coalitional

-- With three voters and majority, each vote matters with the probability `1 / 2`.
example (i : Fin 3) : influence {S : Finset (Fin 3) | 2 ≤ S.card} {i} = 1 / 2 := by
  rw [influence_singleton]
  have h : ({S | ¬(S.erase i ∈ ({S | 2 ≤ S.card} : Finset (Finset (Fin 3))) ↔
      insert i S ∈ ({S | 2 ≤ S.card} : Finset (Finset (Fin 3))))} :
        Finset (Finset (Fin 3))).card = 4 := by
    revert i
    decide
  rw [h]
  norm_num

-- If the answer is yes for one quarter of all votes, then the influences have at least the sum one.
example {N : Type*} [Fintype N] [DecidableEq N] (W : Finset (Finset N))
    (hW : (1 / 4 : ℝ) = W.card / 2 ^ Fintype.card N) : 1 ≤ ∑ i, influence W {i} := by
  have h := le_sum_influence W hW
  have h₁ : Real.logb 2 (1 / (1 / 4)) = 2 := by
    rw [show (1 / (1 / 4) : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.logb_pow,
      Real.logb_self_eq_one one_lt_two]
    norm_num
  rw [h₁] at h
  linarith

-- If yes and no have the same probability, then some player has at least the influence
-- `log n / (6 * n)`.
example {N : Type*} [Fintype N] [DecidableEq N] [Nonempty N] (W : Finset (Finset N))
    (hW : (1 / 2 : ℝ) = W.card / 2 ^ Fintype.card N) :
    ∃ i, Real.log (Fintype.card N) / (6 * Fintype.card N) ≤ influence W {i} := by
  obtain ⟨i, hi⟩ := exists_log_div_le_influence W hW
  refine ⟨i, le_trans (le_of_eq ?_) hi⟩
  ring

end Influence

section MarketPrices

-- If an allocation has market prices, then no two players can do better with their own goods.
example {N L : Type*} [Fintype N] [Fintype L] [DecidableEq N] {E : ExchangeEconomy N L} {p : L → ℝ}
    {z z' : N → L → ℝ} (h : E.IsCompetitive p z) {i j : N} (hz' : z' ∈ E.allocations {i, j}) :
    E.utility i (z' i) ≤ E.utility i (z i) ∨ E.utility j (z' j) ≤ E.utility j (z j) := by
  obtain ⟨k, hk, hle⟩ := h.isStable.2 {i, j} (by simp) z' hz'
  rcases Finset.mem_insert.1 hk with rfl | hk
  · exact Or.inl hle
  · obtain rfl := Finset.mem_singleton.1 hk
    exact Or.inr hle

end MarketPrices

section PriceGap

-- If nobody owns anything, then some prices leave no gap in any stable allocation.
example {N L : Type*} [Fintype N] [Fintype L] [Nonempty N] [Nonempty L] {E : PreferenceEconomy N L}
    (hE : E.IsMonotone) (h₀ : ∀ i, E.endowment i = 0) {z : N → L → ℝ} (hz : E.IsStable z) :
    ∃ p : L → ℝ, ∀ i, E.priceGap p z i = 0 := by
  obtain ⟨p, -, -, hp⟩ := hz.exists_sum_priceGap_le hE (M := 0) (by simp [h₀])
  rw [mul_zero] at hp
  exact ⟨p, fun i => (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
    PreferenceEconomy.priceGap_nonneg i).1
      (hp.antisymm (Finset.sum_nonneg fun i _ => PreferenceEconomy.priceGap_nonneg i))
      i (Finset.mem_univ i)⟩

end PriceGap

section ContinuumEconomy

open MeasureTheory in
-- Positive prices: a trader who owns nothing gets nothing.
example {T L : Type*} [MeasurableSpace T] [Fintype L] {μ : Measure T} {E : PreferenceEconomy T L}
    {p : L → ℝ} {f : T → L → ℝ} (hp : ∀ l, 0 < p l) (h : E.IsCompetitiveOn μ p f) :
    ∀ᵐ t ∂μ, E.endowment t = 0 → f t = 0 := by
  filter_upwards [h.2] with t ht h₀
  have h₁ : p ⬝ᵥ f t ≤ 0 := by simpa [h₀] using ht.1
  have h₂ : ∀ l ∈ Finset.univ, 0 ≤ p l * f t l := fun l _ => mul_nonneg (hp l).le (h.1.1 t l)
  ext l
  have h₃ := (Finset.sum_eq_zero_iff_of_nonneg h₂).1 (h₁.antisymm (Finset.sum_nonneg h₂)) l
    (Finset.mem_univ l)
  exact (mul_eq_zero.1 h₃).resolve_left (hp l).ne'

end ContinuumEconomy

section Technology

-- If the players gain nothing together, then no group is worth more than its members alone.
example {T : Technology Unit} (hT : T.IsSuperadditive) (hb : T.IsBoundedPerCapita)
    (h : T.limitWorth = T.worth 1) (s : Unit → ℕ) : T.worth s ≤ s () * T.worth 1 := by
  obtain ⟨p, hp, hs⟩ := Technology.exists_prices hT hb
  have h₁ : p () = T.worth 1 := by simpa [h] using hp
  simpa [h₁] using hs s

end Technology

section Tribes

open GameTheoryLib.Coalitional

-- With two tribes of two members, each player has the influence `3 / 8`.
example (i : Fin 2 × Fin 2) : influence (tribes (Fin 2) (Fin 2)) {i} = 3 / 8 := by
  rw [influence_tribes_singleton]
  norm_num

-- Three of these four players can always decide together.
example : influence (tribes (Fin 2) (Fin 2)) {(0, 0), (0, 1), (1, 0)} = 1 :=
  influence_tribes_eq_one ⟨0, by decide⟩ (by decide)

end Tribes

section StrongEpsilonCore

-- If each good has the same value for everyone, then each player can keep the own goods.
example {K L : Type*} [Fintype K] [DecidableEq K] [Fintype L] (m : LargeMarket K L) (p : L → ℝ)
    (hu : ∀ t x, m.utility t x = p ⬝ᵥ x) (k : ℕ) :
    (fun i : K × Fin k => p ⬝ᵥ m.endowment i.1) ∈ (m.technology.replica k).core := by
  have h : m.IsAverageEquilibrium (J := Unit) p 0 (fun _ _ => 1) (fun t _ => m.endowment t) :=
    { weight_nonneg := fun _ _ => zero_le_one
      sum_weight := by simp
      bundle_nonneg := fun t _ => m.endowment_nonneg t
      sum_bundle := by simp
      utility_le := by simp [hu]
      utility_eq := by simp [hu] }
  simpa using h.mem_core k

end StrongEpsilonCore

section DirectMarket

-- Convex games have a core, so their core vectors are wages in the direct market.
example {N : Type*} [Fintype N] [DecidableEq N] {G : CoalitionalGame N ℝ} (h : G.IsConvex)
    (a : N → ℝ) : a ∈ G.core ↔ ∃ p x, G.directMarket.IsCompetitive p x ∧
      G.directMarket.payoff p x = a := by
  rw [← CoalitionalGame.competitivePayoffs_directMarket h.isTotallyBalanced.core_nonempty]
  rfl

end DirectMarket

section MarketCopies

-- If all payoffs in the core come from prices, then the core does not shrink.
example {N L : Type*} [Fintype N] [Fintype L] {m : Market N L}
    (h : m.game.core ⊆ m.competitivePayoffs) {z : N → ℝ} (hz : z ∈ m.game.core) (r : ℕ) :
    (fun i : N × Fin r => z i.1) ∈ (m.replicate r).game.core :=
  Market.mem_core_replicate (h hz) r

end MarketCopies

section ThreePlayers

-- With three players and no core, the bargaining set is the nucleolus.
example {G : CoalitionalGame (Fin 3) ℝ} (hG : G.IsZeroMonotonic) (h : G.core = ∅) :
    G.bargainingSet ⊤ = G.nucleolus := by
  rw [CoalitionalGame.bargainingSet_top_eq_singleton (Fintype.card_fin 3) hG h,
    CoalitionalGame.nucleolus_eq_singleton (Fintype.card_fin 3) hG h]

end ThreePlayers

section Kernel

variable {N : Type*} [Fintype N] [DecidableEq N] {G : CoalitionalGame N ℝ} {x : N → ℝ}

-- The three solutions for a coalition structure are in this order.
example (P : Finpartition (Finset.univ : Finset N)) :
    G.nucleolusOn (G.imputationsFor P) ⊆ G.kernel P ∧ G.kernel P ⊆ G.bargainingSet P :=
  ⟨CoalitionalGame.nucleolusOn_subset_kernel, CoalitionalGame.kernel_subset_bargainingSet⟩

-- In a 0-monotonic game, players who are interchangeable get the same in the kernel.
example (hG : G.IsZeroMonotonic) (hx : x ∈ G.kernel ⊤) {i j : N} (h : G.AreInterchangeable i j) :
    x i = x j :=
  h.eq_of_mem_prekernel (hG.kernel_top_eq ▸ hx)

-- A solution with the six properties contains the prenucleolus.
example {U : Type*} [DecidableEq U] {σ : CoalitionalSolution U}
    (hσ : CoalitionalSolution.SatisfiesPrekernelAxioms σ) (N : Finset U)
    (G : CoalitionalGame N ℝ) : G.prenucleolus ⊆ σ N G := by
  rw [CoalitionalSolution.satisfiesPrekernelAxioms_iff.1 hσ N G]
  exact CoalitionalGame.prenucleolus_subset_prekernel

end Kernel

section Teams

-- Without transferable utility, the players in a line can split into consecutive coalitions such
-- that no consecutive coalition can improve. Here all payoffs are bounded.
example {N : Type*} [Fintype N] [LinearOrder N] (V : NTUGame N)
    (hne : ∀ i, (V.feasible {i}).Nonempty) (K : ℝ)
    (hK : ∀ S, ∀ z ∈ V.feasible S, ∀ j ∈ S, z j ≤ K) :
    ∃ (x : N → ℝ) (P : Finpartition (Finset.univ : Finset N)),
      (∀ B ∈ P.parts, (B : Set N).OrdConnected ∧ x ∈ V.feasible B) ∧
      ∀ S : Finset N, S.Nonempty → (S : Set N).OrdConnected → ∀ z ∈ V.feasible S,
        ∃ i ∈ S, z i ≤ x i := by
  obtain ⟨x, hx, h⟩ := V.exists_teams (fun _ j k _ _ => le_total j k) hne
    fun S _ _ _ => ⟨K, fun z hz _ => hK S z hz⟩
  obtain ⟨P, hP⟩ := h Finset.univ fun _ _ _ _ => Finset.mem_univ _
  refine ⟨x, P, fun B hB => ⟨(exists_isTeam_iff.1 (hP B hB).1).2, (hP B hB).2⟩, fun S h₁ h₂ => ?_⟩
  obtain ⟨m, hm⟩ := exists_isTeam_iff.2 ⟨h₁, h₂⟩
  exact hx S m hm

-- In a stable structure of teams, the superadditive cover has a nonempty core.
example {N : Type*} [Fintype N] [LinearOrder N] (G : CoalitionalGame N ℝ)
    (hG : ∀ S : Finset N, ∃ P : Finpartition S, (∀ B ∈ P.parts, (B : Set N).OrdConnected) ∧
      G.worth S ≤ ∑ B ∈ P.parts, G.worth B) : G.superadditiveCover.core.Nonempty := by
  obtain ⟨P, -, x, hx⟩ := G.exists_coreFor_nonempty_of_consecutive hG
  rw [CoalitionalGame.coreFor_eq] at hx
  exact ⟨x, hx.1⟩

end Teams

section Partners

-- Players who share equally split into stable groups, also if ability does not matter.
example {N : Type*} [Fintype N] [DecidableEq N] (G : CoalitionalGame N ℝ) :
    ∃ P, IsStablePartition (fun S (_ : N) => G.worth S / S.card) P :=
  IsCommonRanking.exists_isStablePartition (w := fun S => G.worth S / S.card)
    fun _ _ _ _ _ => Iff.rfl

-- In a superadditive game, all players together are stable under contracts.
example {N : Type*} [Fintype N] [DecidableEq N] [Nonempty N] (G : CoalitionalGame N ℝ)
    (hG : G.IsSuperadditive) {x : N → ℝ} (hx : ∑ i, x i = G.worth Finset.univ) :
    G.IsContractuallyStable (Finpartition.indiscrete Finset.univ_nonempty.ne_empty) x := by
  refine CoalitionalGame.isContractuallyStable_of_sum_eq ?_ fun B hB => ?_
  · simp [CoalitionalGame.superadditiveCover_eq_iff.2 hG]
  · rw [Finpartition.indiscrete_parts, Finset.mem_singleton] at hB
    rw [hB, hx]

end Partners

section PublicGoods

-- If a single player lives alone, then a Lindahl equilibrium is the best program.
example {A B : Type} [AddCommGroup A] [Module ℝ A] [AddCommGroup B] [Module ℝ B]
    {E : PublicEconomy Unit A B} {p : A →ₗ[ℝ] ℝ} {q : Unit → B →ₗ[ℝ] ℝ} {x x' : Unit → A} {y y' : B}
    (h : E.IsLindahl p q x y) (h' : E.IsProgram Finset.univ x' y') :
    E.utility () (x' ()) y' ≤ E.utility () (x ()) y := by
  obtain ⟨i, hi⟩ := h.exists_utility_le h'
  exact hi

-- The sum rule for one function: the price is the cost.
example {b : ℝ → ℝ} {c : ℝ →L[ℝ] ℝ} {y : ℝ} (hb : ConcaveOn ℝ Set.univ b)
    (hb' : Continuous b) (h : IsMaxOn (fun y => ∑ _i : Unit, b y - c y) Set.univ y) :
    ∃ q : Unit → ℝ →L[ℝ] ℝ, q () = c := by
  obtain ⟨q, hq, -⟩ := MathlibExtras.exists_sum_eq_and_isMaxOn convex_univ (by simp)
    (fun _ : Unit => hb) (fun _ => hb'.continuousOn) (Set.mem_univ y) h
  exact ⟨q, by simpa using hq⟩

end PublicGoods

section RiskAversion

open BargainingGame in
-- A basic game stays basic if two players become more cautious, one after the other.
example {G H I : BargainingGame (Fin 2)} {K : Set (Fin 2 → ℝ)} {k l : ℝ → ℝ} (hG : G.IsBasic K)
    (h : IsMoreCautious G H K 0 k)
    (h' : IsMoreCautious H I (changeUtility 0 k '' K) 1 l) :
    I.IsBasic (changeUtility 1 l '' (changeUtility 0 k '' K)) :=
  h'.isBasic (h.isBasic hG)

open BargainingGame in
-- With two players, the opponent does not lose.
example {G H : BargainingGame (Fin 2)} {K : Set (Fin 2 → ℝ)} {k : ℝ → ℝ} (hG : G.IsBasic K)
    (h : IsMoreCautious G H K 0 k) : G.nashSolution 1 ≤ H.nashSolution 1 :=
  h.nashSolution_le_of_two hG (by decide) (by decide)

end RiskAversion

section NewPlayers

open BargainingGame

-- When one new player arrives, everybody keeps at least half of the gain.
example {G : BargainingGame (Fin 3)} (hG : G.IsComprehensive) (i : Fin 2) :
    ((G.among Fin.castSuccEmb).kalaiSmorodinsky i - G.disagreement i.castSucc) / 2 ≤
      G.kalaiSmorodinsky i.castSucc - G.disagreement i.castSucc := by
  have h := gain_among_div_le hG Fin.castSuccEmb i
  norm_num at h
  exact h

-- The printed number `n / (n + 1)` in Theorem 24 of the chapter is too large for one player and two
-- new players.
example : ∃ G : BargainingGame (Fin 3), G.IsComprehensive ∧ G.disagreement = 0 ∧
    ∑ i, G.nashSolution (Fin.castLEEmb (by decide : 1 ≤ 3) i) /
      (G.among (Fin.castLEEmb (by decide : 1 ≤ 3))).nashSolution i < 2 / (2 + 1) := by
  obtain ⟨G, hG, hd, h⟩ := exists_sum_gain_eq (φ := nashSolution) (ψ := nashSolution)
    selectsWeaklyEfficient_nashSolution isAnonymousSolution_nashSolution
    selectsWeaklyEfficient_nashSolution isAnonymousSolution_nashSolution
    (Fin.castLEEmb (by decide : 1 ≤ 3))
  exact ⟨G, hG, hd, h.trans_lt (by norm_num)⟩

end NewPlayers

section Amendments

open CoalitionalGame

-- The voters look ahead and vote on amendments in some order of all options. Then the result is not
-- worse for all of them than another option.
example {N A : Type*} [Fintype N] [Nonempty N] [Finite A] {G : CoalitionalGame N ℝ}
    {u : N → A → ℕ} (hG : G.IsVotingGame)
    (hG' : ∀ S T, G.worth S = 1 → G.worth T = 1 → ∃ i ∈ S, i ∈ T)
    (hR : ∀ a b, a ≠ b → G.Defeats u a b ∨ G.Defeats u b a) (x : A) (l : List A)
    (hl : (x :: l).Nodup) (hall : ∀ b, b ∈ x :: l) (b : A) :
    ¬ ∀ i, u i ((Agenda.amendments x l).result G fun i => (Agenda.amendments x l).lookAhead G u i) <
      u i b := by
  rw [Agenda.result_lookAhead hG]
  exact not_forall_lt_of_mem_banksSet hG' hR
    ((Agenda.exists_winner_amendments_iff hR fun _ _ h => h.asymm hG').1 ⟨x, l, hl, hall, rfl⟩) b

end Amendments

section Egalitarian

open NTUGame

-- With transferable utility and equal weights, the egalitarian value is the Shapley value.
example {N : Type*} [Fintype N] [DecidableEq N] (G : CoalitionalGame N ℝ) :
    G.toNTUGame.egalitarianValue (fun _ => 1) = G.shapleyValue := by
  rw [egalitarianValue_toNTUGame G fun _ => one_pos, CoalitionalGame.weightedShapleyValue_const _
    one_ne_zero]

-- Two egalitarian solutions give the same payoffs to the members of each coalition.
example {N : Type*} [DecidableEq N] {V : NTUGame N} (hV : V.HasLimits) {w : N → ℝ}
    (hw : ∀ i, 0 < w i) {x y : Finset N → N → ℝ} (hx : V.IsEgalitarianSolution w x)
    (hy : V.IsEgalitarianSolution w y) (S : Finset N) {i : N} (hi : i ∈ S) : x S i = y S i := by
  rw [(isEgalitarianSolution_iff hV hw).1 hx S i hi, (isEgalitarianSolution_iff hV hw).1 hy S i hi]

end Egalitarian

section DisagreementPoint

open BargainingGame

-- With two players and the Nash solution, the other player does not gain from a better fallback
-- position of the first one.
example {G : BargainingGame (Fin 2)} {d : Fin 2 → ℝ} {hd : d ∈ G.alternatives}
    {h : ∃ x ∈ G.alternatives, ∀ i, d i < x i} (h₀ : G.disagreement 0 ≤ d 0)
    (h₁ : d 1 = G.disagreement 1) :
    (G.moveDisagreement d hd h).nashSolution 1 ≤ G.nashSolution 1 := by
  have h₂ := nashSolution_le_moveDisagreement (hd := hd) (h := h) h₀ fun j hj => by
    rwa [show j = 1 by omega]
  by_contra! hlt
  have h₃ := G.isEfficient_nashSolution _
    (G.moveDisagreement d hd h).isNashSolution_nashSolution.1.1
    (Fin.forall_fin_two.2 ⟨h₂, hlt.le⟩)
  exact hlt.ne (congrFun h₃ 1).symm

-- The Kalai–Smorodinsky solution does not depend on the units, because it is sensitive to risk.
example {N : Type*} [Finite N] [Nonempty N] [DecidableEq N] {G : BargainingGame N}
    (hG : G.IsComprehensive) (a b : N → ℝ) (ha : ∀ i, 0 < a i) :
    (G.rescale a b ha).kalaiSmorodinsky = a * G.kalaiSmorodinsky + b :=
  isStronglyRiskSensitive_kalaiSmorodinsky.rescale hG a b ha

end DisagreementPoint

section IssueByIssue

open CoalitionalGame

-- The voters look ahead. Then the result of votes project by project is that nothing is built.
example {m : ℕ} (P : Projects m) (hm : 0 < m) {l : List (Fin (2 * m + 1))} (hl : l.Nodup)
    {G : CoalitionalGame (Fin (2 * m + 1)) ℝ}
    (hG : G = majorityGame (m + 1) m.succ_pos fun _ => 1) :
    (Agenda.issueByIssue (fun _ => true) l (Projects.nothing m)).result G
      (fun i => Agenda.lookAhead G P.utility i _) = Projects.nothing m := by
  subst hG
  rw [Agenda.result_lookAhead (isStrongVotingGame_majorityGame _ (by simp; ring)).toIsVotingGame]
  exact Projects.winner_issueByIssue hm hl

-- The order of the issues does not matter if the status quo is stable.
example {K V : Type*} [DecidableEq K] {R : (K → V) → (K → V) → Prop} {x y : K → V}
    (h : ∀ z k, z k = x k → ¬ R (Function.update z k (y k)) z) {l l' : List K} (hl : l.Nodup)
    (hl' : l.Perm l') :
    (Agenda.issueByIssue y l x).winner R = (Agenda.issueByIssue y l' x).winner R := by
  rw [Agenda.winner_issueByIssue h hl, Agenda.winner_issueByIssue h (hl'.nodup_iff.1 hl)]

end IssueByIssue

section SmallPlayers

open CoalitionalGame

-- If the worth is the square of the resource, then the value of a small player is about the
-- player's share of the resource.
example : ∃ δ > 0, ∀ (n : ℕ) (w : Fin n → ℝ), (∀ i, 0 ≤ w i) → ∑ i, w i = 1 → (∀ i, w i ≤ δ) →
    ∀ i, |(resourceGame (ι := Unit) (fun x => x () ^ 2) (by simp) fun i _ => w i).shapleyValue i -
      w i| ≤ 1 / 100 * w i := by
  obtain ⟨δ, hδ, h⟩ := exists_forall_abs_shapleyValue_sub_mul_le (f := fun x => x ^ 2)
    (f' := fun x => 2 * x) (by simp)
    (fun x _ => by simpa using (hasDerivAt_pow 2 x).hasDerivWithinAt) (by fun_prop)
    (ε := 1 / 100) (by norm_num)
  exact ⟨δ, hδ, fun n w hw hsum hsmall i => by simpa using h w hw hsum hsmall i⟩

end SmallPlayers

section Multiplication

open BargainingGame

-- The Nash solutions of a game and of its dual game multiply to equal shares for all games.
example {N : Type*} [Fintype N] [Nonempty N] {G H : BargainingGame N} (hG : G.IsNormalized)
    (hH : H.IsNormalized) : G.nashSolution * (G.dual hG).nashSolution =
      H.nashSolution * (H.dual hH).nashSolution := by
  have h := (isSeparable_iff_eq_nashSolution (N := N).2 fun _ _ => rfl).2
  rw [← h G _ _ hG (isNormalized_dual hG) isNormalized_shareOne (shareOne_eq_image2_dual hG),
    ← h H _ _ hH (isNormalized_dual hH) isNormalized_shareOne (shareOne_eq_image2_dual hH)]

end Multiplication

section RandomDictator

open BargainingGame

-- For one large and one small chance, the Nash solution with these weights is never worse than lots.
example {G : BargainingGame (Fin 2)} (hG : G.IsComprehensive) :
    G.disagreement 0 + 3 / 4 * (G.utopia 0 - G.disagreement 0) ≤
      G.weightedNashSolution ![3 / 4, 1 / 4] 0 := by
  have hw (i : Fin 2) : 0 < (![3 / 4, 1 / 4] : Fin 2 → ℝ) i := by fin_cases i <;> norm_num
  exact ((beatsRandomDictator_iff hw (by rw [Fin.sum_univ_two]; norm_num)).2
    fun _ _ => rfl).2.1 G hG 0

end RandomDictator

section Directional

open Bargaining

-- If a solution is concave, then the gains at two disagreement points have the same direction.
example {S : Set (Fin 3 → ℝ)} (hS : IsFeasibleSet S) {f : (Fin 3 → ℝ) → Fin 3 → ℝ}
    (hf : IsAgreementRule S f) (hc : IsDisagreementConcave S f) :
    ∃ δ : Fin 3 → ℝ, ∀ d ∈ interior S, ∃ t : ℝ, f d = d + t • δ := by
  obtain ⟨δ, -, -, h⟩ := hS.isDisagreementConcave_iff_exists_directional.1 ⟨hf, hc⟩
  exact ⟨δ, fun d hd => ⟨_, h d hd⟩⟩

end Directional

section OrdinalSolution

open OrdinalBargaining

-- The unit of the third player does not matter.
example {S : Set (Fin 3 → ℝ)} {d : Fin 3 → ℝ} (h : IsProblem S d) :
    ordinalSolution ((fun x i => (![1, 1, 100] : Fin 3 → ℝ) i * x i) '' S)
      (fun i => (![1, 1, 100] : Fin 3 → ℝ) i * d i) 2 = 100 * ordinalSolution S d 2 := by
  refine congrFun (h.ordinalSolution_image (k := fun i t => (![1, 1, 100] : Fin 3 → ℝ) i * t)
    (fun i => by fun_prop) fun i => ?_) 2
  refine strictMono_mul_left_of_pos ?_
  fin_cases i <;> simp

end OrdinalSolution

section RelativeGuarantees

open BargainingGame

-- With equal losses, a player who keeps everything shows that nobody loses.
example {M N : Type} [Finite N] [Nonempty M] {G : BargainingGame N} (hG : G.IsComprehensive)
    (hd : G.disagreement = 0) (f : M ↪ N) (i j : M)
    (h : G.kalaiSmorodinsky (f i) = (G.among f).kalaiSmorodinsky i)
    (hi : 0 < G.kalaiSmorodinsky (f i)) :
    G.kalaiSmorodinsky (f j) = (G.among f).kalaiSmorodinsky j := by
  have := hasRelativeGuarantee_kalaiSmorodinsky.eq hG hd f i j
  rw [← h, mul_comm] at this
  exact mul_left_cancel₀ hi.ne' this

end RelativeGuarantees

section ConsistentValue

open HyperplaneGame

-- Every rule with the properties gives the Shapley value if all rates are one.
example {φ : HyperplaneGame (Fin 3) → Finset (Fin 3) → Fin 3 → ℝ} (h : SatisfiesAverageAxioms φ)
    (G : CoalitionalGame (Fin 3) ℝ) :
    φ G.toHyperplane Finset.univ 0 = G.shapleyValueOn Finset.univ 0 := by
  rw [satisfiesAverageAxioms_iff.1 h _ _ _ (Finset.mem_univ _),
    consistentValue_toHyperplane G (Finset.mem_univ _)]

end ConsistentValue

section ShapleyNTU

open NTUGame

-- A solution with the axioms of Aumann is the Shapley value if utility is transferable.
example {ψ : NTUGame (Fin 3) → Set (Fin 3 → ℝ)} (h : SatisfiesAumannAxioms ψ)
    {G : CoalitionalGame (Fin 3) ℝ} (hG : G.toNTUGame.IsAdmissible) :
    ψ G.toNTUGame = {G.shapleyValue} := by
  ext x
  rw [h.mem_iff hG, isShapleyPayoff_toNTUGame_iff, Set.mem_singleton_iff]

end ShapleyNTU

section TaxGame

open NTUGame

-- A superadditive tax game is balanced. So its stable payoffs are the core.
example {N : Type*} [Fintype N] [DecidableEq N] [Nonempty N] (E : TaxEconomy N)
    (h : E.game.IsSuperadditive) {x : N → ℝ} : E.game.IsStable x ↔ x ∈ E.game.core :=
  (E.isBalanced_game_iff.mpr (E.isSuperadditive_game_iff.mp h Finset.univ)).isStable_iff

end TaxGame

section Seeing

open CoalitionalGame

-- In a convex game, each coalition sees all players, and all players see nobody.
example (G : CoalitionalGame (Fin 3) ℝ) (h : G.IsConvex) (S : Finset (Fin 3)) :
    G.Sees Finset.univ S ∧ G.Sees Finset.univ ∅ :=
  ⟨isConvex_iff_sees.1 h S.subset_univ, core_nonempty_iff_sees.1 h.core_nonempty⟩

end Seeing

section CoverDomination

open CoalitionalGame

-- The superadditive cover has the same stable sets if all players are worth the same.
example (G : CoalitionalGame (Fin 3) ℝ)
    (h : G.superadditiveCover.worth Finset.univ = G.worth Finset.univ) (V : Set (Fin 3 → ℝ)) :
    G.superadditiveCover.IsStableSet V ↔ G.IsStableSet V := by
  simp only [IsStableSet, (domination_superadditiveCover G).1, h]

end CoverDomination

section IssueCommittees

-- With utilities that are strictly concave, the committees have an equilibrium on the square.
example {u : Fin 5 → (Fin 2 → ℝ) → ℝ} (hc : ∀ i, Continuous (u i))
    (hu : ∀ i, StrictConcaveOn ℝ (Set.Icc 0 1) (u i)) (C : Fin 2 → Finset (Fin 5)) :
    ∃ x, IsCommitteeEquilibrium 0 1 u C x :=
  exists_isCommitteeEquilibrium zero_le_one (fun i => (hc i).continuousOn)
    (fun i => (hu i).isStrictlyConvexPreference) C

end IssueCommittees

section Ministries

open Ministries

-- With equal seats, each ministry goes to the party in the middle.
example (θ : Fin 3 → Fin 4 → ℝ) : IsStableAllocation θ (fun _ => 1) (median θ) :=
  isStableAllocation_median θ (fun _ => zero_le_one) fun _ => by norm_num

end Ministries

section RandomProposer

open RandomProposer

-- A single member who decides alone proposes the best outcome.
example {u : Fin 1 → ℝ → ℝ} (hc : ∀ i, Continuous (u i))
    (hu : ∀ i, StrictConcaveOn ℝ (Set.Icc 0 1) (u i)) {G : CoalitionalGame (Fin 1) ℝ}
    (hG : ∃ S, G.worth S = 1) (hveto : G.HasVeto 0) {π : Fin 1 → MeasureTheory.Measure ℝ}
    (h : IsNoDelayEquilibrium G (Set.Icc 0 1) u (fun _ => 1) (fun _ => 1) π) :
    ∃ x, IsCoreOutcome G (Set.Icc 0 1) u x ∧ ∀ i, π i = MeasureTheory.Measure.dirac x :=
  (isNoDelayEquilibrium_iff_of_hasVeto isCompact_Icc (convex_Icc _ _)
    (fun i => (hc i).continuousOn) hu hG (fun _ => zero_le_one) (by simp) hveto zero_lt_one).1 h

end RandomProposer

section IncomeTax

open IncomeTax

-- An agent without income gets half of the credit if the utility is linear.
example {x C : ℝ} (hx : 0 ≤ x) (h : 0 - x = fearOfRuin (fun x => x ^ (1 : ℝ)) x - C) :
    x = C / 2 := by
  rw [fearOfRuin_rpow zero_lt_one hx] at h
  linarith

end IncomeTax

section SatiatedMarket

open SatiatedMarket

-- With two traders, one of them can only gain if the other one does not gain.
example {M : SatiatedMarket (Fin 2) ℝ} {q : ℝ} {c : Fin 2 → ℝ} {x y : Fin 2 → ℝ}
    (h : M.IsDividendEquilibrium q c x) (hy : M.IsAllocation y)
    (h₀ : M.utility 0 (x 0) < M.utility 0 (y 0)) : M.utility 1 (y 1) ≤ M.utility 1 (x 1) := by
  by_contra! h₁
  exact h.not_forall_lt hy (Fin.forall_fin_two.2 ⟨h₀, h₁⟩)

end SatiatedMarket

section MixedMarket

open MeasureTheory

-- With one large trader, this trader does not lose at the prices of Shitovitz's theorem.
example {T : Type*} [MeasurableSpace T] {μ : Measure T} [IsProbabilityMeasure μ] [NoAtoms μ]
    {M : MixedMarket T Unit (Fin 2)} {f : T → Fin 2 → ℝ} {y : Unit → Fin 2 → ℝ}
    (hs : M.small.IsMonotone) (hl : M.large.IsMonotone) (hconv : M.HasConvexLargePreferences)
    (he : Integrable M.small.endowment μ) (hmeas : M.small.HasMeasurablePreferences μ)
    (hf : M.IsStable μ f y) :
    ∃ p : Fin 2 → ℝ, M.IsEfficiencyPrice μ p f y ∧
      p ⬝ᵥ M.large.endowment () ≤ p ⬝ᵥ y () := by
  obtain ⟨p, -, -, hp, -, hgain, -⟩ := hf.exists_prices_and_gain hs hl hconv he hmeas
  rw [Fintype.sum_unique] at hgain
  exact ⟨p, hp, sub_nonneg.1 (nonneg_of_mul_nonneg_right hgain (M.weight_pos ()))⟩

end MixedMarket
