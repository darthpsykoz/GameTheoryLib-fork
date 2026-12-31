module

public import GameTheoryLib.NormalForm.Perfect

import GameTheoryLib.MathlibExtras.KakutaniFan
import GameTheoryLib.MathlibExtras.StdSimplex
import GameTheoryLib.NormalForm.Existence
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Proper equilibria

In a perfect equilibrium, players can make any small mistakes. Then the equilibrium may depend on
mistakes that nobody would make, because they cost more than others. In a proper equilibrium, a
worse action is much less likely than a better action, even if both are mistakes.

Every finite game has a proper equilibrium, by Kakutani's theorem. Every proper equilibrium is
perfect.
-/

namespace GameTheoryLib.StrategicGame

open Convexity Filter MathlibExtras Set
open scoped Topology

variable {N : Type*} [Fintype N] [DecidableEq N]

@[expose] public section

/-- Everybody uses all actions, but a worse action has at most `ε` times the probability of a better
one.

Reference: Başar & Olsder, *Dynamic Noncooperative Game Theory* (2nd ed., 1999), §3.5.5, before
Proposition 3.15. -/
def IsEpsilonProper (G : StrategicGame N ℝ) (ε : ℝ) (μ : G.mixedExtension.Profile) : Prop :=
  (∀ i a, 0 < (μ i).weights a) ∧ ∀ i a b, G.expectedPayoff (deviate μ i (.single a)) i <
    G.expectedPayoff (deviate μ i (.single b)) i → (μ i).weights a ≤ ε * (μ i).weights b

/-- A **proper equilibrium** is a limit of profiles in which everybody uses all actions, and worse
actions are much less likely than better ones.

Reference: Başar & Olsder, *Dynamic Noncooperative Game Theory* (2nd ed., 1999), §3.5.5, before
Proposition 3.15. -/
def IsProperEquilibrium (G : StrategicGame N ℝ) (μ : G.mixedExtension.Profile) : Prop :=
  ∃ (ε : ℕ → ℝ) (ν : ℕ → G.mixedExtension.Profile),
    (∀ k, 0 < ε k) ∧ Tendsto ε atTop (𝓝 0) ∧ (∀ k, G.IsEpsilonProper (ε k) (ν k)) ∧
    ∀ i a, Tendsto (fun k => (ν k i).weights a) atTop (𝓝 ((μ i).weights a))

variable {G : StrategicGame N ℝ} {μ : G.mixedExtension.Profile} {ε : ℝ}

/-- For fixed payoffs of the actions, there are probabilities such that a worse action is much less
likely than a better one, and no probability is smaller than a fixed number. The probability of an
action depends on the number of better actions. -/
private theorem exists_weights {A : Type*} [Fintype A] [Nonempty A] (u : A → ℝ) (h₀ : 0 < ε)
    (h₁ : ε ≤ 1) : ∃ p : A → ℝ, ∑ a, p a = 1 ∧
      (∀ a, ε ^ Fintype.card A / Fintype.card A ≤ p a) ∧ ∀ a b, u a < u b → p a ≤ ε * p b := by
  classical
  let r (a : A) : ℕ := Finset.card {b | u a < u b}
  have hr (a : A) : r a ≤ Fintype.card A := Finset.card_le_univ _
  set s := ∑ a, ε ^ r a
  have hs₀ : 0 < s := Finset.sum_pos (fun a _ => pow_pos h₀ _) Finset.univ_nonempty
  have hs : s ≤ Fintype.card A :=
    (Finset.sum_le_card_nsmul _ _ 1 fun a _ => pow_le_one₀ h₀.le h₁).trans_eq (by simp)
  refine ⟨fun a => ε ^ r a / s, ?_, fun a => ?_, fun a b hab => ?_⟩
  · rw [← Finset.sum_div, div_self hs₀.ne']
  · exact div_le_div₀ (pow_nonneg h₀.le _) (pow_le_pow_of_le_one h₀.le h₁ (hr a)) hs₀ hs
  · have hlt : r b + 1 ≤ r a := Finset.card_lt_card <| Finset.ssubset_iff_subset_ne.2
      ⟨fun c hc => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
        exact hab.trans hc, fun h => by
        have : b ∈ ({c | u b < u c} : Finset A) := h ▸ by simpa using hab
        simp at this⟩
    rw [← mul_div_assoc, ← pow_succ']
    exact div_le_div_of_nonneg_right (pow_le_pow_of_le_one h₀.le h₁ hlt) hs₀.le

variable (G) in
/-- There is a profile in which everybody uses all actions, and a worse action has at most `ε` times
the probability of a better one.

Reference: Başar & Olsder, *Dynamic Noncooperative Game Theory* (2nd ed., 1999), Proposition 3.15,
without a proof there. -/
theorem exists_isEpsilonProper [∀ i, Finite (G.strategy i)] [∀ i, Nonempty (G.strategy i)]
    (hε : 0 < ε) : ∃ μ, G.IsEpsilonProper ε μ := by
  classical
  -- It is enough to consider `ε ≤ 1`.
  wlog hε₁ : ε ≤ 1 generalizing ε
  · obtain ⟨μ, hμ, h⟩ := this zero_lt_one le_rfl
    exact ⟨μ, hμ, fun i a b hab => (h i a b hab).trans
      (mul_le_mul_of_nonneg_right (le_of_not_ge hε₁) (hμ i b).le)⟩
  let (i : N) := Fintype.ofFinite (G.strategy i)
  -- Describe mixed strategies by their weights.
  let V := ∀ i, G.strategy i → ℝ
  let δ (i : N) : ℝ := ε ^ Fintype.card (G.strategy i) / Fintype.card (G.strategy i)
  have hδ (i : N) : 0 < δ i := div_pos (pow_pos hε _) (Nat.cast_pos.2 Fintype.card_pos)
  let W (i : N) : Set (G.strategy i → ℝ) :=
    range (fun p : MixedStrategy (G.strategy i) => ⇑p.weights) ∩ Ici fun _ => δ i
  have hmem {i : N} {p : G.strategy i → ℝ} (hsum : ∑ a, p a = 1) (hp : ∀ a, δ i ≤ p a) :
      p ∈ W i :=
    ⟨⟨{ weights := Finsupp.equivFunOnFinite.symm p
        nonneg := fun a => (hδ i).le.trans (hp a)
        total := by rw [Finsupp.sum_fintype _ _ fun _ => rfl]; exact hsum }, rfl⟩, hp⟩
  let U (x : V) (i : N) (a : G.strategy i) : ℝ :=
    ∑ s : G.Profile, (∏ j, Function.update x i (Pi.single a 1) j (s j)) * G.payoff s i
  have hU (μ : G.mixedExtension.Profile) (i : N) (a : G.strategy i) :
      U (fun j => ⇑(μ j).weights) i a = G.expectedPayoff (deviate μ i (.single a)) i := by
    rw [G.expectedPayoff_eq_sum]
    refine Finset.sum_congr rfl fun s _ => congrArg (· * _) (Finset.prod_congr rfl fun j _ => ?_)
    rcases eq_or_ne j i with rfl | hj
    · simp [Finsupp.single_apply, Pi.single_apply, eq_comm]
    · simp [hj]
  have hUc (i : N) (a : G.strategy i) : Continuous fun x : V => U x i a := by
    refine continuous_finsetSum _ fun s _ => (continuous_finsetProd _ fun j _ => ?_).mul_const _
    exact (continuous_apply (s j)).comp
      ((continuous_apply j).comp (continuous_id.update i continuous_const))
  let Φ (x : V) : Set V :=
    {y | (∀ i, y i ∈ W i) ∧ ∀ i a b, U x i a < U x i b → y i a ≤ ε * y i b}
  have hWne (x : V) : (Φ x).Nonempty := by
    choose p hp using fun i => exists_weights (U x i) hε hε₁
    exact ⟨p, fun i => hmem (hp i).1 (hp i).2.1, fun i => (hp i).2.2⟩
  obtain ⟨x₀, hx₀⟩ := hWne 0
  have hWv (i : N) : Convex ℝ (W i) := (convex_range_weights _).inter (convex_Ici _)
  have hWc (i : N) : IsCompact (W i) :=
    (isCompact_range (StdSimplex.isEmbedding_toFun_comp_weights ℝ _).continuous).inter_right
      isClosed_Ici
  have hC : IsCompact (univ.pi W) := isCompact_univ_pi hWc
  have hgraph : IsClosed {p : V × V | p.1 ∈ univ.pi W ∧ p.2 ∈ Φ p.1} := by
    change IsClosed ((Prod.fst ⁻¹' univ.pi W) ∩ ({p : V × V | ∀ i, p.2 i ∈ W i} ∩
      {p : V × V | ∀ i a b, U p.1 i a < U p.1 i b → p.2 i a ≤ ε * p.2 i b}))
    refine (hC.isClosed.preimage continuous_fst).inter (IsClosed.inter ?_ ?_)
    · have : {p : V × V | ∀ i, p.2 i ∈ W i} = Prod.snd ⁻¹' univ.pi W := by
        ext
        simp
      exact this ▸ hC.isClosed.preimage continuous_snd
    · have : {p : V × V | ∀ i a b, U p.1 i a < U p.1 i b → p.2 i a ≤ ε * p.2 i b} =
          ⋂ i, ⋂ a, ⋂ b, {p : V × V | U p.1 i b ≤ U p.1 i a} ∪ {p | p.2 i a ≤ ε * p.2 i b} := by
        ext p
        simp only [mem_ofPred_eq, mem_iInter, mem_union, ← not_lt, ← imp_iff_not_or]
      refine this ▸ isClosed_iInter fun i => isClosed_iInter fun a => isClosed_iInter fun b =>
        (isClosed_le ((hUc i b).comp continuous_fst) ((hUc i a).comp continuous_fst)).union
          (isClosed_le (by fun_prop) (by fun_prop))
  obtain ⟨x, hxW, -, hx⟩ := exists_mem_of_isClosed_graph (C := univ.pi W) (Φ := Φ)
    ⟨x₀, fun i _ => hx₀.1 i⟩ hC (convex_pi fun i _ => hWv i) (fun x _ y hy i _ => hy.1 i)
    (fun x _ => hWne x) (fun x _ y hy z hz s t hs ht hst => ⟨fun i =>
      hWv i (hy.1 i) (hz.1 i) hs ht hst, fun i a b hab => by
        have h₁ := mul_le_mul_of_nonneg_left (hy.2 i a b hab) hs
        have h₂ := mul_le_mul_of_nonneg_left (hz.2 i a b hab) ht
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        linarith⟩) hgraph
  choose μ hμ using fun i => (hxW i (mem_univ i)).1
  obtain rfl : (fun i => ⇑(μ i).weights) = x := funext hμ
  refine ⟨μ, fun i a => (hδ i).trans_le ((hxW i (mem_univ i)).2 a), fun i a b hab => ?_⟩
  exact hx i a b ((hU μ i a).trans_lt (hab.trans_eq (hU μ i b).symm))

variable [∀ i, Finite (G.strategy i)]

/-- **Every proper equilibrium is perfect.**

Reference: Başar & Olsder, *Dynamic Noncooperative Game Theory* (2nd ed., 1999), Proposition 3.15,
without a proof there. -/
theorem IsProperEquilibrium.isPerfectEquilibrium (h : G.IsProperEquilibrium μ) :
    G.IsPerfectEquilibrium μ := by
  obtain ⟨ε, ν, hε, hε₀, hν, hlim⟩ := h
  have hbest : ∀ᶠ k in atTop, ∀ i a, 0 < (μ i).weights a → ε k < (ν k i).weights a := by
    refine eventually_all.2 fun i => eventually_all.2 fun a => ?_
    by_cases ha : 0 < (μ i).weights a
    · exact (hε₀.eventually_lt (hlim i a) ha).mono fun k hk _ => hk
    · exact .of_forall fun k h => absurd h ha
  obtain ⟨K, hK⟩ := eventually_atTop.1 hbest
  refine isPerfectEquilibrium_iff.2 ⟨fun k => ν (k + K), fun k => (hν _).1,
    fun i a => (hlim i a).comp (tendsto_add_atTop_nat K), fun k i => ?_⟩
  refine (G.isBestResponse_mixedExtension_iff _ i _).2 fun a ha b => ?_
  by_contra! hlt
  have hpos : 0 < (μ i).weights a :=
    lt_of_le_of_ne ((μ i).weights_nonneg a) (Finsupp.mem_support_iff.1 ha).symm
  have h₁ := (hν (k + K)).2 i a b hlt
  have h₂ : (ν (k + K) i).weights b ≤ 1 := by
    let := Fintype.ofFinite (G.strategy i)
    rw [← (ν (k + K) i).total_of_fintype]
    exact Finset.single_le_sum (fun c _ => (ν (k + K) i).weights_nonneg c) (Finset.mem_univ b)
  exact (hK (k + K) (Nat.le_add_left K k) i a hpos).not_ge
    (h₁.trans (mul_le_of_le_one_right (hε _).le h₂))

/-- Proper equilibria are Nash equilibria. -/
theorem IsProperEquilibrium.isNashEquilibrium (h : G.IsProperEquilibrium μ) :
    G.mixedExtension.IsNashEquilibrium μ :=
  h.isPerfectEquilibrium.isNashEquilibrium

omit [∀ i, Finite (G.strategy i)] in
/-- A Nash equilibrium in which everybody uses all actions is proper. -/
theorem IsNashEquilibrium.isProperEquilibrium (h : G.mixedExtension.IsNashEquilibrium μ)
    (hpos : ∀ i a, 0 < (μ i).weights a) : G.IsProperEquilibrium μ :=
  ⟨fun k => 1 / ((k : ℝ) + 1), fun _ => μ, fun k => by positivity,
    tendsto_one_div_add_atTop_nhds_zero_nat, fun k => ⟨hpos, fun i a b hab =>
      absurd hab ((G.isNashEquilibrium_mixedExtension_iff μ).1 h i a
        (Finsupp.mem_support_iff.2 (hpos i a).ne') b).not_gt⟩, fun _ _ => tendsto_const_nhds⟩

variable (G) in
/-- **Myerson's theorem.** Every finite game has a proper equilibrium.

Reference: Başar & Olsder, *Dynamic Noncooperative Game Theory* (2nd ed., 1999), Proposition 3.15,
without a proof there. -/
theorem exists_isProperEquilibrium [∀ i, Nonempty (G.strategy i)] :
    ∃ μ, G.IsProperEquilibrium μ := by
  let ε (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)
  have hε (k : ℕ) : 0 < ε k := by positivity
  choose ν hν using fun k => G.exists_isEpsilonProper (hε k)
  have hcompact : IsCompact (univ.pi fun i : N =>
      range fun p : MixedStrategy (G.strategy i) => ⇑p.weights) :=
    isCompact_univ_pi fun i =>
      isCompact_range (StdSimplex.isEmbedding_toFun_comp_weights ℝ _).continuous
  obtain ⟨w, hw, φ, hφ, hlim⟩ := hcompact.tendsto_subseq
    (x := fun k i => ⇑(ν k i).weights) fun k i _ => ⟨ν k i, rfl⟩
  choose μ hμ using fun i => hw i (mem_univ i)
  refine ⟨μ, fun k => ε (φ k), fun k => ν (φ k), fun k => hε _,
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop, fun k => hν _, fun i a => ?_⟩
  have := tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hlim i) a
  rwa [← hμ i] at this

end

end GameTheoryLib.StrategicGame
