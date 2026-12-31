module

public import GameTheoryLib.NormalForm.MixedStrategy
public import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex

import GameTheoryLib.MathlibExtras.StdSimplex
import GameTheoryLib.NormalForm.Existence
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Perfect equilibria

Players can make mistakes. In a perturbed game, every action has to be used with some small positive
probability. A perfect equilibrium is a limit of equilibria of perturbed games in which these
probabilities go to zero.

Every finite game has a perfect equilibrium, and perfect equilibria are Nash equilibria. They never
use weakly dominated actions. A profile is a perfect equilibrium iff it is a best reply to
arbitrarily close profiles in which everybody uses all actions.
-/

namespace GameTheoryLib.StrategicGame

open Convexity Filter MathlibExtras
open scoped Topology

variable {N : Type*} [Fintype N] [DecidableEq N]

@[expose] public section

/-- An equilibrium of the perturbed game, in which player `i` has to use every action `a` at least
with probability `ε i a`.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed., 2020), equations (7.11) and (7.12). -/
def IsPerturbedEquilibrium (G : StrategicGame N ℝ) (ε : ∀ i, G.strategy i → ℝ)
    (μ : G.mixedExtension.Profile) : Prop :=
  (∀ i a, ε i a ≤ (μ i).weights a) ∧ ∀ i (p : MixedStrategy (G.strategy i)),
    (∀ a, ε i a ≤ p.weights a) → G.expectedPayoff (deviate μ i p) i ≤ G.expectedPayoff μ i

/-- A **perfect equilibrium** is a limit of equilibria of perturbed games in which the smallest
allowed probabilities are positive and go to zero.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed., 2020), Definition 7.25. -/
def IsPerfectEquilibrium (G : StrategicGame N ℝ) (μ : G.mixedExtension.Profile) : Prop :=
  ∃ (ε : ℕ → ∀ i, G.strategy i → ℝ) (ν : ℕ → G.mixedExtension.Profile),
    (∀ k i a, 0 < ε k i a) ∧ (∀ i a, Tendsto (fun k => ε k i a) atTop (𝓝 0)) ∧
    (∀ k, G.IsPerturbedEquilibrium (ε k) (ν k)) ∧
    ∀ i a, Tendsto (fun k => (ν k i).weights a) atTop (𝓝 ((μ i).weights a))

variable {G : StrategicGame N ℝ} {ε : ∀ i, G.strategy i → ℝ} {μ : G.mixedExtension.Profile}

/-- In an equilibrium of a perturbed game, an action that is not a best reply is only used as often
as necessary, and this property characterizes the equilibria.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed., 2020), Theorem 7.22, for weakly
dominated actions. -/
theorem isPerturbedEquilibrium_iff [∀ i, Finite (G.strategy i)] (hε : ∀ i a, 0 ≤ ε i a)
    (hμ : ∀ i a, ε i a ≤ (μ i).weights a) :
    G.IsPerturbedEquilibrium ε μ ↔ ∀ i a b, G.expectedPayoff (deviate μ i (.single a)) i <
      G.expectedPayoff (deviate μ i (.single b)) i → (μ i).weights a = ε i a := by
  classical
  let (i : N) := Fintype.ofFinite (G.strategy i)
  have hpay (i : N) (p : MixedStrategy (G.strategy i)) : G.expectedPayoff (deviate μ i p) i =
      ∑ a, p.weights a * G.expectedPayoff (deviate μ i (.single a)) i := by
    rw [G.expectedPayoff_update, iConvexComb_eq_univ_sum]
  have hself (i : N) : G.expectedPayoff μ i =
      ∑ a, (μ i).weights a * G.expectedPayoff (deviate μ i (.single a)) i := by
    rw [← hpay, deviate_eq_self]
  constructor
  · intro h i a b hab
    by_contra hne
    set δ := (μ i).weights a - ε i a with hδ
    have hδ0 : 0 < δ := sub_pos.2 (lt_of_le_of_ne (hμ i a) (Ne.symm hne))
    -- Move the superfluous probability from `a` to `b`.
    let w : G.strategy i → ℝ := fun c =>
      (μ i).weights c + (if c = b then δ else 0) - if c = a then δ else 0
    have hw (c : G.strategy i) : ε i c ≤ w c := by
      have hc := hμ i c
      have : 0 ≤ if c = b then δ else 0 := by split <;> linarith
      simp only [w]
      rcases eq_or_ne c a with rfl | hca
      · simp only [↓reduceIte]
        linarith
      · simp only [hca, ↓reduceIte]
        linarith
    let p : MixedStrategy (G.strategy i) :=
      { weights := Finsupp.equivFunOnFinite.symm w
        nonneg := fun c => (hε i c).trans (hw c)
        total := by
          rw [Finsupp.sum_fintype _ _ fun _ => rfl]
          simp [w, Finset.sum_sub_distrib, Finset.sum_add_distrib] }
    have hp := h.2 i p hw
    rw [hpay, hself] at hp
    have : ∑ c, p.weights c * G.expectedPayoff (deviate μ i (.single c)) i =
        ∑ c, (μ i).weights c * G.expectedPayoff (deviate μ i (.single c)) i +
          δ * G.expectedPayoff (deviate μ i (.single b)) i -
            δ * G.expectedPayoff (deviate μ i (.single a)) i := by
      change ∑ c, w c * _ = _
      simp [w, sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [this] at hp
    linarith [mul_lt_mul_of_pos_left hab hδ0]
  · intro h
    refine ⟨hμ, fun i p hp => ?_⟩
    have : Nonempty (G.strategy i) := by
      by_contra hempty
      have := not_nonempty_iff.1 hempty
      simpa using p.total_of_fintype
    obtain ⟨b, hb⟩ := Finite.exists_max fun a => G.expectedPayoff (deviate μ i (.single a)) i
    set m := G.expectedPayoff (deviate μ i (.single b)) i
    have hterm : 0 ≤ ∑ a, ((μ i).weights a - p.weights a) *
        (G.expectedPayoff (deviate μ i (.single a)) i - m) := by
      refine Finset.sum_nonneg fun a _ => ?_
      rcases (hb a).eq_or_lt with ha | ha
      · rw [ha, sub_self, mul_zero]
      · rw [h i a b ha]
        exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 (hp a)) (sub_nonpos.2 ha.le)
    have h₁ : ∑ a, ((μ i).weights a - p.weights a) *
        (G.expectedPayoff (deviate μ i (.single a)) i - m) =
          ∑ a, (μ i).weights a * G.expectedPayoff (deviate μ i (.single a)) i -
            ∑ a, p.weights a * G.expectedPayoff (deviate μ i (.single a)) i -
              (∑ a, (μ i).weights a - ∑ a, p.weights a) * m := by
      simp only [mul_sub, sub_mul, Finset.sum_sub_distrib, Finset.sum_mul]
    rw [h₁, (μ i).total_of_fintype, p.total_of_fintype, sub_self, zero_mul, sub_zero] at hterm
    rw [hpay, hself]
    linarith

variable (G) in
/-- Every perturbed finite game has an equilibrium.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed., 2020), Theorem 7.20. -/
theorem exists_isPerturbedEquilibrium [∀ i, Fintype (G.strategy i)] (hε : ∀ i a, 0 ≤ ε i a)
    (hsum : ∀ i, ∑ a, ε i a ≤ 1) [∀ i, Nonempty (G.strategy i)] :
    ∃ μ, G.IsPerturbedEquilibrium ε μ := by
  let W (i : N) : Set (G.strategy i → ℝ) := Set.range fun p : MixedStrategy (G.strategy i) =>
    ⇑p.weights
  have hW (i : N) : IsCompact (W i) :=
    isCompact_range (StdSimplex.isEmbedding_toFun_comp_weights ℝ _).continuous
  have hne (i : N) : (W i ∩ Set.Ici (ε i)).Nonempty := by
    -- Give the remaining probability to one action.
    classical
    let a := Classical.arbitrary (G.strategy i)
    have h₀ (c : G.strategy i) : ε i c ≤ ε i c + if c = a then 1 - ∑ a, ε i a else 0 := by
      have := hsum i
      split <;> linarith
    let p : MixedStrategy (G.strategy i) :=
      { weights := Finsupp.equivFunOnFinite.symm fun c =>
          ε i c + if c = a then 1 - ∑ a, ε i a else 0
        nonneg := fun c => (hε i c).trans (h₀ c)
        total := by
          rw [Finsupp.sum_fintype _ _ fun _ => rfl]
          simp [Finset.sum_add_distrib] }
    exact ⟨p.weights, ⟨p, rfl⟩, h₀⟩
  obtain ⟨μ, hμ, h⟩ := G.exists_forall_expectedPayoff_deviate_le
    (fun i => Set.inter_subset_left) hne (fun i => (hW i).inter_right isClosed_Ici)
    fun i => (convex_range_weights _).inter (convex_Ici _)
  exact ⟨μ, fun i => (hμ i).2, fun i p hp => h i p ⟨⟨p, rfl⟩, hp⟩⟩

section Limits

variable [∀ i, Finite (G.strategy i)]

private theorem tendsto_expectedPayoff {ν : ℕ → G.mixedExtension.Profile}
    (hν : ∀ i a, Tendsto (fun k => (ν k i).weights a) atTop (𝓝 ((μ i).weights a))) (i : N)
    (a : G.strategy i) :
    Tendsto (fun k => G.expectedPayoff (deviate (ν k) i (.single a)) i) atTop
      (𝓝 (G.expectedPayoff (deviate μ i (.single a)) i)) := by
  let (i : N) := Fintype.ofFinite (G.strategy i)
  simp only [expectedPayoff_eq_sum]
  refine tendsto_finsetSum _ fun s _ => (tendsto_finsetProd _ fun j _ => ?_).mul_const _
  rcases eq_or_ne j i with rfl | hj
  · simp only [deviate_self]
    exact tendsto_const_nhds
  · simp only [deviate_of_ne _ _ hj]
    exact hν j (s j)

/-- A profile is a perfect equilibrium iff it is a best reply to a sequence of profiles that
converge to it and in which everybody uses all actions.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed., 2020), Definition 7.61 and Exercise
7.28. -/
theorem isPerfectEquilibrium_iff : G.IsPerfectEquilibrium μ ↔
    ∃ ν : ℕ → G.mixedExtension.Profile, (∀ k i a, 0 < (ν k i).weights a) ∧
      (∀ i a, Tendsto (fun k => (ν k i).weights a) atTop (𝓝 ((μ i).weights a))) ∧
      ∀ k i, G.mixedExtension.IsBestResponse (ν k) i (μ i) := by
  classical
  constructor
  · rintro ⟨ε, ν, hε, hε0, heq, hν⟩
    have hbest : ∀ᶠ k in atTop, ∀ i a, 0 < (μ i).weights a → ε k i a < (ν k i).weights a := by
      refine eventually_all.2 fun i => eventually_all.2 fun a => ?_
      by_cases ha : 0 < (μ i).weights a
      · exact ((hε0 i a).eventually_lt (hν i a) ha).mono fun k hk _ => hk
      · exact Eventually.of_forall fun k h => absurd h ha
    obtain ⟨K, hK⟩ := eventually_atTop.1 hbest
    refine ⟨fun k => ν (k + K), fun k i a => (hε _ i a).trans_le ((heq _).1 i a),
      fun i a => (hν i a).comp (tendsto_add_atTop_nat K), fun k i => ?_⟩
    refine (G.isBestResponse_mixedExtension_iff _ i _).2 fun a ha b => ?_
    by_contra! hlt
    have hpos : 0 < (μ i).weights a :=
      lt_of_le_of_ne ((μ i).weights_nonneg a) (Finsupp.mem_support_iff.1 ha).symm
    exact (hK (k + K) (Nat.le_add_left K k) i a hpos).ne' <|
      (isPerturbedEquilibrium_iff (fun i a => (hε _ i a).le) (heq (k + K)).1).1 (heq (k + K))
        i a b hlt
  · rintro ⟨ν, hpos, hν, hbest⟩
    refine ⟨fun k i a => if (μ i).weights a = 0 then (ν k i).weights a else
      min ((ν k i).weights a) (1 / ((k : ℝ) + 1)), ν, fun k i a => ?_, fun i a => ?_, fun k => ?_,
        hν⟩
    · dsimp only
      split
      · exact hpos k i a
      · exact lt_min (hpos k i a) (by positivity)
    · by_cases ha : (μ i).weights a = 0
      · simpa only [ha, ↓reduceIte] using hν i a
      · simp only [ha, ↓reduceIte]
        exact squeeze_zero (fun k => le_min (hpos k i a).le (by positivity))
          (fun k => min_le_right _ _) tendsto_one_div_add_atTop_nhds_zero_nat
    · refine (isPerturbedEquilibrium_iff (fun i a => ?_) fun i a => ?_).2 fun i a b hab => ?_
      · dsimp only
        split
        · exact (hpos k i a).le
        · exact le_min (hpos k i a).le (by positivity)
      · dsimp only
        split
        · exact le_rfl
        · exact min_le_left _ _
      · have ha : (μ i).weights a = 0 := by
          by_contra ha
          exact hab.not_ge ((G.isBestResponse_mixedExtension_iff _ i _).1 (hbest k i) a
            (Finsupp.mem_support_iff.2 ha) b)
        simp only [ha, ↓reduceIte]

/-- Perfect equilibria are Nash equilibria.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed., 2020), Corollary 7.26. -/
theorem IsPerfectEquilibrium.isNashEquilibrium (h : G.IsPerfectEquilibrium μ) :
    G.mixedExtension.IsNashEquilibrium μ := by
  obtain ⟨ν, -, hν, hbest⟩ := isPerfectEquilibrium_iff.1 h
  refine (G.isNashEquilibrium_mixedExtension_iff μ).2 fun i a ha b => ?_
  exact le_of_tendsto_of_tendsto' (tendsto_expectedPayoff hν i b) (tendsto_expectedPayoff hν i a)
    fun k => (G.isBestResponse_mixedExtension_iff _ i _).1 (hbest k i) a ha b

/-- A Nash equilibrium in which everybody uses all actions is perfect.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed., 2020), Theorem 7.29. -/
theorem IsNashEquilibrium.isPerfectEquilibrium (h : G.mixedExtension.IsNashEquilibrium μ)
    (hpos : ∀ i a, 0 < (μ i).weights a) : G.IsPerfectEquilibrium μ :=
  isPerfectEquilibrium_iff.2 ⟨fun _ => μ, fun _ => hpos, fun _ _ => tendsto_const_nhds,
    fun _ => isNashEquilibrium_iff_isBestResponse.1 h⟩

/-- A perfect equilibrium never uses an action that is weakly dominated by a mixed strategy `p`.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed., 2020), Theorem 7.28 and Exercise
7.25. -/
theorem IsPerfectEquilibrium.weights_eq_zero (h : G.IsPerfectEquilibrium μ) {i : N}
    {a : G.strategy i} (p : MixedStrategy (G.strategy i))
    (hle : ∀ σ : G.Profile, G.payoff (deviate σ i a) i ≤
      p.iConvexComb fun b => G.payoff (deviate σ i b) i)
    (hlt : ∃ σ : G.Profile, G.payoff (deviate σ i a) i <
      p.iConvexComb fun b => G.payoff (deviate σ i b) i) : (μ i).weights a = 0 := by
  let (i : N) := Fintype.ofFinite (G.strategy i)
  by_contra ha
  obtain ⟨ν, hpos, -, hbest⟩ := isPerfectEquilibrium_iff.1 h
  have h₁ := (G.isBestResponse_mixedExtension_iff _ i _).1 (hbest 0 i) a
    (Finsupp.mem_support_iff.2 ha)
  simp only [← G.iConvexComb_independentProduct_deviate] at h₁
  have h₂ := (iConvexComb_mono (p := p) fun b _ => h₁ b).trans_eq (iConvexComb_const p _)
  rw [iConvexComb_comm] at h₂
  refine h₂.not_gt ?_
  obtain ⟨σ, hσ⟩ := hlt
  simp only [iConvexComb_eq_univ_sum (independentProduct _), independentProduct_weights]
  have hw (σ : G.Profile) : 0 < ∏ j, (ν 0 j).weights (σ j) := Finset.prod_pos fun j _ => hpos 0 j _
  exact Finset.sum_lt_sum (fun τ _ => mul_le_mul_of_nonneg_left (hle τ) (hw τ).le)
    ⟨σ, Finset.mem_univ σ, mul_lt_mul_of_pos_left hσ (hw σ)⟩

/-- Every sequence of mixed profiles has a subsequence that converges to a mixed profile. -/
theorem exists_tendsto_subseq (ν : ℕ → G.mixedExtension.Profile) :
    ∃ (μ : G.mixedExtension.Profile) (φ : ℕ → ℕ), StrictMono φ ∧
      ∀ i a, Tendsto (fun k => (ν (φ k) i).weights a) atTop (𝓝 ((μ i).weights a)) := by
  let (i : N) := Fintype.ofFinite (G.strategy i)
  have hcompact : IsCompact (Set.univ.pi fun i : N =>
      Set.range fun p : MixedStrategy (G.strategy i) => ⇑p.weights) :=
    isCompact_univ_pi fun i =>
      isCompact_range (StdSimplex.isEmbedding_toFun_comp_weights ℝ _).continuous
  obtain ⟨w, hw, φ, hφ, hlim⟩ := hcompact.tendsto_subseq
    (x := fun k i => ⇑(ν k i).weights) fun k i _ => ⟨ν k i, rfl⟩
  choose μ hμ using fun i => hw i (Set.mem_univ i)
  refine ⟨μ, φ, hφ, fun i a => ?_⟩
  have := tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hlim i) a
  rwa [← hμ i] at this

variable (G) in
/-- **Every finite game has a perfect equilibrium.**

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed., 2020), Theorem 7.27. -/
theorem exists_isPerfectEquilibrium [∀ i, Nonempty (G.strategy i)] :
    ∃ μ, G.IsPerfectEquilibrium μ := by
  let (i : N) := Fintype.ofFinite (G.strategy i)
  let ε (k : ℕ) (i : N) (_ : G.strategy i) : ℝ :=
    1 / ((k : ℝ) + 1) * (Fintype.card (G.strategy i) : ℝ)⁻¹
  have hcard (i : N) : (0 : ℝ) < Fintype.card (G.strategy i) := Nat.cast_pos.2 Fintype.card_pos
  have hε (k : ℕ) (i : N) (a : G.strategy i) : 0 < ε k i a :=
    mul_pos (by positivity) (inv_pos.2 (hcard i))
  have hsum (k : ℕ) (i : N) : ∑ a, ε k i a ≤ 1 := by
    simp only [ε, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [mul_left_comm, mul_inv_cancel₀ (hcard i).ne', mul_one, div_le_one (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) k]
  choose ν hν using fun k => G.exists_isPerturbedEquilibrium (fun i a => (hε k i a).le) (hsum k)
  obtain ⟨μ, φ, hφ, hlim⟩ := exists_tendsto_subseq ν
  refine ⟨μ, fun k => ε (φ k), fun k => ν (φ k), fun k => hε _, fun i a => ?_, fun k => hν _,
    fun i a => ?_⟩
  · have : Tendsto (fun k => ε k i a) atTop (𝓝 (0 * (Fintype.card (G.strategy i) : ℝ)⁻¹)) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.mul_const _
    rw [zero_mul] at this
    exact this.comp hφ.tendsto_atTop
  · exact hlim i a

end Limits

end

end GameTheoryLib.StrategicGame
