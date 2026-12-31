module

public import GameTheoryLib.Population.Stability

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A matrix test for evolutionary stability

In random matching, a state that resists all mutants is known from the set of actions that it uses.
So a game with finitely many actions has only finitely many of these states.

Haigh's test decides if an equilibrium resists all mutants. Move the state a little, without using
new actions. The payoff that the move earns against itself must be negative. This is enough if all
best replies are in use.

Reference: Hammerstein & Selten, *Game Theory and Evolutionary Biology*, Handbook of Game Theory 2
(1994), ch. 28, §3.4.
-/

namespace GameTheoryLib.PopulationGame

public section

open Convexity MathlibExtras

variable {A : Type*} {u : A → A → ℝ} {x : StdSimplex ℝ A}

/-- In random matching, two states that resist all mutants and use the same actions are equal.

Reference: Hammerstein & Selten, *Game Theory and Evolutionary Biology* (1994), Result 2. -/
theorem ResistsMutants.eq_of_support_eq {y : StdSimplex ℝ A} (hx : (matching u).ResistsMutants x)
    (hy : (matching u).ResistsMutants y) (h : y.weights.support = x.weights.support) : y = x := by
  obtain ⟨hx', -⟩ := resistsMutants_matching_iff.1 hx
  exact hx.eq_of_isNashEquilibrium (resistsMutants_matching_iff.1 hy).1
    fun a ha => hx'.payoff_eq (h ▸ ha)

/-- In random matching with finitely many actions, only finitely many states resist all mutants.

Reference: Hammerstein & Selten, *Game Theory and Evolutionary Biology* (1994), Result 3. -/
theorem finite_setOf_resistsMutants [Finite A] (u : A → A → ℝ) :
    {x | (matching u).ResistsMutants x}.Finite := by
  let := Fintype.ofFinite A
  exact Set.Finite.of_injOn (f := fun x : StdSimplex ℝ A => x.weights.support) (t := Set.univ)
    (fun _ _ => Set.mem_univ _) (fun _ hx _ hy h => ResistsMutants.eq_of_support_eq hy hx h)
    Set.finite_univ

/-- What the move `y - x` earns against itself. -/
private theorem sum_sub_mul_sub [Fintype A] (y : StdSimplex ℝ A) :
    ∑ a, ∑ b, (y.weights a - x.weights a) * u a b * (y.weights b - x.weights b) =
      ((matching u).groupPayoff y y - (matching u).groupPayoff x y) -
        ((matching u).groupPayoff y x - (matching u).groupPayoff x x) := by
  simp only [groupPayoff_eq_sum, matching, iConvexComb_eq_univ_sum, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

/-- Let a state resist all mutants in random matching. A move that only changes the shares of the
actions in use earns a negative payoff against itself. -/
theorem ResistsMutants.sum_mul_lt_zero [Fintype A] (h : (matching u).ResistsMutants x)
    {z : A → ℝ} (hz : ∀ a, x.weights a = 0 → z a = 0) (hsum : ∑ a, z a = 0) (hne : z ≠ 0) :
    ∑ a, ∑ b, z a * u a b * z b < 0 := by
  obtain ⟨hx, h⟩ := resistsMutants_matching_iff.1 h
  -- A small multiple of the move leads to a state.
  obtain ⟨ε, hε, hnonneg⟩ : ∃ ε : ℝ, 0 < ε ∧ ∀ a, 0 ≤ x.weights a + ε * z a := by
    have hloc (a : A) : ∃ ε : ℝ, 0 < ε ∧ ∀ δ, 0 ≤ δ → δ ≤ ε → 0 ≤ x.weights a + δ * z a := by
      by_cases ha : x.weights a = 0
      · exact ⟨1, one_pos, fun δ _ _ => by simp [ha, hz a ha]⟩
      · have hpos : 0 < x.weights a := (x.weights_nonneg a).lt_of_ne' ha
        have hd : 0 < |z a| + 1 := by positivity
        refine ⟨x.weights a / (|z a| + 1), div_pos hpos hd, fun δ hδ hle => ?_⟩
        have h₁ := (le_div_iff₀ hd).1 hle
        nlinarith [mul_le_mul_of_nonneg_left (neg_abs_le (z a)) hδ]
    choose e he hle using hloc
    have : Nonempty A := x.nonempty
    obtain ⟨a₀, -, hmin⟩ := Finset.exists_min_image Finset.univ e Finset.univ_nonempty
    exact ⟨e a₀, he a₀, fun a => hle a _ (he a₀).le (hmin a (Finset.mem_univ a))⟩
  let y : StdSimplex ℝ A :=
    { weights := Finsupp.equivFunOnFinite.symm fun a => x.weights a + ε * z a
      nonneg := fun a => by simpa using hnonneg a
      total := by
        rw [Finsupp.sum_fintype _ _ (by simp)]
        simp [Finset.sum_add_distrib, ← Finset.mul_sum, hsum] }
  have hy (a : A) : y.weights a = x.weights a + ε * z a := rfl
  have hyx : y ≠ x := fun heq => hne <| funext fun a => by
    have h₁ := hy a
    rw [heq] at h₁
    have h₂ : ε * z a = 0 := by linarith
    exact (mul_eq_zero.1 h₂).resolve_left hε.ne'
  have hbest : (matching u).groupPayoff y x = (matching u).groupPayoff x x := by
    refine (iConvexComb_congr fun a ha => hx.payoff_eq ?_).trans (iConvexComb_const y _)
    refine Finsupp.mem_support_iff.2 fun h₀ => ha ?_
    rw [hy, h₀, hz a h₀, mul_zero, add_zero]
  have hlt := h y hyx hbest
  have hquad := sum_sub_mul_sub (u := u) (x := x) y
  have hscale : ∑ a, ∑ b, (y.weights a - x.weights a) * u a b * (y.weights b - x.weights b) =
      ε ^ 2 * ∑ a, ∑ b, z a * u a b * z b := by
    simp only [Finset.mul_sum, hy]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  rw [hscale, hbest, sub_self, sub_zero] at hquad
  exact neg_of_mul_neg_right (hquad.trans_lt (sub_neg.2 hlt)) (sq_nonneg ε)

/-- Let a state be an equilibrium of random matching. If each move that only uses best replies
earns a negative payoff against itself, then the state resists all mutants. -/
theorem IsNashEquilibrium.resistsMutants_of_sum_mul_lt_zero [Fintype A]
    (hx : (matching u).IsNashEquilibrium x)
    (h : ∀ z : A → ℝ, (∀ a, (matching u).payoff x a ≠ (matching u).groupPayoff x x → z a = 0) →
      ∑ a, z a = 0 → z ≠ 0 → ∑ a, ∑ b, z a * u a b * z b < 0) :
    (matching u).ResistsMutants x := by
  refine resistsMutants_matching_iff.2 ⟨hx, fun y hyx hbest => ?_⟩
  have hle := isNashEquilibrium_iff_forall_payoff_le.1 hx
  have hzero (a : A) (ha : (matching u).payoff x a ≠ (matching u).groupPayoff x x) :
      y.weights a = 0 := by
    have hsum : ∑ b, y.weights b *
        ((matching u).groupPayoff x x - (matching u).payoff x b) = 0 := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, y.total_of_fintype, one_mul]
      rw [← groupPayoff_eq_sum, hbest, sub_self]
    have h₁ := (Finset.sum_eq_zero_iff_of_nonneg fun b _ =>
      mul_nonneg (y.weights_nonneg b) (sub_nonneg.2 (hle b))).1 hsum a (Finset.mem_univ a)
    exact (mul_eq_zero.1 h₁).resolve_right (sub_ne_zero.2 ha.symm)
  have hlt := h (fun a => y.weights a - x.weights a)
    (fun a ha => by
      have hx₀ : x.weights a = 0 := by
        by_contra hne
        exact ha (hx.payoff_eq (Finsupp.mem_support_iff.2 hne))
      rw [hzero a ha, hx₀, sub_zero])
    (by rw [Finset.sum_sub_distrib, y.total_of_fintype, x.total_of_fintype, sub_self])
    fun h₀ => hyx (StdSimplex.weights_inj.1 (Finsupp.ext fun a => sub_eq_zero.1 (congrFun h₀ a)))
  rw [sum_sub_mul_sub, hbest, sub_self, sub_zero] at hlt
  exact sub_neg.1 hlt

/-- Haigh's test. Let a state be an equilibrium of random matching that uses all best replies. It
resists all mutants if and only if each move among the actions in use earns a negative payoff
against itself.

Reference: Hammerstein & Selten, *Game Theory and Evolutionary Biology* (1994), Result 5. There,
the condition is that a matrix `Dᵀ A D` is negative definite. The columns of `D` are a basis of the
moves. -/
theorem IsNashEquilibrium.resistsMutants_iff_sum_mul_lt_zero [Fintype A]
    (hx : (matching u).IsNashEquilibrium x)
    (hreg : ∀ a, (matching u).payoff x a = (matching u).groupPayoff x x → x.weights a ≠ 0) :
    (matching u).ResistsMutants x ↔ ∀ z : A → ℝ, (∀ a, x.weights a = 0 → z a = 0) →
      ∑ a, z a = 0 → z ≠ 0 → ∑ a, ∑ b, z a * u a b * z b < 0 :=
  ⟨fun h _ hz hsum hne => h.sum_mul_lt_zero hz hsum hne, fun h =>
    hx.resistsMutants_of_sum_mul_lt_zero fun z hz =>
      h z fun a ha => hz a fun heq => hreg a heq ha⟩

end

end GameTheoryLib.PopulationGame
