module

public import GameTheoryLib.NormalForm.NondegenerateGames
public import Mathlib.Data.Fin.VecNotation

import GameTheoryLib.MathlibExtras.StdSimplex
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finsupp.Fintype
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Two meeting points

Two friends choose one of two places. Both get `1` if they meet at the first place, and `d` if they
meet at the second one. For `d = 1`, the game is nondegenerate (`hasFewBestResponses`), and it has
three equilibria: the friends meet at one of the places, or both choose at random
(`ncard_eq_three`).

For `d = 0`, a friend who expects the other one at the second place does not care where to go. So
the game is degenerate (`not_hasFewBestResponses`), and it has exactly two equilibria
(`ncard_eq_two`). Hence `TwoPlayerGame.HasFewBestResponses.odd_ncard_isNashEquilibrium` is not true
for all games.
-/

namespace GameTheoryLib.Examples.MeetingPoint

open Convexity MathlibExtras StrategicGame

public section

/-- The second place is worth `d`. -/
@[expose] def game (d : ℝ) : TwoPlayerGame (Fin 2) (Fin 2) ℝ where
  payoff₁ := ![![1, 0], ![0, d]]
  payoff₂ := ![![1, 0], ![0, d]]

variable {d : ℝ}

private theorem value_row (y : StdSimplex ℝ (Fin 2)) :
    y.iConvexComb ((game d).payoff₁ 0) = y.weights 0 ∧
      y.iConvexComb ((game d).payoff₁ 1) = y.weights 1 * d := by
  rw [iConvexComb_eq_univ_sum, iConvexComb_eq_univ_sum, Fin.sum_univ_two, Fin.sum_univ_two]
  simp [game]

private theorem value_col (x : StdSimplex ℝ (Fin 2)) :
    (x.iConvexComb fun a => (game d).payoff₂ a 0) = x.weights 0 ∧
      (x.iConvexComb fun a => (game d).payoff₂ a 1) = x.weights 1 * d := by
  rw [iConvexComb_eq_univ_sum, iConvexComb_eq_univ_sum, Fin.sum_univ_two, Fin.sum_univ_two]
  simp [game]

private theorem weights_add (y : StdSimplex ℝ (Fin 2)) : y.weights 0 + y.weights 1 = 1 := by
  have := y.total
  rwa [Finsupp.sum_fintype _ _ fun _ => rfl, Fin.sum_univ_two] at this

private theorem ncard_le {u : Fin 2 → Fin 2 → ℝ} {y : StdSimplex ℝ (Fin 2)}
    (h₀ : y.iConvexComb (u 0) = y.weights 0) (h₁ : y.iConvexComb (u 1) = y.weights 1) :
    (pureBestResponses u y).ncard ≤ y.weights.support.card := by
  have hsum := weights_add y
  have hcard : 1 ≤ y.weights.support.card := by
    rw [Nat.one_le_iff_ne_zero, Ne, Finset.card_eq_zero, Finsupp.support_eq_empty]
    intro h
    simp [h] at hsum
  by_cases h : 0 ∈ pureBestResponses u y ∧ 1 ∈ pureBestResponses u y
  · -- Both places are best only if the other friend chooses them with the same probability.
    have h₂ := h.1 1
    have h₃ := h.2 0
    rw [h₀, h₁] at h₂ h₃
    have : y.weights.support = Finset.univ := by
      ext k
      fin_cases k
      · simpa using (by linarith : y.weights 0 ≠ 0)
      · simpa using (by linarith : y.weights 1 ≠ 0)
    rw [this]
    exact (Set.ncard_le_ncard (Set.subset_univ _)).trans (by simp)
  · refine le_trans ((Set.ncard_le_one_iff).2 fun {a b} ha hb => ?_) hcard
    by_contra hab
    refine h ?_
    fin_cases a <;> fin_cases b
    exacts [absurd rfl hab, ⟨ha, hb⟩, ⟨hb, ha⟩, absurd rfl hab]

/-- If both places are worth the same, then the game is nondegenerate. -/
theorem hasFewBestResponses : (game 1).HasFewBestResponses :=
  ⟨fun y => ncard_le (value_row y).1 ((value_row y).2.trans (mul_one _)),
    fun x => ncard_le (u := fun b a => (game 1).payoff₂ a b) (value_col x).1
      ((value_col x).2.trans (mul_one _))⟩

/-- If the second place is worth nothing, then the game is degenerate. -/
theorem not_hasFewBestResponses : ¬ (game 0).HasFewBestResponses := by
  intro h
  have h₁ := h.1 (.single 1)
  have h₂ : pureBestResponses (game 0).payoff₁ (.single 1) = Set.univ := by
    refine Set.eq_univ_of_forall fun a a' => ?_
    fin_cases a <;> fin_cases a' <;> simp [game]
  rw [h₂, Set.ncard_univ] at h₁
  simp at h₁

/-- An equilibrium is given by the probabilities of the first place. -/
private theorem isNashEquilibrium_iff (μ : (game d).toStrategicGame.mixedExtension.Profile) :
    (game d).toStrategicGame.mixedExtension.IsNashEquilibrium μ ↔
      (((μ .row).weights (0 : Fin 2) ≠ 0 →
          (1 - (μ .col).weights (0 : Fin 2)) * d ≤ (μ .col).weights (0 : Fin 2)) ∧
        ((μ .row).weights (0 : Fin 2) ≠ 1 →
          (μ .col).weights (0 : Fin 2) ≤ (1 - (μ .col).weights (0 : Fin 2)) * d)) ∧
      ((μ .col).weights (0 : Fin 2) ≠ 0 →
          (1 - (μ .row).weights (0 : Fin 2)) * d ≤ (μ .row).weights (0 : Fin 2)) ∧
        ((μ .col).weights (0 : Fin 2) ≠ 1 →
          (μ .row).weights (0 : Fin 2) ≤ (1 - (μ .row).weights (0 : Fin 2)) * d) := by
  have hr : (μ .row).weights (1 : Fin 2) = 1 - (μ .row).weights (0 : Fin 2) :=
    eq_sub_of_add_eq' (weights_add (μ .row))
  have hc : (μ .col).weights (1 : Fin 2) = 1 - (μ .col).weights (0 : Fin 2) :=
    eq_sub_of_add_eq' (weights_add (μ .col))
  have hr₀ := ((game d).expectedPayoff_deviate_row μ (0 : Fin 2)).trans (value_row (μ .col)).1
  have hr₁ := ((game d).expectedPayoff_deviate_row μ (1 : Fin 2)).trans (value_row (μ .col)).2
    |>.trans (congrArg (fun t : ℝ => t * d) hc)
  have hc₀ := ((game d).expectedPayoff_deviate_col μ (0 : Fin 2)).trans (value_col (μ .row)).1
  have hc₁ := ((game d).expectedPayoff_deviate_col μ (1 : Fin 2)).trans (value_col (μ .row)).2
    |>.trans (congrArg (fun t : ℝ => t * d) hr)
  have hr' : (μ .row).weights (1 : Fin 2) ≠ 0 ↔ (μ .row).weights (0 : Fin 2) ≠ 1 := by
    rw [hr, sub_ne_zero, ne_comm]
  have hc' : (μ .col).weights (1 : Fin 2) ≠ 0 ↔ (μ .col).weights (0 : Fin 2) ≠ 1 := by
    rw [hc, sub_ne_zero, ne_comm]
  rw [isNashEquilibrium_mixedExtension_iff]
  constructor
  · intro h
    refine ⟨⟨fun h₁ => ?_, fun h₁ => ?_⟩, fun h₁ => ?_, fun h₁ => ?_⟩
    · exact hr₁ ▸ hr₀ ▸ h .row (0 : Fin 2) (Finsupp.mem_support_iff.2 h₁) (1 : Fin 2)
    · exact hr₁ ▸ hr₀ ▸ h .row (1 : Fin 2) (Finsupp.mem_support_iff.2 (hr'.2 h₁)) (0 : Fin 2)
    · exact hc₁ ▸ hc₀ ▸ h .col (0 : Fin 2) (Finsupp.mem_support_iff.2 h₁) (1 : Fin 2)
    · exact hc₁ ▸ hc₀ ▸ h .col (1 : Fin 2) (Finsupp.mem_support_iff.2 (hc'.2 h₁)) (0 : Fin 2)
  · rintro ⟨⟨h₁, h₂⟩, h₃, h₄⟩ (_ | _) (a : Fin 2) ha (b : Fin 2)
    · have ha := Finsupp.mem_support_iff.1 ha
      fin_cases a <;> fin_cases b
      · exact le_rfl
      · exact (hr₁.trans_le (h₁ ha)).trans_eq hr₀.symm
      · exact (hr₀.trans_le (h₂ (hr'.1 ha))).trans_eq hr₁.symm
      · exact le_rfl
    · have ha := Finsupp.mem_support_iff.1 ha
      fin_cases a <;> fin_cases b
      · exact le_rfl
      · exact (hc₁.trans_le (h₃ ha)).trans_eq hc₀.symm
      · exact (hc₀.trans_le (h₄ (hc'.1 ha))).trans_eq hc₁.symm
      · exact le_rfl

/-- The probabilities of the first place. -/
private def first (μ : (game d).toStrategicGame.mixedExtension.Profile) : ℝ × ℝ :=
  ((μ .row).weights (0 : Fin 2), (μ .col).weights (0 : Fin 2))

private theorem eq_of_weights_eq {x y : StdSimplex ℝ (Fin 2)} (h : x.weights 0 = y.weights 0) :
    x = y := by
  refine StdSimplex.ext (Finsupp.ext fun k => ?_)
  have h₁ := weights_add x
  have h₂ := weights_add y
  fin_cases k
  · exact h
  · change x.weights 1 = y.weights 1
    linarith

private theorem injective_first : Function.Injective (first (d := d)) := fun μ ν h => by
  funext i
  cases i
  exacts [eq_of_weights_eq (congrArg Prod.fst h), eq_of_weights_eq (congrArg Prod.snd h)]

/-- The friends go to the first place with the probabilities `a` and `b`. -/
private theorem exists_first {a b : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (hb : 0 ≤ b) (hb' : b ≤ 1) :
    ∃ μ, first (d := d) μ = (a, b) := by
  have key {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) : ∃ x : StdSimplex ℝ (Fin 2), x.weights 0 = a :=
    ⟨⟨Finsupp.equivFunOnFinite.symm ![a, 1 - a], fun k => by
      fin_cases k
      exacts [ha, sub_nonneg.2 ha'], by
        rw [Finsupp.sum_fintype _ _ fun _ => rfl, Fin.sum_univ_two]
        simp⟩, rfl⟩
  obtain ⟨x, hx⟩ := key ha ha'
  obtain ⟨y, hy⟩ := key hb hb'
  exact ⟨fun | .row => x | .col => y, Prod.ext hx hy⟩

/-- Three equilibria: meet at the first place, meet at the second place, or choose at random. -/
theorem ncard_eq_three :
    {μ | (game 1).toStrategicGame.mixedExtension.IsNashEquilibrium μ}.ncard = 3 := by
  have himage : first '' {μ | (game 1).toStrategicGame.mixedExtension.IsNashEquilibrium μ} =
      {(1, 1), (0, 0), (1 / 2, 1 / 2)} := by
    ext p
    constructor
    · rintro ⟨μ, hμ, rfl⟩
      obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := (isNashEquilibrium_iff μ).1 hμ
      simp only [first, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
      by_cases hx₀ : (μ .row).weights (0 : Fin 2) = 0
      · have h₅ := h₂ (by rw [hx₀]; exact zero_ne_one)
        by_cases hy₀ : (μ .col).weights (0 : Fin 2) = 0
        · exact .inr (.inl ⟨hx₀, hy₀⟩)
        · linarith [h₃ hy₀]
      have h₅ := h₁ hx₀
      by_cases hy₁ : (μ .col).weights (0 : Fin 2) = 1
      · by_cases hx₁ : (μ .row).weights (0 : Fin 2) = 1
        · exact .inl ⟨hx₁, hy₁⟩
        · linarith [h₂ hx₁]
      have h₆ := h₄ hy₁
      have h₇ := h₂ fun h => by linarith
      have h₈ := h₃ fun h => by linarith
      exact .inr (.inr ⟨by linarith, by linarith⟩)
    · have key {a b : ℝ} (h : (a = 1 ∧ b = 1) ∨ (a = 0 ∧ b = 0) ∨ a = 1 / 2 ∧ b = 1 / 2) :
          (a, b) ∈ first '' {μ | (game 1).toStrategicGame.mixedExtension.IsNashEquilibrium μ} := by
        obtain ⟨μ, hμ⟩ := exists_first (d := 1) (a := a) (b := b)
          (by rcases h with h | h | h <;> norm_num [h.1])
          (by rcases h with h | h | h <;> norm_num [h.1])
          (by rcases h with h | h | h <;> norm_num [h.2])
          (by rcases h with h | h | h <;> norm_num [h.2])
        refine ⟨μ, (isNashEquilibrium_iff μ).2 ?_, hμ⟩
        have h₁ : (μ .row).weights (0 : Fin 2) = a := congrArg Prod.fst hμ
        have h₂ : (μ .col).weights (0 : Fin 2) = b := congrArg Prod.snd hμ
        rw [h₁, h₂]
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num
      rintro (rfl | rfl | rfl)
      exacts [key (.inl ⟨rfl, rfl⟩), key (.inr (.inl ⟨rfl, rfl⟩)), key (.inr (.inr ⟨rfl, rfl⟩))]
  rw [← injective_first.injOn.ncard_image, himage]
  rw [Set.ncard_insert_of_notMem (by simp), Set.ncard_pair (by simp)]

/-- Exactly two equilibria: meet at the first place, or meet at the second place. -/
theorem ncard_eq_two :
    {μ | (game 0).toStrategicGame.mixedExtension.IsNashEquilibrium μ}.ncard = 2 := by
  have himage : first '' {μ | (game 0).toStrategicGame.mixedExtension.IsNashEquilibrium μ} =
      {(1, 1), (0, 0)} := by
    ext p
    constructor
    · rintro ⟨μ, hμ, rfl⟩
      obtain ⟨⟨-, h₂⟩, -, h₄⟩ := (isNashEquilibrium_iff μ).1 hμ
      have hx : 0 ≤ (μ .row).weights (0 : Fin 2) := (μ .row).nonneg _
      have hy : 0 ≤ (μ .col).weights (0 : Fin 2) := (μ .col).nonneg _
      simp only [first, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
      simp only [mul_zero] at h₂ h₄
      by_cases hx₁ : (μ .row).weights (0 : Fin 2) = 1
      · refine .inl ⟨hx₁, by_contra fun h => ?_⟩
        linarith [h₄ h]
      · have hy₀ := (h₂ hx₁).antisymm hy
        exact .inr ⟨(h₄ (by rw [hy₀]; exact zero_ne_one)).antisymm hx, hy₀⟩
    · have key {a b : ℝ} (h : (a = 1 ∧ b = 1) ∨ (a = 0 ∧ b = 0)) :
          (a, b) ∈ first '' {μ | (game 0).toStrategicGame.mixedExtension.IsNashEquilibrium μ} := by
        obtain ⟨μ, hμ⟩ := exists_first (d := 0) (a := a) (b := b)
          (by rcases h with h | h <;> norm_num [h.1]) (by rcases h with h | h <;> norm_num [h.1])
          (by rcases h with h | h <;> norm_num [h.2]) (by rcases h with h | h <;> norm_num [h.2])
        refine ⟨μ, (isNashEquilibrium_iff μ).2 ?_, hμ⟩
        have h₁ : (μ .row).weights (0 : Fin 2) = a := congrArg Prod.fst hμ
        have h₂ : (μ .col).weights (0 : Fin 2) = b := congrArg Prod.snd hμ
        rw [h₁, h₂]
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num
      rintro (rfl | rfl)
      exacts [key (.inl ⟨rfl, rfl⟩), key (.inr ⟨rfl, rfl⟩)]
  rw [← injective_first.injOn.ncard_image, himage, Set.ncard_pair (by simp)]

end

end GameTheoryLib.Examples.MeetingPoint
