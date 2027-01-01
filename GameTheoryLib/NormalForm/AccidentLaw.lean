module

public import GameTheoryLib.NormalForm.TwoPlayer
public import Mathlib.Basic.NNReal.Defs

import Mathlib.Tactic.Linarith

/-!
# Who pays after an accident

An injurer and a victim choose how much they spend on care. This determines the expected loss of the
victim. The law says which share of the loss the injurer must pay. Each of them only looks at the
own costs: the care, and the own share of the loss. Together, they should make the sum of all costs
as small as possible.

If the injurer always pays, then the victim takes no care (`victim_care_eq_zero`). If the injurer
never pays, then the injurer takes no care (`injurer_care_eq_zero`). But a *standard of care* can
help. Let the injurer pay nothing after taking the efficient care, and everything if only the
injurer took too little care. Then the efficient care is the only equilibrium
(`IsNegligenceRule.isNashEquilibrium_iff`). Here it does not matter how the loss is shared if both
took too little care. It is also enough to observe the care of the injurer. The same is true with
the roles of both reversed (`IsContributoryRule.isNashEquilibrium_iff`).

Reference: Benoît & Kornhauser, *Game-Theoretic Analysis of Legal Rules and Institutions*, in:
*Handbook of Game Theory* 3 (2002), ch. 60, §§2.1–2.2, after Brown (1973).
-/

namespace GameTheoryLib

public section

open scoped NNReal

/-- The injurer spends `x` on care, and the victim spends `y`. Then the expected loss is
`loss x y`. -/
structure AccidentProblem where
  /-- The expected loss of the victim. -/
  loss : ℝ≥0 → ℝ≥0 → ℝ
  /-- The loss is not negative. -/
  loss_nonneg : ∀ x y, 0 ≤ loss x y

namespace AccidentProblem

variable (P : AccidentProblem) {share : ℝ≥0 → ℝ≥0 → ℝ} {x₀ y₀ x y : ℝ≥0}

/-- The sum of all costs. -/
@[expose] def totalCost (x y : ℝ≥0) : ℝ := x + y + P.loss x y

/-- The game for a rule of law. The injurer pays the share `share x y` of the loss.

Reference: Benoît & Kornhauser (2002), §2.1, equations (2) and (3). -/
@[expose] def game (share : ℝ≥0 → ℝ≥0 → ℝ) : TwoPlayerGame ℝ≥0 ℝ≥0 ℝ where
  payoff₁ x y := -(x + share x y * P.loss x y)
  payoff₂ x y := -(y + (1 - share x y) * P.loss x y)

/-- The levels of care `x₀` and `y₀` are the only ones with the smallest sum of all costs. -/
@[expose] def IsEfficientCare (x₀ y₀ : ℝ≥0) : Prop :=
  ∀ x y, P.totalCost x y ≤ P.totalCost x₀ y₀ → x = x₀ ∧ y = y₀

/-- The levels of care are an equilibrium if nobody can lower the own costs. -/
theorem isNashEquilibrium_iff :
    (P.game share).toStrategicGame.IsNashEquilibrium ((P.game share).profile x y) ↔
      (∀ x' : ℝ≥0, x + share x y * P.loss x y ≤ x' + share x' y * P.loss x' y) ∧
        ∀ y' : ℝ≥0, y + (1 - share x y) * P.loss x y ≤ y' + (1 - share x y') * P.loss x y' := by
  rw [TwoPlayerGame.isNashEquilibrium_iff]
  simp only [game, neg_le_neg_iff]

/-- A rule with a standard of care for the injurer. The injurer pays nothing after taking the
care `X`. With less care, the injurer pays everything if the victim takes the care `Y`. If both take
too little care, then they share the loss in any way.

For `Y = 0`, this is the pure negligence rule. If the injurer pays nothing whenever the victim takes
too little care, then it is negligence with contributory negligence. Otherwise, it is comparative
negligence.

Reference: Benoît & Kornhauser (2002), §2.1, equation (1a), and §2.2. -/
structure IsNegligenceRule (share : ℝ≥0 → ℝ≥0 → ℝ) (X Y : ℝ≥0) : Prop where
  /-- The injurer pays nothing after taking enough care. -/
  eq_zero : ∀ x y, X ≤ x → share x y = 0
  /-- The injurer pays everything if only the injurer took too little care. -/
  eq_one : ∀ x y, x < X → Y ≤ y → share x y = 1
  /-- Nobody pays a negative share of the loss. -/
  mem_Icc : ∀ x y, share x y ∈ Set.Icc (0 : ℝ) 1

/-- A rule with a standard of care for the victim. The victim pays nothing after taking the
care `Y`. With less care, the victim pays everything if the injurer takes the care `X`. If both take
too little care, then they share the loss in any way.

For `X = 0`, this is strict liability with contributory negligence. If the injurer pays everything
whenever the injurer takes too little care, then it is strict liability with dual contributory
negligence.

Reference: Benoît & Kornhauser (2002), §2.1, equations (1a) and (1b). -/
structure IsContributoryRule (share : ℝ≥0 → ℝ≥0 → ℝ) (X Y : ℝ≥0) : Prop where
  /-- The victim pays nothing after taking enough care. -/
  eq_one : ∀ x y, Y ≤ y → share x y = 1
  /-- The victim pays everything if only the victim took too little care. -/
  eq_zero : ∀ x y, y < Y → X ≤ x → share x y = 0
  /-- Nobody pays a negative share of the loss. -/
  mem_Icc : ∀ x y, share x y ∈ Set.Icc (0 : ℝ) 1

variable {P}

/-- **A standard of care for the injurer leads to efficient care.** The injurer has the efficient
standard. The standard of the victim can be any number that is not larger than the efficient care,
for example zero. Then the efficient care is the only equilibrium.

Reference: Benoît & Kornhauser (2002), §2.1, and note 11 for the uniqueness. -/
theorem IsNegligenceRule.isNashEquilibrium_iff {Y : ℝ≥0} (hs : IsNegligenceRule share x₀ Y)
    (h : P.IsEfficientCare x₀ y₀) (hY : Y ≤ y₀) :
    (P.game share).toStrategicGame.IsNashEquilibrium ((P.game share).profile x y) ↔
      x = x₀ ∧ y = y₀ := by
  have hmin (x y : ℝ≥0) : P.totalCost x₀ y₀ ≤ P.totalCost x y := by
    by_contra! hlt
    obtain ⟨rfl, rfl⟩ := h x y hlt.le
    exact hlt.false
  have hY' : (Y : ℝ) ≤ y₀ := NNReal.coe_le_coe.2 hY
  have h₀ := P.loss_nonneg x₀ y₀
  rw [P.isNashEquilibrium_iff]
  constructor
  · rintro ⟨h₁, h₂⟩
    have h₁ := h₁ x₀
    rw [hs.eq_zero x₀ y le_rfl, zero_mul, add_zero] at h₁
    rcases lt_or_ge x x₀ with hx | hx
    · -- The injurer saves care. Then the sum of all costs is too small.
      have h₂ := h₂ Y
      rw [hs.eq_one x Y hx le_rfl, sub_self, zero_mul, add_zero] at h₂
      refine h x y ?_
      unfold totalCost
      linarith
    · have hx' : (x₀ : ℝ) ≤ x := NNReal.coe_le_coe.2 hx
      rw [hs.eq_zero x y hx, zero_mul, add_zero] at h₁
      obtain rfl : x = x₀ := le_antisymm (NNReal.coe_le_coe.1 h₁) hx
      have h₂ := h₂ y₀
      rw [hs.eq_zero x y le_rfl, hs.eq_zero x y₀ le_rfl] at h₂
      refine h x y ?_
      unfold totalCost
      linarith
  · rintro ⟨rfl, rfl⟩
    refine ⟨fun x' => ?_, fun y' => ?_⟩
    · rw [hs.eq_zero x y le_rfl, zero_mul, add_zero]
      rcases lt_or_ge x' x with hx | hx
      · rw [hs.eq_one x' y hx hY, one_mul]
        have h₁ := hmin x' y
        unfold totalCost at h₁
        linarith
      · rw [hs.eq_zero x' y hx, zero_mul, add_zero]
        exact NNReal.coe_le_coe.2 hx
    · rw [hs.eq_zero x y le_rfl, hs.eq_zero x y' le_rfl]
      have h₁ := hmin x y'
      unfold totalCost at h₁
      linarith

/-- The same problem with the roles reversed. -/
@[expose] def swap (P : AccidentProblem) : AccidentProblem where
  loss x y := P.loss y x
  loss_nonneg x y := P.loss_nonneg y x

/-- **A standard of care for the victim leads to efficient care.** The victim has the efficient
standard. The standard of the injurer can be any number that is not larger than the efficient care,
for example zero. Then the efficient care is the only equilibrium.

Reference: Benoît & Kornhauser (2002), §2.1, and note 9 for the reversed roles. -/
theorem IsContributoryRule.isNashEquilibrium_iff {X : ℝ≥0} (hs : IsContributoryRule share X y₀)
    (h : P.IsEfficientCare x₀ y₀) (hX : X ≤ x₀) :
    (P.game share).toStrategicGame.IsNashEquilibrium ((P.game share).profile x y) ↔
      x = x₀ ∧ y = y₀ := by
  have hs' : IsNegligenceRule (fun y x => 1 - share x y) y₀ X :=
    ⟨fun y x hy => by rw [hs.eq_one x y hy, sub_self],
      fun y x hy hx => by rw [hs.eq_zero x y hy hx, sub_zero],
      fun y x => ⟨sub_nonneg.2 (hs.mem_Icc x y).2, sub_le_self 1 (hs.mem_Icc x y).1⟩⟩
  have h' : P.swap.IsEfficientCare y₀ x₀ := fun y x hle => by
    refine (h x y ?_).symm
    unfold totalCost at hle ⊢
    simp only [swap] at hle
    linarith
  have key := hs'.isNashEquilibrium_iff (x := y) (y := x) h' hX
  rw [AccidentProblem.isNashEquilibrium_iff] at key ⊢
  simp only [swap, sub_sub_cancel] at key
  rw [and_comm, key, and_comm]

/-- **A high standard for the injurer.** The injurer pays if the injurer takes less care than `X`
and the victim takes the efficient care. If `X` is large enough, then the efficient care is an
equilibrium. The chapter says "sufficiently large". Here is a bound.

Reference: Benoît & Kornhauser (2002), §2.1. -/
theorem isNashEquilibrium_of_high_standard (h : P.IsEfficientCare x₀ y₀) {X : ℝ≥0}
    (hX : x₀ + P.loss x₀ y₀ ≤ X) (hX' : x₀ < X) :
    (P.game fun x y => if x < X ∧ y₀ ≤ y then 1 else 0).toStrategicGame.IsNashEquilibrium
      ((P.game _).profile x₀ y₀) := by
  have hmin (x y : ℝ≥0) : P.totalCost x₀ y₀ ≤ P.totalCost x y := by
    by_contra! hlt
    obtain ⟨rfl, rfl⟩ := h x y hlt.le
    exact hlt.false
  have h₀ := P.loss_nonneg x₀ y₀
  rw [P.isNashEquilibrium_iff]
  simp only [hX', le_refl, and_self, and_true, true_and, ite_true, one_mul, sub_self, zero_mul,
    add_zero]
  refine ⟨fun x' => ?_, fun y' => ?_⟩
  · split_ifs with hx
    · have h₁ := hmin x' y₀
      unfold totalCost at h₁
      linarith
    · have h₁ : (X : ℝ) ≤ x' := NNReal.coe_le_coe.2 (not_lt.1 hx)
      linarith
  · split_ifs with hy
    · rw [sub_self, zero_mul, add_zero]
      exact NNReal.coe_le_coe.2 hy
    · have h₁ := hmin x₀ y'
      unfold totalCost at h₁
      linarith

/-- If the injurer always pays, then the victim takes no care. -/
theorem victim_care_eq_zero
    (h : (P.game fun _ _ => 1).toStrategicGame.IsNashEquilibrium ((P.game _).profile x y)) :
    y = 0 := by
  rw [P.isNashEquilibrium_iff] at h
  have h₁ := h.2 0
  simp only [sub_self, zero_mul, add_zero, NNReal.coe_le_coe] at h₁
  exact le_antisymm h₁ zero_le

/-- If the injurer never pays, then the injurer takes no care. -/
theorem injurer_care_eq_zero
    (h : (P.game fun _ _ => 0).toStrategicGame.IsNashEquilibrium ((P.game _).profile x y)) :
    x = 0 := by
  rw [P.isNashEquilibrium_iff] at h
  have h₁ := h.1 0
  simp only [zero_mul, add_zero, NNReal.coe_le_coe] at h₁
  exact le_antisymm h₁ zero_le

end AccidentProblem

end

end GameTheoryLib
