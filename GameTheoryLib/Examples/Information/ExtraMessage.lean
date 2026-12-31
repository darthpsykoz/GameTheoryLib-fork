module

public import GameTheoryLib.Information.Bayesian.Implementation
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Data.Fintype.Prod

/-!
# An extra message removes a bad equilibrium

Two players have two types each, and all pairs of types are equally likely. The planner wants an
outcome that depends on the types. If the players only report their types, then honest reports are
an equilibrium (`isIncentiveCompatible_goal`). But there is a second equilibrium: both players
always report the second type. Its result is wrong (`not_implements_direct`).

The planner adds one message. The first player also says if the second player tells the truth or
lies. If the first player says "lie", then the planner uses the other type of the second player. Now
all equilibria lead to the goal (`implements_rules`), although one of them still has wrong reports.
There are only two players, so the general theorem of `Bayesian/Implementation` does not apply.

Reference: Palfrey, *Implementation Theory*, in *Handbook of Game Theory* 3 (2002), §3.2.3,
Example 5 (Holmström and Myerson).
-/

namespace GameTheoryLib.Examples.ExtraMessage

public section

open BayesianDomain Function

/-- The utility of each outcome for a type of a player. -/
@[expose] def value : Fin 2 → Fin 2 → Fin 3 → ℤ :=
  ![![![2, 1, 0], ![0, 4, 9]], ![![2, 1, 0], ![2, 1, -8]]]

/-- Two players with two types and private values. All pairs of types are equally likely. -/
@[expose] noncomputable def domain : BayesianDomain (Fin 2) (fun _ => Fin 2) (Fin 3) where
  weight _ _ := 1
  weight_nonneg _ _ := zero_le_one
  utility t i a := value i (t i) a

/-- The goal of the planner. If the second player has the second type, then the outcome is `1`.
Otherwise, it is `0` or `2`, and depends on the first player. -/
@[expose] def goal (t : Fin 2 → Fin 2) : Fin 3 := if t 1 = 1 then 1 else if t 0 = 0 then 0 else 2

/-- The players only report their types. -/
@[expose] def direct : Mechanism (Fin 2) (Fin 3) := ⟨fun _ => Fin 2, goal⟩

/-- Each player reports a type and one more bit. If the bit of the first player is `false`, then the
planner uses the other type of the second player. The bit of the second player does not matter. -/
@[expose] def rules : Mechanism (Fin 2) (Fin 3) where
  message _ := Fin 2 × Bool
  outcome m := goal ![(m 0).1, if (m 0).2 then (m 1).1 else 1 - (m 1).1]

/-- The expected values are integers, so they can be compared by a calculation. -/
private def total (x : (Fin 2 → Fin 2) → Fin 3) (i : Fin 2) (τ : Fin 2) : ℤ :=
  ∑ t with t i = τ, value i (t i) (x t)

private theorem interim_eq (x : (Fin 2 → Fin 2) → Fin 3) (i : Fin 2) (τ : Fin 2) :
    domain.interim x i τ = total x i τ := by
  simp [interim, domain, total]

private theorem isEquilibrium_iff {M : Mechanism (Fin 2) (Fin 3)}
    {σ : ∀ i : Fin 2, Fin 2 → M.message i} : domain.IsEquilibrium M σ ↔
      ∀ i τ m, total (fun t => M.outcome (update (fun j => σ j (t j)) i m)) i τ ≤
        total (result M σ) i τ := by
  simp only [IsEquilibrium, interim_eq, Int.cast_le]

/-- Honest reports are an equilibrium. -/
theorem isIncentiveCompatible_goal : domain.IsIncentiveCompatible goal := by
  simp only [IsIncentiveCompatible, interim_eq, Int.cast_le]
  decide +kernel

/-- If the players only report their types, then there is an equilibrium with a wrong result. -/
theorem not_implements_direct : ¬ domain.Implements direct {goal} := by
  intro h
  let σ (_ : Fin 2) (_ : Fin 2) : Fin 2 := 1
  have hσ : domain.IsEquilibrium direct σ := isEquilibrium_iff.2 (by
    change ∀ (i : Fin 2) (τ m : Fin 2),
      total (fun t => goal (update (fun j => σ j (t j)) i m)) i τ ≤
        total (fun t => goal fun j => σ j (t j)) i τ
    decide +kernel)
  have h₁ : result direct σ = goal := (h _).2 ⟨σ, hσ, rfl⟩
  have h₂ : goal (fun _ => 1) = goal fun _ => 0 := congrFun h₁ fun _ => 0
  revert h₂
  decide

/-- The outcome of the rules, with simple types. -/
private def outcomeOf (m : Fin 2 → Fin 2 × Bool) : Fin 3 :=
  goal ![(m 0).1, if (m 0).2 then (m 1).1 else 1 - (m 1).1]

private theorem result_eq : ∀ σ : Fin 2 → Fin 2 → Fin 2 × Bool,
    (∀ (i τ : Fin 2) (m : Fin 2 × Bool),
      total (fun t => outcomeOf (update (fun j => σ j (t j)) i m)) i τ ≤
        total (fun t => outcomeOf fun j => σ j (t j)) i τ) →
        ∀ t, outcomeOf (fun j => σ j (t j)) = goal t := by
  decide +kernel

/-- **The extra message helps.** All equilibria lead to the goal. -/
theorem implements_rules : domain.Implements rules {goal} := by
  intro f
  rw [Set.mem_singleton_iff]
  constructor
  · rintro rfl
    let σ (_ : Fin 2) (τ : Fin 2) : Fin 2 × Bool := (τ, true)
    refine ⟨σ, isEquilibrium_iff.2 ?_, ?_⟩
    · change ∀ (i : Fin 2) (τ : Fin 2) (m : Fin 2 × Bool),
        total (fun t => outcomeOf (update (fun j => σ j (t j)) i m)) i τ ≤
          total (fun t => outcomeOf fun j => σ j (t j)) i τ
      decide +kernel
    · funext t
      revert t
      change ∀ t : Fin 2 → Fin 2, outcomeOf (fun j => σ j (t j)) = goal t
      decide +kernel
  · rintro ⟨σ, hσ, rfl⟩
    exact funext (result_eq σ (isEquilibrium_iff.1 hσ))

end

end GameTheoryLib.Examples.ExtraMessage
