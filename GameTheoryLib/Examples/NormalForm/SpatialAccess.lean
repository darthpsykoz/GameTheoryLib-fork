module

public import GameTheoryLib.Coalitional.StableSet
public import GameTheoryLib.NormalForm.Basic
public import Mathlib.Data.ZMod.Basic

import Mathlib.Order.Preorder.Finite
import Mathlib.Tactic.Linarith

/-!
# Random access when users only disturb receivers near them

Each user sends to one receiver, and is also heard by some other receivers. In one time slot, each
user transmits or waits. A transmission is successful if the receiver hears no other user. Then the
user gets one. Each transmission costs `c`. A user can disturb another user who does not disturb the
first one.

**With a price** `0 < c < 1`, the equilibria are exactly the stable sets of von Neumann and
Morgenstern for the relation "disturbs" (`isNashEquilibrium_iff_isStableFor`). So:

- If users only disturb each other mutually, then there is an equilibrium
  (`exists_isNashEquilibrium_of_symmetric`).
- If nobody disturbs somebody else in a circle, then there is exactly one equilibrium
  (`existsUnique_isNashEquilibrium`).
- If the users disturb each other in a circle, then there is an equilibrium if and only if their
  number is even (`exists_isNashEquilibrium_circle_iff`). This can happen for three receivers whose
  ranges overlap in pairs.

**Which equilibria do not depend on the price?** If all transmissions are successful and each
receiver hears a user, then this is an equilibrium (`isNashEquilibrium_of_covers`). There are at
most as many successful transmissions as receivers (`sum_payoff_le`).

**Without a price**, it is also an equilibrium that each receiver hears two or more users. Then
nobody gets anything (`isNashEquilibrium_of_crowded`).

## References

* `[LT11]`, §9.3.3
-/

namespace GameTheoryLib.Examples.SpatialAccess

@[expose] public section

open Finset Function StrategicGame

variable {N R : Type*}

open Classical in
/-- The game of one time slot. Here `d j i` says that user `j` disturbs user `i`. The action `true`
is to transmit, and `false` is to wait. -/
noncomputable def spatialGame (d : N → N → Prop) (c : ℝ) : StrategicGame N ℝ where
  strategy _ := Bool
  payoff p i := if p i then (if ∃ j, p j = true ∧ d j i then 0 else 1) - c else 0

/-- User `i` sends to `receiver i`, and `hears r j` says that the receiver `r` hears user `j`. So
user `j` disturbs user `i` if the receiver of `i` hears `j`.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), §9.3.3. -/
def Disturbs (receiver : N → R) (hears : R → N → Prop) (j i : N) : Prop :=
  j ≠ i ∧ hears (receiver i) j

variable {d : N → N → Prop} {c : ℝ} {p : N → Bool}

section Relation

variable [DecidableEq N]

private theorem exists_update_iff (hd : ∀ i, ¬ d i i) (i : N) (a : Bool) :
    (∃ j, update p i a j = true ∧ d j i) ↔ ∃ j, p j = true ∧ d j i := by
  refine exists_congr fun j => and_congr_left fun hj => ?_
  have hne : j ≠ i := by
    rintro rfl
    exact hd j hj
  rw [update_of_ne hne]

/-- No user can gain by a change to the other action. -/
private theorem isNash_iff (hd : ∀ i, ¬ d i i) :
    (spatialGame d c).IsNashEquilibrium p ↔ ∀ i,
      (p i = true → (∃ j, p j = true ∧ d j i) → c ≤ 0) ∧
      (p i = true → (¬ ∃ j, p j = true ∧ d j i) → c ≤ 1) ∧
      (p i = false → (∃ j, p j = true ∧ d j i) → 0 ≤ c) ∧
      (p i = false → (¬ ∃ j, p j = true ∧ d j i) → 1 ≤ c) := by
  classical
  have h (i : N) (a : Bool) : (spatialGame d c).payoff (update p i a) i =
      if a then (if ∃ j, p j = true ∧ d j i then 0 else 1) - c else 0 := by
    simp only [spatialGame, exists_update_iff hd, update_self]
  refine forall_congr' fun i => ?_
  have h₀ : (spatialGame d c).payoff p i =
      if p i then (if ∃ j, p j = true ∧ d j i then 0 else 1) - c else 0 := by
    exact (congrArg (fun q => (spatialGame d c).payoff q i) (update_eq_self i p)).symm.trans
      (h i (p i))
  change (∀ a : Bool, (spatialGame d c).payoff (update p i a) i ≤ _) ↔ _
  simp only [h, h₀, Bool.forall_bool]
  by_cases h₁ : ∃ j, p j = true ∧ d j i <;> cases hp : p i <;> simp [h₁]

/-- **With a price, the equilibria are the stable sets.** A user transmits if and only if no other
user who transmits disturbs this user. So all transmissions are successful. -/
theorem isNashEquilibrium_iff_isStableFor (hd : ∀ i, ¬ d i i) (hc₀ : 0 < c) (hc₁ : c < 1) :
    (spatialGame d c).IsNashEquilibrium p ↔ IsStableFor d Set.univ {i | p i = true} := by
  rw [isNash_iff hd]
  refine forall_congr' fun i => ?_
  have h : (∀ y ∈ {i | p i = true}, ¬ d y i) ↔ ¬ ∃ j, p j = true ∧ d j i := by
    simp
  rw [h]
  by_cases h₁ : ∃ j, p j = true ∧ d j i <;> cases hp : p i <;>
    simp [h₁, hp, hc₀, hc₀.le, hc₁, hc₁.le]

/-- Without a price, only a user who is not disturbed must transmit. -/
theorem isNashEquilibrium_zero_iff (hd : ∀ i, ¬ d i i) :
    (spatialGame d 0).IsNashEquilibrium p ↔ ∀ i, p i = true ∨ ∃ j, p j = true ∧ d j i := by
  rw [isNash_iff hd]
  refine forall_congr' fun i => ?_
  by_cases h₁ : ∃ j, p j = true ∧ d j i <;> cases hp : p i <;> simp [h₁]

private theorem exists_isNash_of_isStableFor (hd : ∀ i, ¬ d i i) (hc₀ : 0 < c) (hc₁ : c < 1)
    {V : Set N} (hV : IsStableFor d Set.univ V) :
    ∃ p, (spatialGame d c).IsNashEquilibrium p ∧ {i | p i = true} = V := by
  classical
  have h : {i | decide (i ∈ V) = true} = V := by simp
  refine ⟨fun i => decide (i ∈ V), (isNashEquilibrium_iff_isStableFor hd hc₀ hc₁).2 ?_, h⟩
  rwa [h]

/-- **If users only disturb each other mutually,** then each group of users who do not disturb each
other can transmit in some equilibrium. In particular, there is an equilibrium. -/
theorem exists_isNashEquilibrium_of_symmetric [Finite N] (hd : ∀ i, ¬ d i i)
    (hsymm : ∀ i j, d i j → d j i) (hc₀ : 0 < c) (hc₁ : c < 1) {S : Set N}
    (hS : ∀ i ∈ S, ∀ j ∈ S, ¬ d i j) :
    ∃ p, (spatialGame d c).IsNashEquilibrium p ∧ ∀ i ∈ S, p i = true := by
  obtain ⟨V, hSV, hV⟩ :=
    Finite.exists_le_maximal (p := fun V : Set N => ∀ i ∈ V, ∀ j ∈ V, ¬ d i j) hS
  have hstab : IsStableFor d Set.univ V := by
    refine isStableFor_iff.2 ⟨Set.subset_univ V, hV.prop, fun x _ hx => ?_⟩
    by_contra! h
    refine hx (hV.le_of_ge (y := insert x V) ?_ (Set.subset_insert x V) (Set.mem_insert x V))
    rintro i (rfl | hi) j (rfl | hj)
    · exact hd _
    · exact fun hij => h j hj (hsymm _ _ hij)
    · exact h i hi
    · exact hV.prop i hi j hj
  obtain ⟨p, hp, rfl⟩ := exists_isNash_of_isStableFor hd hc₀ hc₁ hstab
  exact ⟨p, hp, fun i hi => hSV hi⟩

/-- **If there is no circle of users who disturb the next one,** then there is exactly one
equilibrium. -/
theorem existsUnique_isNashEquilibrium [Finite N] (hd : ∀ i, ¬ Relation.TransGen d i i)
    (hc₀ : 0 < c) (hc₁ : c < 1) : ∃! p, (spatialGame d c).IsNashEquilibrium p := by
  have hd' (i : N) : ¬ d i i := fun h => hd i (.single h)
  obtain ⟨V, hV, huniq⟩ := existsUnique_isStableFor hd Set.univ
  obtain ⟨p, hp, hpV⟩ := exists_isNash_of_isStableFor hd' hc₀ hc₁ hV
  refine ⟨p, hp, fun q hq => funext fun i => Bool.eq_iff_iff.2 ?_⟩
  have h := (huniq _ ((isNashEquilibrium_iff_isStableFor hd' hc₀ hc₁).1 hq)).trans hpV.symm
  exact Set.ext_iff.1 h i

end Relation

/-! ### Users in a circle -/

/-- **An odd circle has no equilibrium.** There are `n ≥ 2` users and receivers in a circle. User
`i` sends to the receiver `i`, and only the receiver `i + 1` also hears this user. Then there is an
equilibrium if and only if `n` is even.

For `n = 3`, this is a case of the picture with three receivers in Lasaulce & Tembine, *Game Theory
and Learning for Wireless Networks* (2011), Figure 9.1, with one user in each area that belongs to
exactly two receivers. -/
theorem exists_isNashEquilibrium_circle_iff {n : ℕ} (hn : 2 ≤ n) (hc₀ : 0 < c) (hc₁ : c < 1) :
    (∃ p, (spatialGame (Disturbs (N := ZMod n) id fun r j => r = j ∨ r = j + 1)
      c).IsNashEquilibrium p) ↔ Even n := by
  have : Fact (1 < n) := ⟨hn⟩
  have hdist (j i : ZMod n) :
      Disturbs (N := ZMod n) id (fun r j => r = j ∨ r = j + 1) j i ↔ i = j + 1 := by
    refine ⟨fun h => h.2.resolve_left h.1.symm, fun h => ⟨?_, .inr h⟩⟩
    rintro rfl
    simp at h
  have key (p : ZMod n → Bool) : (spatialGame (Disturbs (N := ZMod n) id
      fun r j => r = j ∨ r = j + 1) c).IsNashEquilibrium p ↔ ∀ i, p (i + 1) = !p i := by
    rw [isNashEquilibrium_iff_isStableFor (fun i h => h.1 rfl) hc₀ hc₁]
    refine (Equiv.addRight (1 : ZMod n)).forall_congr_right.symm.trans (forall_congr' fun i => ?_)
    simp only [Equiv.coe_addRight, Set.mem_ofPred_eq, Set.mem_univ, true_and, hdist, add_left_inj]
    have h : (∀ y, p y = true → ¬ i = y) ↔ ¬ p i = true :=
      ⟨fun h hi => h i hi rfl, fun h y hy hiy => h (hiy ▸ hy)⟩
    rw [h]
    cases p (i + 1) <;> cases p i <;> simp
  refine (exists_congr key).trans ?_
  constructor
  · rintro ⟨p, hp⟩
    have h (k : ℕ) : p k = xor (p 0) (decide (Odd k)) := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Nat.cast_succ, hp, ih]
        by_cases hk : Odd k <;> simp [hk, Nat.odd_add_one]
    have h₁ := h n
    rw [ZMod.natCast_self] at h₁
    by_contra h₂
    rw [Nat.not_even_iff_odd] at h₂
    simp [h₂] at h₁
  · intro h
    refine ⟨fun i => decide (ZMod.castHom h.two_dvd (ZMod 2) i = 0), fun i => ?_⟩
    simp only [map_add, map_one]
    generalize ZMod.castHom h.two_dvd (ZMod 2) i = z
    revert z
    decide

/-! ### Receivers -/

variable {receiver : N → R} {hears : R → N → Prop}

/-- **Equilibria for each price.** Let all transmissions be successful, and let each receiver hear a
user who transmits. Then nobody can gain.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), §9.3.3.2,
the configurations C1, C2 and C3. -/
theorem isNashEquilibrium_of_covers [DecidableEq N] (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1)
    (hfree : ∀ i j, p i = true → p j = true → ¬ Disturbs receiver hears j i)
    (hcov : ∀ r, ∃ j, p j = true ∧ hears r j) :
    (spatialGame (Disturbs receiver hears) c).IsNashEquilibrium p := by
  refine (isNash_iff fun i h => h.1 rfl).2 fun i => ⟨fun hi ⟨j, hj, hji⟩ => ?_, fun _ _ => hc₁,
    fun _ _ => hc₀, fun hi h => ?_⟩
  · exact absurd hji (hfree i j hi hj)
  · obtain ⟨j, hj, hr⟩ := hcov (receiver i)
    refine absurd ⟨j, hj, ?_, hr⟩ h
    rintro rfl
    simp [hi] at hj

/-- **At most one success for each receiver.** So if each receiver has a successful user, then the
sum of the payoffs cannot be higher.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), §9.3.3.2,
the configuration C3. -/
theorem sum_payoff_le [Fintype N] [Fintype R] (hown : ∀ i, hears (receiver i) i) (hc : 0 ≤ c)
    (p : N → Bool) :
    ∑ i, (spatialGame (Disturbs receiver hears) c).payoff p i ≤ Fintype.card R := by
  classical
  let S : Finset N := {i | p i = true ∧ ¬ ∃ j, p j = true ∧ Disturbs receiver hears j i}
  have h₁ (i : N) : (spatialGame (Disturbs receiver hears) c).payoff p i ≤
      if i ∈ S then 1 else 0 := by
    simp only [spatialGame, S, mem_filter, mem_univ, true_and]
    by_cases h : ∃ j, p j = true ∧ Disturbs receiver hears j i <;> cases hp : p i <;> simp [h, hc]
  have h₂ : #S ≤ Fintype.card R := by
    refine card_le_card_of_injOn receiver (fun _ _ => mem_univ _) fun i hi j hj hij => ?_
    by_contra hne
    exact (mem_filter.1 hj).2.2 ⟨i, (mem_filter.1 hi).2.1, hne, hij ▸ hown i⟩
  calc _ ≤ ∑ i, if i ∈ S then (1 : ℝ) else 0 := sum_le_sum fun i _ => h₁ i
    _ = #S := by simp
    _ ≤ Fintype.card R := Nat.cast_le.2 h₂

/-- **Without a price, a crowd is also an equilibrium.** If each receiver hears two or more users
who transmit, then nobody is successful, and nobody can change this.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), §9.3.3.2,
the configuration C0 with pure strategies. -/
theorem isNashEquilibrium_of_crowded [DecidableEq N]
    (hp : ∀ r, ∃ i j, i ≠ j ∧ p i = true ∧ p j = true ∧ hears r i ∧ hears r j) :
    (spatialGame (Disturbs receiver hears) 0).IsNashEquilibrium p ∧
      ∀ i, (spatialGame (Disturbs receiver hears) 0).payoff p i = 0 := by
  have h (k : N) : ∃ j, p j = true ∧ Disturbs receiver hears j k := by
    obtain ⟨i, j, hij, hi, hj, hi', hj'⟩ := hp (receiver k)
    rcases eq_or_ne i k with rfl | hik
    · exact ⟨j, hj, hij.symm, hj'⟩
    · exact ⟨i, hi, hik, hi'⟩
  refine ⟨(isNashEquilibrium_zero_iff fun i h => h.1 rfl).2 fun i => .inr (h i), fun i => ?_⟩
  simp [spatialGame, h i]

end

end GameTheoryLib.Examples.SpatialAccess
