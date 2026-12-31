module

public import GameTheoryLib.NormalForm.Implementation
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Pi

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Lattice
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Set.Finite.Range
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push

/-!
# Rules of a game for players with private information

A planner wants an outcome that depends on the types of the players. Each player only knows the own
type. The planner writes the rules of a game (`Mechanism`), and the players play a Bayesian
equilibrium. The planner succeeds if *all* equilibria lead to the goal.

There are two conditions for this. First, the goal is *incentive compatible*: no player wants to
report a wrong type if all others are honest. This is enough for *one* good equilibrium
(`isIncentiveCompatible_iff`, the revelation principle). Second, the goal is *Bayesian monotonic*:
if the players report wrong types and get a wrong outcome, then some player can object, and this
player would not object if all were honest.

Both conditions are necessary (`BayesianDomain.Implements.isIncentiveCompatible`,
`BayesianDomain.Implements.isBayesianMonotonic`). For three or more players, they are also enough if
all types are possible, each player knows the best outcome, and no outcome is the best one for two
players (`exists_implements_iff`). For example, this holds if the players share goods and everyone
wants all of them.
-/

namespace GameTheoryLib

public section

open Finset Function

/-- What the players know and want. The set of all type profiles is finite. -/
structure BayesianDomain (N : Type*) (T : N → Type*) (A : Type*) where
  /-- How likely the type profile `t` is for player `i`, given the type `t i`. Only the proportions
  matter, so the weights do not need to add up to one. A common prior is also possible. -/
  weight : N → (∀ i, T i) → ℝ
  /-- The weights are not negative. -/
  weight_nonneg : ∀ i t, 0 ≤ weight i t
  /-- The utility of an outcome for a player at a type profile. -/
  utility : (∀ i, T i) → N → A → ℝ

namespace BayesianDomain

variable {N A : Type*} {T : N → Type*}

/-- All type profiles are possible for all players.

Reference: Palfrey, *Implementation Theory*, in *Handbook of Game Theory* 3 (2002), §3.1. -/
@[expose] def IsDiffuse (D : BayesianDomain N T A) : Prop := ∀ i t, 0 < D.weight i t

/-- If the players report the types `α i (t i)` and not the types `t i`, then the goal `f` leads to
this outcome.

Reference: Palfrey, *Implementation Theory*, in *Handbook of Game Theory* 3 (2002), §3.2.3. -/
@[expose] def deceive (α : ∀ i, T i → T i) (f : (∀ i, T i) → A) : (∀ i, T i) → A :=
  fun t => f fun i => α i (t i)

/-- The outcome under the rules `M` if the players use the strategies `σ`. -/
@[expose] def result (M : Mechanism N A) (σ : ∀ i, T i → M.message i) : (∀ i, T i) → A :=
  fun t => M.outcome fun i => σ i (t i)

variable [Fintype N] [DecidableEq N] [∀ i, Fintype (T i)] [∀ i, DecidableEq (T i)]
variable (D : BayesianDomain N T A)

/-- What player `i` with the type `τ` expects if the outcome is `x t` for the types `t`. This is the
expected value, up to the total weight of the type `τ`.

Reference: Palfrey, *Implementation Theory*, in *Handbook of Game Theory* 3 (2002), §3.1. -/
@[expose] def interim (x : (∀ i, T i) → A) (i : N) (τ : T i) : ℝ :=
  ∑ t with t i = τ, D.weight i t * D.utility t i (x t)

/-- **Bayesian equilibrium** under the rules `M`: no type of a player can gain with another message.
Only pure strategies are considered.

Reference: Palfrey, *Implementation Theory*, in *Handbook of Game Theory* 3 (2002),
Definition 16. -/
@[expose] def IsEquilibrium (M : Mechanism N A) (σ : ∀ i, T i → M.message i) : Prop :=
  ∀ i τ (m : M.message i),
    D.interim (fun t => M.outcome (update (fun j => σ j (t j)) i m)) i τ ≤
      D.interim (result M σ) i τ

/-- The rules `M` implement a set `F` of goals if the results of the Bayesian equilibria are exactly
the goals in `F`.

Reference: Palfrey, *Implementation Theory*, in *Handbook of Game Theory* 3 (2002),
Definition 17. -/
@[expose] def Implements (M : Mechanism N A) (F : Set ((∀ i, T i) → A)) : Prop :=
  ∀ f, f ∈ F ↔ ∃ σ, D.IsEquilibrium M σ ∧ result M σ = f

/-- A goal is **incentive compatible** if no player wants to report a wrong type while all others
are honest.

Reference: Palfrey, *Implementation Theory*, in *Handbook of Game Theory* 3 (2002),
Definition 18. -/
@[expose] def IsIncentiveCompatible (f : (∀ i, T i) → A) : Prop :=
  ∀ i τ τ', D.interim (fun t => f (update t i τ')) i τ ≤ D.interim f i τ

/-- Player `i` may ask for the outcomes `y` instead of the goal `f`: they do not depend on the type
of player `i`, and if all others are honest, then no type of player `i` likes `y` better. -/
@[expose] def MayAsk (f : (∀ i, T i) → A) (i : N) (y : (∀ i, T i) → A) : Prop :=
  (∀ t τ, y (update t i τ) = y t) ∧ ∀ τ, D.interim y i τ ≤ D.interim f i τ

/-- **Bayesian monotonicity.** Let the players report wrong types, and let the result not be in `F`.
Then for some type, a player would like to ask for other outcomes. But this player would not do so
if all others were honest.

The source does not say here that the other outcomes are independent of the own type. Its proof
needs this, and it is also a necessary condition.

Reference: Palfrey, *Implementation Theory*, in *Handbook of Game Theory* 3 (2002),
Definition 19. -/
@[expose] def IsBayesianMonotonic (F : Set ((∀ i, T i) → A)) : Prop :=
  ∀ f ∈ F, ∀ α : ∀ i, T i → T i, deceive α f ∉ F →
    ∃ i τ y, D.MayAsk f i y ∧ D.interim (deceive α f) i τ < D.interim (deceive α y) i τ

variable {D} {M : Mechanism N A} {F : Set ((∀ i, T i) → A)} {f x y : (∀ i, T i) → A}

theorem interim_congr {i : N} {τ : T i} (h : ∀ t, t i = τ → x t = y t) :
    D.interim x i τ = D.interim y i τ :=
  sum_congr rfl fun t ht => by rw [h t (mem_filter.1 ht).2]

theorem interim_mono {i : N} {τ : T i}
    (h : ∀ t, t i = τ → D.utility t i (x t) ≤ D.utility t i (y t)) :
    D.interim x i τ ≤ D.interim y i τ :=
  sum_le_sum fun t ht => mul_le_mul_of_nonneg_left (h t (mem_filter.1 ht).2) (D.weight_nonneg i t)

private theorem utility_le_of_interim_le (hD : D.IsDiffuse) {i : N} {τ : T i}
    (h : ∀ t, t i = τ → D.utility t i (x t) ≤ D.utility t i (y t))
    (hle : D.interim y i τ ≤ D.interim x i τ) (t : ∀ i, T i) (ht : t i = τ) :
    D.utility t i (y t) ≤ D.utility t i (x t) := by
  by_contra! hlt
  exact hle.not_gt (sum_lt_sum
    (fun s hs => mul_le_mul_of_nonneg_left (h s (mem_filter.1 hs).2) (D.weight_nonneg i s))
    ⟨t, by simp [ht], mul_lt_mul_of_pos_left hlt (hD i t)⟩)

/-- In an equilibrium, no type wants to behave like another type. -/
theorem IsEquilibrium.isIncentiveCompatible {σ : ∀ i, T i → M.message i}
    (h : D.IsEquilibrium M σ) : D.IsIncentiveCompatible (result M σ) := by
  intro i τ τ'
  refine (interim_congr fun t _ => ?_).trans_le (h i τ (σ i τ'))
  refine congrArg M.outcome (funext fun j => ?_)
  rcases eq_or_ne j i with rfl | hj
  · rw [update_self, update_self]
  · rw [update_of_ne hj, update_of_ne hj]

universe uN uA uT in
/-- **The revelation principle.** A goal is incentive compatible if and only if it is the result of
some equilibrium under some rules.

Reference: Palfrey, *Implementation Theory*, in *Handbook of Game Theory* 3 (2002), §3.2.1. -/
theorem isIncentiveCompatible_iff {N : Type uN} {A : Type uA} {T : N → Type uT} [Fintype N]
    [DecidableEq N] [∀ i, Fintype (T i)] [∀ i, DecidableEq (T i)] {D : BayesianDomain N T A}
    {f : (∀ i, T i) → A} : D.IsIncentiveCompatible f ↔
      ∃ (M : Mechanism.{uN, uA, uT} N A) (σ : ∀ i, T i → M.message i),
        D.IsEquilibrium M σ ∧ result M σ = f := by
  constructor
  · intro h
    refine ⟨⟨T, f⟩, fun _ τ => τ, fun i τ m => h i τ m, rfl⟩
  · rintro ⟨M, σ, hσ, rfl⟩
    exact hσ.isIncentiveCompatible

/-- **Only incentive compatible goals can be implemented.**

Reference: Palfrey, *Implementation Theory*, in *Handbook of Game Theory* 3 (2002), Theorem 20. -/
theorem Implements.isIncentiveCompatible (h : D.Implements M F) (hf : f ∈ F) :
    D.IsIncentiveCompatible f := by
  obtain ⟨σ, hσ, rfl⟩ := (h f).1 hf
  exact hσ.isIncentiveCompatible

/-- **Only Bayesian monotonic goals can be implemented.** Let the players use an equilibrium, but
behave like other types. If the result is wrong, then this is not an equilibrium. So some player can
gain with another message.

Reference: Palfrey, *Implementation Theory*, in *Handbook of Game Theory* 3 (2002), Theorem 20. -/
theorem Implements.isBayesianMonotonic (h : D.Implements M F) : D.IsBayesianMonotonic F := by
  intro f hf α hα
  obtain ⟨σ, hσ, rfl⟩ := (h f).1 hf
  have hno : ¬ D.IsEquilibrium M fun i τ => σ i (α i τ) := fun hσ' =>
    hα ((h _).2 ⟨_, hσ', rfl⟩)
  simp only [IsEquilibrium, not_forall, not_le] at hno
  obtain ⟨i, τ, m, hlt⟩ := hno
  refine ⟨i, τ, fun t => M.outcome (update (fun j => σ j (t j)) i m), ⟨fun t τ' => ?_,
    fun τ' => hσ i τ' m⟩, hlt⟩
  refine congrArg M.outcome (funext fun j => ?_)
  rcases eq_or_ne j i with rfl | hj
  · rw [update_self, update_self]
  · rw [update_of_ne hj, update_of_ne hj, update_of_ne hj]

section Rules

/-- A message to the planner: the own type, and perhaps an objection. An objection has a number, an
outcome, and the outcomes that the player asks for. -/
abbrev ObjectionMessage (T : N → Type*) (A : Type*) (i : N) :=
  T i × Option (ℕ × A × ((∀ i, T i) → A))

/-- The number in an objection. It is zero if there is no objection. -/
private def number {i : N} (m : ObjectionMessage T A i) : ℕ := (m.2.map Prod.fst).getD 0

omit [Fintype N] [DecidableEq N] [∀ i, Fintype (T i)] [∀ i, DecidableEq (T i)] in
private theorem exists_winner [Finite N] [Nonempty N] (m : ∀ i, ObjectionMessage T A i) :
    ∃ i, ∀ j, number (m j) ≤ number (m i) :=
  Finite.exists_max fun i => number (m i)

open Classical in
/-- What happens in the rules below. If nobody objects, then the goal is carried out for the
reported types. If only player `i` objects, then this player gets the outcomes that `i` asks for, if
this is allowed. If two players object, then an objection with the highest number wins. -/
private noncomputable def objectionOutcome [Nonempty N] (D : BayesianDomain N T A)
    (f : (∀ i, T i) → A) (m : ∀ i, ObjectionMessage T A i) : A :=
  if h : ∃ i, ∀ j ≠ i, (m j).2 = none then
    match (m h.choose).2 with
    | none => f fun i => (m i).1
    | some (_, _, y) => if D.MayAsk f h.choose y then y fun i => (m i).1 else f fun i => (m i).1
  else match (m (exists_winner m).choose).2 with
    | none => f fun i => (m i).1
    | some (_, a, _) => a

variable [Nonempty N] {m : ∀ i, ObjectionMessage T A i} {i : N}

private theorem objectionOutcome_of_none (h : ∀ j, (m j).2 = none) :
    objectionOutcome D f m = f fun i => (m i).1 := by
  have h₁ : ∃ i, ∀ j ≠ i, (m j).2 = none := ⟨Classical.arbitrary N, fun j _ => h j⟩
  rw [objectionOutcome, dite_eq_left h₁, h]

open Classical in
private theorem objectionOutcome_of_single {n : ℕ} {a : A} (h : ∀ j ≠ i, (m j).2 = none)
    (hi : (m i).2 = some (n, a, y)) : objectionOutcome D f m =
      if D.MayAsk f i y then y fun i => (m i).1 else f fun i => (m i).1 := by
  have h₁ : ∃ i, ∀ j ≠ i, (m j).2 = none := ⟨i, h⟩
  have h₂ : h₁.choose = i := by
    by_contra hne
    have := h₁.choose_spec i (Ne.symm hne)
    simp [hi] at this
  rw [objectionOutcome, dite_eq_left h₁]
  generalize h₁.choose = k at h₂
  subst h₂
  rw [hi]

private theorem objectionOutcome_of_winner {n : ℕ} {a : A} {j : N} (hj : j ≠ i)
    (hj' : (m j).2 ≠ none) (hi : (m i).2 = some (n, a, y))
    (hn : ∀ k ≠ i, number (m k) < n) : objectionOutcome D f m = a := by
  have h₁ : ¬ ∃ i, ∀ j ≠ i, (m j).2 = none := by
    rintro ⟨k, hk⟩
    rcases eq_or_ne j k with rfl | hjk
    · have := hk i (Ne.symm hj)
      simp [hi] at this
    · exact hj' (hk j hjk)
  have h₂ : (exists_winner m).choose = i := by
    by_contra hne
    have h₃ := (exists_winner m).choose_spec i
    have h₄ : number (m i) = n := by simp [number, hi]
    exact (hn _ hne).not_ge (h₄ ▸ h₃)
  rw [objectionOutcome, dite_eq_right h₁]
  generalize (exists_winner m).choose = k at h₂
  subst h₂
  rw [hi]

/-- The rules for the goal `f`: each player reports a type and can object. -/
noncomputable def objectionMechanism (D : BayesianDomain N T A) (f : (∀ i, T i) → A) :
    Mechanism N A where
  message := ObjectionMessage T A
  outcome := objectionOutcome D f

variable {σ : ∀ i, T i → ObjectionMessage T A i}

/-- In an equilibrium, a player whose type knows a best outcome gets the best outcome whenever
another player objects. Otherwise, an objection with a very high number would be better. -/
private theorem best_of_objection (hD : D.IsDiffuse)
    (hσ : D.IsEquilibrium (objectionMechanism D f) σ) {k : N} {b : A} (t : ∀ i, T i)
    (hb : ∀ s, s k = t k → ∀ a, D.utility s k a ≤ D.utility s k b) {j : N} (hj : j ≠ k)
    (hj' : (σ j (t j)).2 ≠ none) (a : A) :
    D.utility t k a ≤ D.utility t k (result (objectionMechanism D f) σ t) := by
  classical
  obtain ⟨B, hB⟩ := (Set.finite_range fun p : Σ i, T i => number (σ p.1 p.2)).bddAbove
  -- The type keeps the own report and the own wish, but asks for `b` with a high number.
  let y : (∀ i, T i) → A := ((σ k (t k)).2.map fun p => p.2.2).getD f
  let m : ObjectionMessage T A k := ((σ k (t k)).1, some (B + 1, b, y))
  let p (s : ∀ i, T i) : ∀ i, ObjectionMessage T A i := fun i => σ i (s i)
  let q (s : ∀ i, T i) : ∀ i, ObjectionMessage T A i := update (p s) k m
  have hq (s) : (q s k).2 = some (B + 1, b, y) := by simp only [q, update_self, m]
  have hq' (s) (i) (hi : i ≠ k) : q s i = σ i (s i) := update_of_ne hi _ _
  have hwin (s : ∀ i, T i) (i : N) (hi : i ≠ k) (hi' : (σ i (s i)).2 ≠ none) :
      objectionOutcome D f (q s) = b := by
    refine objectionOutcome_of_winner hi (by rwa [hq' s i hi]) (hq s) fun l hl => ?_
    rw [hq' s l hl]
    exact Nat.lt_succ_of_le (hB ⟨⟨l, s l⟩, rfl⟩)
  have hreport (s : ∀ i, T i) (hs : s k = t k) : (fun i => (q s i).1) = fun i => (p s i).1 := by
    funext i
    rcases eq_or_ne i k with rfl | hi
    · simp only [q, update_self, m, p, hs]
    · rw [hq' s i hi]
  have hle : ∀ s, s k = t k → D.utility s k (result (objectionMechanism D f) σ s) ≤
      D.utility s k (objectionOutcome D f (q s)) := by
    intro s hs
    by_cases h : ∃ i, i ≠ k ∧ (σ i (s i)).2 ≠ none
    · obtain ⟨i, hi, hi'⟩ := h
      rw [hwin s i hi hi']
      exact hb s hs _
    · push Not at h
      refine le_of_eq (congrArg _ ?_)
      change objectionOutcome D f (p s) = _
      rw [objectionOutcome_of_single (fun i hi => by rw [hq' s i hi]; exact h i hi) (hq s),
        hreport s hs]
      rcases ho : (σ k (t k)).2 with _ | ⟨n, c, y'⟩
      · have hy : y = f := by simp only [y, ho, Option.map_none, Option.getD_none]
        rw [hy, ite_self, objectionOutcome_of_none]
        intro i
        rcases eq_or_ne i k with rfl | hi
        · simp only [p, hs, ho]
        · exact h i hi
      · have hy : y = y' := by simp only [y, ho, Option.map_some, Option.getD_some]
        rw [hy]
        refine objectionOutcome_of_single (n := n) (a := c) h ?_
        simp only [p, hs, ho]
  have h₁ := utility_le_of_interim_le hD hle (hσ k (t k) m) t rfl
  rw [hwin t j hj hj'] at h₁
  exact (hb t rfl a).trans h₁

/-- **Sufficient conditions.** Let there be three or more players, and let all types be possible.
Each type of a player knows a best outcome, and no outcome is best for two players. Then the rules
`objectionMechanism` implement each incentive compatible and Bayesian monotonic goal.

Reference: Palfrey, *Implementation Theory*, in *Handbook of Game Theory* 3 (2002), Theorems 21
and 22. The source asks for a best outcome of each player that is strictly better for this player
than the best outcomes of the others. Our proof needs that no outcome is best for two players, but
the best outcome may depend on the own type. -/
theorem IsBayesianMonotonic.implements_objectionMechanism
    (h3 : 3 ≤ Fintype.card N) (hD : D.IsDiffuse)
    (hbest : ∀ i τ, ∃ b, ∀ t, t i = τ → ∀ a, D.utility t i a ≤ D.utility t i b)
    (hdiff : ∀ t i j, i ≠ j → ∀ a, ∃ b,
      D.utility t i a < D.utility t i b ∨ D.utility t j a < D.utility t j b)
    (hf : D.IsIncentiveCompatible f) (hmon : D.IsBayesianMonotonic {f}) :
    D.Implements (objectionMechanism D f) {f} := by
  classical
  intro x
  rw [Set.mem_singleton_iff]
  constructor
  · rintro rfl
    -- Honest reports without objections are an equilibrium.
    let σ (i : N) (τ : T i) : ObjectionMessage T A i := (τ, none)
    have hres : result (objectionMechanism D x) σ = x :=
      funext fun t => objectionOutcome_of_none (D := D) fun _ => rfl
    suffices key : ∀ i τ (m : ObjectionMessage T A i),
        D.interim (fun t => objectionOutcome D x (update (fun j => σ j (t j)) i m)) i τ ≤
          D.interim x i τ from
      ⟨σ, fun i τ m => (key i τ m).trans_eq (by rw [hres]), hres⟩
    intro i τ m
    have hrep (t : ∀ i, T i) :
        (fun j => (update (fun j => σ j (t j)) i m j).1) = update t i m.1 := by
      funext j
      rcases eq_or_ne j i with rfl | hj
      · rw [update_self, update_self]
      · rw [update_of_ne hj, update_of_ne hj]
    have hnone (t : ∀ i, T i) (j : N) (hj : j ≠ i) :
        (update (fun j => σ j (t j)) i m j).2 = none := by rw [update_of_ne hj]
    rcases hm : m.2 with _ | ⟨n, a, y⟩
    · refine (interim_congr fun t _ => ?_).trans_le (hf i τ m.1)
      refine (objectionOutcome_of_none fun j => ?_).trans (congrArg x (hrep t))
      rcases eq_or_ne j i with rfl | hj
      · rw [update_self, hm]
      · exact hnone t j hj
    · have hout (t : ∀ i, T i) := objectionOutcome_of_single (D := D) (f := x) (n := n) (a := a)
        (y := y) (hnone t) (by rw [update_self, hm])
      simp only [hrep] at hout
      by_cases hy : D.MayAsk x i y
      · refine (interim_congr fun t _ => ?_).trans_le (hy.2 τ)
        exact (hout t).trans ((ite_eq_left hy).trans (hy.1 t _))
      · exact (interim_congr fun t _ => (hout t).trans (ite_eq_right hy)).trans_le (hf i τ m.1)
  · rintro ⟨σ, hσ, rfl⟩
    funext t₀
    -- Nobody objects in an equilibrium.
    have hno (i : N) (τ : T i) : (σ i τ).2 = none := by
      by_contra hobj
      let t := update t₀ i τ
      have hobj' : (σ i (t i)).2 ≠ none := by rwa [show t i = τ from update_self ..]
      obtain ⟨j, hj, k, hk, hjk⟩ := (one_lt_card (s := univ.erase i)).1 (by
        rw [card_erase_of_mem (mem_univ i), card_univ]
        omega)
      obtain ⟨b, hb⟩ := hbest j (t j)
      obtain ⟨c, hc⟩ := hbest k (t k)
      obtain ⟨a, ha | ha⟩ := hdiff t j k hjk (result (objectionMechanism D f) σ t)
      · exact ha.not_ge (best_of_objection hD hσ t hb (ne_of_mem_erase hj).symm hobj' a)
      · exact ha.not_ge (best_of_objection hD hσ t hc (ne_of_mem_erase hk).symm hobj' a)
    let α (i : N) (τ : T i) : T i := (σ i τ).1
    have hres : result (objectionMechanism D f) σ = deceive α f :=
      funext fun t => objectionOutcome_of_none fun i => hno i _
    rw [hres]
    by_contra hne
    -- If the result is wrong, then some type would like to object.
    obtain ⟨i, τ, y, hy, hlt⟩ := hmon f rfl α fun h => hne (congrFun h t₀)
    obtain ⟨a⟩ : Nonempty A := ⟨f t₀⟩
    let σ' (i : N) (τ : T i) : ObjectionMessage T A i := σ i τ
    let m : ObjectionMessage T A i := (α i τ, some (0, a, y))
    have hout (t : ∀ i, T i) (ht : t i = τ) :
        objectionOutcome D f (update (fun j => σ' j (t j)) i m) = deceive α y t := by
      have h₁ : ∀ j ≠ i, (update (fun j => σ' j (t j)) i m j).2 = none := fun j hj => by
        rw [update_of_ne hj]
        exact hno j _
      have h₂ : (update (fun j => σ' j (t j)) i m i).2 = some (0, a, y) := by rw [update_self]
      refine (objectionOutcome_of_single h₁ h₂).trans ((ite_eq_left hy).trans ?_)
      refine congrArg y (funext fun j => ?_)
      rcases eq_or_ne j i with rfl | hj
      · rw [update_self, ht]
      · rw [update_of_ne hj]
    have h₁ := hσ i τ m
    rw [hres] at h₁
    exact h₁.not_gt (hlt.trans_eq (interim_congr fun t ht => (hout t ht).symm))

end Rules

universe uN uA uT in
/-- **Which goals can be implemented.** Let there be three or more players, and let all types be
possible. Each type of a player knows a best outcome, and no outcome is best for two players. Then
some rules implement the goal `f` if and only if it is incentive compatible and Bayesian monotonic.

Reference: Palfrey, *Implementation Theory*, in *Handbook of Game Theory* 3 (2002), Theorems 21
and 22. See `IsBayesianMonotonic.implements_objectionMechanism` for the assumptions. -/
theorem exists_implements_iff {N : Type uN} {A : Type uA} {T : N → Type uT} [Fintype N]
    [DecidableEq N] [∀ i, Fintype (T i)] [∀ i, DecidableEq (T i)] {D : BayesianDomain N T A}
    {f : (∀ i, T i) → A} (h3 : 3 ≤ Fintype.card N) (hD : D.IsDiffuse)
    (hbest : ∀ i τ, ∃ b, ∀ t, t i = τ → ∀ a, D.utility t i a ≤ D.utility t i b)
    (hdiff : ∀ t i j, i ≠ j → ∀ a, ∃ b,
      D.utility t i a < D.utility t i b ∨ D.utility t j a < D.utility t j b) :
    (∃ M : Mechanism.{uN, uA, max uN uA uT} N A, D.Implements M {f}) ↔
      D.IsIncentiveCompatible f ∧ D.IsBayesianMonotonic {f} := by
  have : Nonempty N := Fintype.card_pos_iff.1 (by omega)
  exact ⟨fun ⟨_, h⟩ => ⟨h.isIncentiveCompatible rfl, h.isBayesianMonotonic⟩,
    fun h => ⟨objectionMechanism D f,
      h.2.implements_objectionMechanism h3 hD hbest hdiff h.1⟩⟩

end BayesianDomain

end

end GameTheoryLib
