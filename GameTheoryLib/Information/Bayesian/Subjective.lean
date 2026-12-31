module

public import GameTheoryLib.Information.Bayesian.Defs
public import GameTheoryLib.Information.Knowledge.Consistency

import GameTheoryLib.Information.Bayesian.Existence
import Mathlib.Tactic.Linarith

/-!
# Bayesian games without a common prior

In each state of the world, every player has a type. The type determines the belief about the state
and the available actions. The beliefs of different players need not come from a common prior. In a
Bayesian equilibrium, no type gains from another action, given their own belief.

Equilibria do not change if each player starts from a prior of their own that explains their
beliefs. They also do not change if the beliefs are replaced by a common prior and the payoffs are
rescaled. So the existence of equilibria follows from the case with a common prior.

Beliefs have finite support, but sets of states, types and actions can be infinite.
-/

namespace GameTheoryLib

public section

open Convexity Function MathlibExtras StrategicGame

/-- A game with incomplete information in which the beliefs of the types are given directly: `N` are
the players, `Y` are the states of the world, and `T i` are the types of player `i`.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed., 2020), Definition 10.37. -/
structure SubjectiveGame (N Y : Type*) (T : N → Type*) where
  /-- The type of a player in a state. -/
  type : ∀ i, Y → T i
  /-- The belief of a type about the state. -/
  belief : ∀ i, T i → StdSimplex ℝ Y
  /-- Players know their type. -/
  type_eq : ∀ i τ ω, (belief i τ).weights ω ≠ 0 → type i ω = τ
  /-- The actions of a type. -/
  action : (i : N) → T i → Type*
  /-- The payoffs in a state. -/
  payoff : (ω : Y) → (∀ i, action i (type i ω)) → N → ℝ

namespace SubjectiveGame

variable {N Y : Type*} {T : N → Type*} (G : SubjectiveGame N Y T)

/-- The beliefs of the players in each state. -/
@[expose]
def beliefSpace : BeliefSpace N Y where
  belief i ω := G.belief i (G.type i ω)
  coherent i ω ω' h := by rw [G.type_eq i _ ω' h]

/-- The game that is played in the state `ω`. -/
@[expose]
def stateGame (ω : Y) : StrategicGame N ℝ where
  strategy i := G.action i (G.type i ω)
  payoff := G.payoff ω

/-- One mixture for every type of every player.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed., 2020), Definition 10.38. -/
abbrev Profile := ∀ i (τ : T i), MixedStrategy (G.action i τ)

open Classical in
/-- The same game with the common prior `P` on the states. The payoffs are multiplied by the ratio
of the old and the new probabilities. If the types of the players do not determine the state, then
this is averaged over the states with these types. -/
@[expose]
noncomputable def rescaled (P : StdSimplex ℝ Y) : BayesianGame N T where
  action := G.action
  prior := P.map fun ω i => G.type i ω
  payoff t a i := (P.iConvexComb fun ω => if h : (fun j => G.type j ω) = t then
      (G.belief i (t i)).weights ω / P.weights ω *
        G.payoff ω (fun j => cast (congrArg (G.action j) (congrFun h j).symm) (a j)) i else 0) /
    eventWeight P {ω | (fun j => G.type j ω) = t}

private theorem eventWeight_pos {P : StdSimplex ℝ Y} {s : Set Y} {ω : Y} (hs : ω ∈ s)
    (h : P.weights ω ≠ 0) : 0 < eventWeight P s := by
  classical
  rw [eventWeight, iConvexComb_indicator]
  refine Finset.sum_pos (fun x hx => ?_)
    ⟨ω, Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr h, hs⟩⟩
  rw [mul_one]
  exact (P.weights_nonneg x).lt_of_ne' (Finsupp.mem_support_iff.mp (Finset.mem_filter.mp hx).1)

/-- Every type has a state. -/
theorem exists_type_eq (i : N) (τ : T i) : ∃ ω, G.type i ω = τ := by
  obtain ⟨ω, h⟩ := (G.belief i τ).support_weights_nonempty
  exact ⟨ω, G.type_eq i τ ω (Finsupp.mem_support_iff.mp h)⟩

/-- In the rescaled game, all types have a positive probability. -/
theorem typeWeight_rescaled_pos {P : StdSimplex ℝ Y} (hP : ∀ ω, P.weights ω ≠ 0) (i : N) (τ : T i) :
    0 < (G.rescaled P).typeWeight i τ := by
  obtain ⟨ω, hω⟩ := G.exists_type_eq i τ
  have h : (G.rescaled P).typeWeight i τ = eventWeight P {ω | G.type i ω = τ} := by
    change (P.map fun ω i => G.type i ω).iConvexComb _ = _
    rw [iConvexComb_map]
    rfl
  rw [h]
  exact eventWeight_pos hω (hP ω)

variable [Fintype N] [DecidableEq N]

/-- The expected payoff of player `i` in the state `ω`. -/
@[expose]
noncomputable def statePayoff (σ : G.Profile) (i : N) (ω : Y) : ℝ :=
  (G.stateGame ω).expectedPayoff (fun j => σ j (G.type j ω)) i

/-- The payoff that a type expects.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed., 2020), (10.38). -/
@[expose]
noncomputable def interimPayoff (σ : G.Profile) (i : N) (τ : T i) : ℝ :=
  (G.belief i τ).iConvexComb (G.statePayoff σ i)

/-- Player `i` changes their mixture for the type `τ` only. -/
@[expose]
noncomputable def deviateAt [∀ i, DecidableEq (T i)] (σ : G.Profile) (i : N) (τ : T i)
    (p : MixedStrategy (G.action i τ)) : G.Profile :=
  update σ i (update (σ i) τ p)

/-- No type gains from another action, given their belief.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed., 2020), Definition 10.39 and Theorem
10.40. -/
@[expose]
def IsBayesianEquilibrium [∀ i, DecidableEq (T i)] (σ : G.Profile) : Prop :=
  ∀ i τ (a : G.action i τ),
    G.interimPayoff (G.deviateAt σ i τ (.single a)) i τ ≤ G.interimPayoff σ i τ

/-- A type only cares about their own mixture and the mixtures of the other players. -/
private theorem interimPayoff_congr {σ σ' : G.Profile} {i : N} {τ : T i} (h : σ i τ = σ' i τ)
    (h' : ∀ j ≠ i, σ j = σ' j) : G.interimPayoff σ i τ = G.interimPayoff σ' i τ := by
  refine iConvexComb_congr fun ω hω => ?_
  have hτ := G.type_eq i τ ω hω
  subst hτ
  refine congrArg (fun μ => (G.stateGame ω).expectedPayoff μ i) (funext fun j => ?_)
  by_cases hj : j = i
  · subst hj
    exact h
  · exact congrFun (h' j hj) _

section Rescaling

variable (P : StdSimplex ℝ Y)

open Classical in
private theorem statePayoff_rescaled (σ : G.Profile) (i : N) (t : ∀ i, T i) :
    (G.rescaled P).statePayoff σ i t =
      (P.iConvexComb fun ω => if (fun j => G.type j ω) = t then
        (G.belief i (t i)).weights ω / P.weights ω * G.statePayoff σ i ω else 0) /
          eventWeight P {ω | (fun j => G.type j ω) = t} := by
  refine (iConvexComb_independentProduct (fun j => σ j (t j)) _).symm.trans ?_
  simp only [BayesianGame.stateGame, rescaled, div_eq_inv_mul, iConvexComb_const_mul]
  refine congrArg _ ((iConvexComb_comm _ _ _).trans (iConvexComb_congr fun ω _ => ?_))
  by_cases h : (fun j => G.type j ω) = t
  · subst h
    simp only [dite_true, ite_true, iConvexComb_const_mul, cast_eq]
    exact congrArg _ (iConvexComb_independentProduct _ _)
  · simp [h]

variable {P}

/-- In the rescaled game, the payoff that a type expects is multiplied by a constant. -/
theorem typeWeight_mul_interimPayoff_rescaled (hP : ∀ ω, P.weights ω ≠ 0) (σ : G.Profile) (i : N)
    (τ : T i) : (G.rescaled P).typeWeight i τ * (G.rescaled P).interimPayoff σ i τ =
      G.interimPayoff σ i τ := by
  classical
  let : Fintype Y := ⟨P.weights.support, fun ω => Finsupp.mem_support_iff.mpr (hP ω)⟩
  have hc := (G.typeWeight_rescaled_pos hP i τ).ne'
  refine (mul_div_cancel₀ _ hc).trans ?_
  change (P.map fun ω i => G.type i ω).iConvexComb _ = _
  rw [iConvexComb_map]
  -- Exchange the two averages over the states.
  have h (ω : Y) : ({t | t i = τ} : Set (∀ i, T i)).indicator ((G.rescaled P).statePayoff σ i)
      (fun j => G.type j ω) = P.iConvexComb fun ω' =>
        (G.belief i τ).weights ω' / P.weights ω' * G.statePayoff σ i ω' *
          (({ω | (fun j => G.type j ω) = fun j => G.type j ω'} : Set Y).indicator 1 ω /
            eventWeight P {ω | (fun j => G.type j ω) = fun j => G.type j ω'}) := by
    by_cases hω : G.type i ω = τ
    · rw [Set.indicator_of_mem (show _ ∈ {t : ∀ i, T i | t i = τ} from hω), statePayoff_rescaled,
        div_eq_inv_mul, ← iConvexComb_const_mul]
      refine iConvexComb_congr fun ω' _ => ?_
      by_cases h' : (fun j => G.type j ω') = fun j => G.type j ω
      · simp [h', hω, div_eq_mul_inv, mul_comm]
      · simp [h', Ne.symm h']
    · rw [Set.indicator_of_notMem (show _ ∉ {t : ∀ i, T i | t i = τ} from hω)]
      refine ((iConvexComb_congr fun ω' _ => ?_).trans (iConvexComb_const P (0 : ℝ))).symm
      by_cases h' : (fun j => G.type j ω) = fun j => G.type j ω'
      · have h₀ : (G.belief i τ).weights ω' = 0 := by_contra fun hne =>
          hω ((congrFun h' i).trans (G.type_eq i τ ω' hne))
        simp [h₀]
      · simp [h']
  simp only [h]
  rw [iConvexComb_comm]
  simp only [iConvexComb_const_mul, div_eq_inv_mul _ (eventWeight P _)]
  have h₁ (ω' : Y) : (eventWeight P {ω | (fun j => G.type j ω) = fun j => G.type j ω'})⁻¹ *
      P.iConvexComb (({ω | (fun j => G.type j ω) = fun j => G.type j ω'} : Set Y).indicator 1) =
        1 := inv_mul_cancel₀ (eventWeight_pos
          (s := {ω | (fun j => G.type j ω) = fun j => G.type j ω'}) rfl (hP ω')).ne'
  simp only [h₁, mul_one]
  rw [interimPayoff, iConvexComb_eq_univ_sum, iConvexComb_eq_univ_sum]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [← mul_assoc, mul_div_cancel₀ _ (hP ω)]

variable [∀ i, DecidableEq (T i)]

/-- **A common prior is no restriction if the payoffs can be rescaled.** The rescaled game has the
same Bayesian equilibria.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed., 2020), Section 10.5, for the game
without a common prior. The rescaling is not in this source. -/
theorem isBayesianEquilibrium_rescaled_iff (hP : ∀ ω, P.weights ω ≠ 0) {σ : G.Profile} :
    (G.rescaled P).IsBayesianEquilibrium σ ↔ G.IsBayesianEquilibrium σ := by
  refine forall_congr' fun i => forall_congr' fun τ => forall_congr' fun a => ?_
  rw [← mul_le_mul_iff_right₀ (G.typeWeight_rescaled_pos hP i τ),
    typeWeight_mul_interimPayoff_rescaled G hP σ i τ]
  exact iff_of_eq (congrArg (· ≤ _)
    (typeWeight_mul_interimPayoff_rescaled G hP (G.deviateAt σ i τ (.single a)) i τ))

end Rescaling

variable [∀ i, DecidableEq (T i)]

/-- The payoff that a type expects is linear in their own mixture. -/
theorem interimPayoff_deviateAt (σ : G.Profile) (i : N) (τ : T i)
    (p : MixedStrategy (G.action i τ)) : G.interimPayoff (G.deviateAt σ i τ p) i τ =
      p.iConvexComb fun a => G.interimPayoff (G.deviateAt σ i τ (.single a)) i τ := by
  simp only [interimPayoff]
  rw [iConvexComb_comm]
  refine iConvexComb_congr fun ω hω => ?_
  have hτ := G.type_eq i τ ω hω
  subst hτ
  have h (q : MixedStrategy (G.action i (G.type i ω))) :
      (fun j => G.deviateAt σ i (G.type i ω) q j (G.type j ω)) =
        deviate (G := (G.stateGame ω).mixedExtension) (fun j => σ j (G.type j ω)) i q := by
    funext j
    rcases eq_or_ne j i with rfl | hj
    · refine Eq.trans ?_ (deviate_self (G := (G.stateGame ω).mixedExtension) _ j q).symm
      simp [deviateAt]
    · refine Eq.trans ?_ (deviate_of_ne (G := (G.stateGame ω).mixedExtension) _ q hj).symm
      simp [deviateAt, hj]
  simp only [statePayoff, h]
  exact (G.stateGame ω).expectedPayoff_update _ i p

variable {G}

/-- In a Bayesian equilibrium, no type gains from another mixture.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed., 2020), Theorem 10.40. -/
theorem IsBayesianEquilibrium.interimPayoff_le {σ : G.Profile} (h : G.IsBayesianEquilibrium σ)
    (i : N) (τ : T i) (p : MixedStrategy (G.action i τ)) :
    G.interimPayoff (G.deviateAt σ i τ p) i τ ≤ G.interimPayoff σ i τ := by
  rw [interimPayoff_deviateAt]
  exact (iConvexComb_mono fun a _ => h i τ a).trans_eq (iConvexComb_const p _)

variable (G)

/-- **Every finite game with incomplete information has a Bayesian equilibrium**, also without a
common prior.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed., 2020), Theorem 10.42. -/
theorem exists_isBayesianEquilibrium [Finite Y] [∀ i τ, Finite (G.action i τ)]
    [∀ i τ, Nonempty (G.action i τ)] : ∃ σ, G.IsBayesianEquilibrium σ := by
  rcases isEmpty_or_nonempty Y with hY | hY
  · have (i : N) : IsEmpty (T i) := ⟨fun τ => (G.exists_type_eq i τ).elim fun ω _ => hY.elim ω⟩
    exact ⟨fun i τ => (this i).elim τ, fun i τ => (this i).elim τ⟩
  let := Fintype.ofFinite Y
  have hfin (i : N) : Finite (T i) := .of_surjective (G.type i) (G.exists_type_eq i)
  obtain ⟨P, hP⟩ : ∃ P : StdSimplex ℝ Y, ∀ ω, P.weights ω ≠ 0 := by
    have hc : (Fintype.card Y : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    refine ⟨⟨Finsupp.equivFunOnFinite.symm fun _ => (Fintype.card Y : ℝ)⁻¹,
      fun _ => by simp, ?_⟩, fun ω => inv_ne_zero hc⟩
    rw [Finsupp.sum_fintype _ _ fun _ => rfl]
    simp [hc]
  have : ∀ i τ, Finite ((G.rescaled P).action i τ) := ‹∀ i τ, Finite (G.action i τ)›
  have : ∀ i τ, Nonempty ((G.rescaled P).action i τ) := ‹∀ i τ, Nonempty (G.action i τ)›
  obtain ⟨σ, hσ⟩ := (G.rescaled P).exists_isBayesianEquilibrium
  exact ⟨σ, (G.isBayesianEquilibrium_rescaled_iff hP).mp hσ⟩

section ExAnte

variable (p : N → StdSimplex ℝ Y)

/-- The payoff that player `i` expects before they learn their type, if their own prior is `p i`.
Only the probabilities of the types of player `i` matter. -/
@[expose]
noncomputable def exAntePayoff (σ : G.Profile) (i : N) : ℝ :=
  (p i).iConvexComb fun ω => G.interimPayoff σ i (G.type i ω)

/-- The game before the players learn their types, in which every player has a prior of their
own. -/
@[expose]
noncomputable def exAnteGame : StrategicGame N ℝ where
  strategy i := ∀ τ : T i, MixedStrategy (G.action i τ)
  payoff := G.exAntePayoff p

omit [∀ i, DecidableEq (T i)] in
/-- With a common prior, the players average the payoffs of the states.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed., 2020), Definition 10.49, for the
prior. -/
theorem exAntePayoff_of_isConsistent {q : StdSimplex ℝ Y} (hq : G.beliefSpace.IsConsistent q)
    (σ : G.Profile) (i : N) :
    G.exAntePayoff (fun _ => q) σ i = q.iConvexComb (G.statePayoff σ i) := by
  conv_rhs => rw [← hq i]
  exact iConvexComb_assoc q (G.beliefSpace.belief i) (G.statePayoff σ i)

variable {p} in
/-- **Bayesian equilibria are the Nash equilibria of the game before the players learn their
types.** The players may start from different priors. They only have to give a positive probability
to each of their own types.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed., 2020), Exercise 10.53, for uniform
weights. -/
theorem isNashEquilibrium_exAnteGame_iff
    (hp : ∀ i τ, ∃ ω, G.type i ω = τ ∧ (p i).weights ω ≠ 0) {σ : G.Profile} :
    (G.exAnteGame p).IsNashEquilibrium σ ↔ G.IsBayesianEquilibrium σ := by
  refine ⟨fun h i τ a => ?_, fun h i (s : ∀ τ, MixedStrategy (G.action i τ)) => ?_⟩
  · by_contra! hlt
    have hle : G.exAntePayoff p (G.deviateAt σ i τ (.single a)) i ≤ G.exAntePayoff p σ i :=
      h i (update (σ i) τ (.single a))
    refine hle.not_gt ?_
    have hstep (ω : Y) (hω : G.type i ω ≠ τ) :
        G.interimPayoff σ i (G.type i ω) =
          G.interimPayoff (G.deviateAt σ i τ (.single a)) i (G.type i ω) :=
      G.interimPayoff_congr (by simp [deviateAt, hω]) fun j hj => by simp [deviateAt, hj]
    obtain ⟨ω, hω, hpos⟩ := hp i τ
    rw [exAntePayoff, exAntePayoff, iConvexComb_eq_sum, iConvexComb_eq_sum]
    refine Finset.sum_lt_sum (fun ω' _ => ?_) ⟨ω, Finsupp.mem_support_iff.mpr hpos, ?_⟩
    · refine mul_le_mul_of_nonneg_left ?_ ((p i).weights_nonneg ω')
      by_cases hω' : G.type i ω' = τ
      · subst hω'
        exact hlt.le
      · exact (hstep ω' hω').le
    · refine mul_lt_mul_of_pos_left ?_ (((p i).weights_nonneg ω).lt_of_ne' hpos)
      subst hω
      exact hlt
  · refine iConvexComb_mono fun ω _ => ?_
    refine (G.interimPayoff_congr ?_ fun j hj => ?_).trans_le
      (h.interimPayoff_le i (G.type i ω) (s (G.type i ω)))
    · exact (congrFun (update_self ..) _).trans (by simp [deviateAt])
    · exact (update_of_ne hj ..).trans (update_of_ne hj ..).symm

end ExAnte

end SubjectiveGame

end

end GameTheoryLib
