module

public import GameTheoryLib.Information.Communication.RoundProtocol

import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Basic
import Mathlib.Tactic.Push

/-!
# Agreement when fewer than a third of the players lie

There are `n` players, and at most `t` of them are bad. If `3 * t < n`, then the good players can
agree in `t + 1` rounds. The protocol of Lamport, Shostak and Pease has two parts.

- First, all players tell each other everything that they know: "player 5 says that player 3 says
  that the own input is 1". After `t + 1` rounds, each player knows many such reports.
- Then each player corrects the reports. A report is replaced by what most players say about it, and
  this starts with the longest reports.

Together with the file `RoundProtocol`, agreement is possible if and only if fewer than a third of
the players are bad.
-/

namespace GameTheoryLib

public section

universe u

variable {N V : Type u}

/-! ### Majorities -/

open scoped Classical in
/-- The value of `f` for more than half of the players in `S`. If there is no such value, then this
is `d`. -/
@[expose]
noncomputable def majorityValue (d : V) (S : Finset N) (f : N → V) : V :=
  if h : ∃ a, S.card < 2 * (S.filter fun i => f i = a).card then h.choose else d

theorem majorityValue_congr {d : V} {S : Finset N} {f g : N → V} (h : ∀ i ∈ S, f i = g i) :
    majorityValue d S f = majorityValue d S g := by
  classical
  have : (fun a => S.card < 2 * (S.filter fun i => f i = a).card) =
      fun a => S.card < 2 * (S.filter fun i => g i = a).card := by
    funext a
    rw [Finset.filter_congr fun i hi => by rw [h i hi]]
  simp only [majorityValue, this]

/-- If more than half of the players in `S` say `a`, then this is the majority. -/
theorem majorityValue_eq [DecidableEq V] {d a : V} {S : Finset N} {f : N → V}
    (h : S.card < 2 * (S.filter fun i => f i = a).card) : majorityValue d S f = a := by
  classical
  unfold majorityValue
  split_ifs with hex
  · by_contra hne
    have h1 : S.card < 2 * (S.filter fun i => f i = hex.choose).card := by
      convert hex.choose_spec
    have h2 : (S.filter fun i => f i = hex.choose).card + (S.filter fun i => f i = a).card ≤
        S.card := by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.2 fun i _ hi hi' =>
        hne (hi.symm.trans hi'))]
      exact Finset.card_le_card
        (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
    have h3 : S.card < 2 * (S.filter fun i => f i = a).card := by convert h
    omega
  · exact absurd ⟨a, by convert h⟩ hex

/-! ### The protocol -/

variable [Fintype N]

open scoped Classical in
/-- Correct the report about `σ` with the help of `m` longer levels of reports. The list `j :: σ`
stands for what player `j` says about `σ`.

Reference: Linial, *Game-Theoretic Aspects of Computing*, in *Handbook of Game Theory* 2 (1994),
§2.1. -/
@[expose]
noncomputable def correctedReport (d : V) (s : List N → V) : ℕ → List N → V
  | 0, σ => s σ
  | m + 1, σ => majorityValue d {j | j ∉ σ} fun j => correctedReport d s m (j :: σ)

/-- The protocol of Lamport, Shostak and Pease with `t + 1` rounds. The state contains the number of
rounds until now and all reports. The report about the empty list is the own input. In each round,
the players send all their reports, and each player stores the reports that are one step longer. If
there is no majority, then the players use the value `d`.

Reference: Linial, *Game-Theoretic Aspects of Computing*, in *Handbook of Game Theory* 2 (1994),
§2.1. -/
@[expose]
noncomputable def reportProtocol (N : Type u) [Fintype N] (d : V) (t : ℕ) :
    RoundProtocol.{u, u, u} N V where
  State := ULift ℕ × (List N → V)
  Message := List N → V
  init _ a := (⟨0⟩, fun _ => a)
  send _ s _ := s.2
  step _ s m := (⟨s.1.down + 1⟩, fun
    | [] => s.2 []
    | j :: σ => if σ.length = s.1.down then m j σ else s.2 (j :: σ))
  rounds := t + 1
  decide _ s := correctedReport d s.2 (t + 1) []

section

variable {d : V} {t : ℕ} {F : Finset N} {x : N → V}
  {b : ℕ → N → N → (reportProtocol N d t).Message}

/-- The reports that player `i` knows after `r` rounds. -/
private noncomputable def reports (d : V) (t : ℕ) (F : Finset N) (x : N → V)
    (b : ℕ → N → N → (reportProtocol N d t).Message) (r : ℕ) (i : N) : List N → V :=
  ((reportProtocol N d t).run F x b r i).2

private theorem run_fst (r : ℕ) (i : N) :
    ((reportProtocol N d t).run F x b r i).1.down = r := by
  classical
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [RoundProtocol.run_succ_eq_step]
    exact congrArg (· + 1) ih

private theorem reports_nil (r : ℕ) (i : N) : reports d t F x b r i [] = x i := by
  classical
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [reports, RoundProtocol.run_succ_eq_step]
    exact ih

private theorem reports_cons_of_ne {r : ℕ} (i j : N) {σ : List N} (h : σ.length ≠ r) :
    reports d t F x b (r + 1) i (j :: σ) = reports d t F x b r i (j :: σ) := by
  classical
  rw [reports, RoundProtocol.run_succ_eq_step]
  exact ite_eq_right (by rwa [run_fst])

private theorem reports_cons_self (i : N) {j : N} (hj : j ∉ F) (σ : List N) :
    reports d t F x b (σ.length + 1) i (j :: σ) = reports d t F x b σ.length j σ := by
  classical
  rw [reports, RoundProtocol.run_succ_eq_step]
  refine (ite_eq_left (by rw [run_fst])).trans ?_
  exact congrFun (ite_eq_right hj) σ

/-- A report does not change later. -/
private theorem reports_eq (r : ℕ) (i : N) (σ : List N) (h : σ.length ≤ r) :
    reports d t F x b r i σ = reports d t F x b σ.length i σ := by
  classical
  induction r with
  | zero => rw [Nat.le_zero.1 h]
  | succ r ih =>
    rcases h.lt_or_eq with h | h
    · cases σ with
      | nil => rw [reports_nil, reports_nil]
      | cons j σ =>
        rw [List.length_cons] at h
        rw [reports_cons_of_ne i j (by omega), ih (by rw [List.length_cons]; omega)]
    · rw [h]

/-- The other players know correctly what a good player says. -/
private theorem reports_cons_of_notMem {r : ℕ} (i : N) {j : N} (hj : j ∉ F) {σ : List N}
    (h : σ.length < r) : reports d t F x b r i (j :: σ) = reports d t F x b r j σ := by
  classical
  rw [reports_eq r i (j :: σ) h, List.length_cons, reports_cons_self i hj,
    reports_eq r j σ h.le]

/-- Most players outside of a short list are good. -/
private theorem card_lt_two_mul [DecidableEq N] (hN : 3 * t < Fintype.card N) (hF : F.card ≤ t)
    {σ : List N} (hσ : σ.length ≤ t) {p : N → Prop} [DecidablePred p] (hp : ∀ j ∉ F, j ∉ σ → p j) :
    ({j | j ∉ σ} : Finset N).card < 2 * (({j | j ∉ σ} : Finset N).filter p).card := by
  have h1 : Fintype.card N ≤ σ.toFinset.card + ({j | j ∉ σ} : Finset N).card := by
    rw [← Finset.card_univ]
    refine (Finset.card_le_card fun j _ => ?_).trans (Finset.card_union_le _ _)
    by_cases hj : j ∈ σ <;> simp [hj]
  have h2 := σ.toFinset_card_le
  have h3 : ({j | j ∉ σ} : Finset N).card ≤
      F.card + (({j | j ∉ σ} : Finset N).filter p).card := by
    refine (Finset.card_le_card fun j hj => ?_).trans (Finset.card_union_le _ _)
    by_cases hjF : j ∈ F
    · exact Finset.mem_union_left _ hjF
    · exact Finset.mem_union_right _ (Finset.mem_filter.2
        ⟨hj, hp j hjF (Finset.mem_filter.1 hj).2⟩)
  omega

/-- A good player corrects the report of another good player to the right value. -/
private theorem correctedReport_cons (hN : 3 * t < Fintype.card N) (hF : F.card ≤ t) (i : N)
    {j : N} (hj : j ∉ F) (m : ℕ) (σ : List N) (h : σ.length + 1 + m = t + 1) :
    correctedReport d (reports d t F x b (t + 1) i) m (j :: σ) =
      reports d t F x b (t + 1) j σ := by
  classical
  induction m generalizing j σ with
  | zero => exact reports_cons_of_notMem i hj (by omega)
  | succ m ih =>
    rw [correctedReport]
    refine majorityValue_eq ?_
    have := card_lt_two_mul (σ := j :: σ) (p := fun k =>
      correctedReport d (reports d t F x b (t + 1) i) m (k :: j :: σ) =
        reports d t F x b (t + 1) j σ) hN hF (by rw [List.length_cons]; omega) fun k hk _ => by
      rw [ih hk (j :: σ) (by rw [List.length_cons]; omega)]
      exact reports_cons_of_notMem k hj (by omega)
    convert this

/-- Two good players correct a report in the same way if there are not enough bad players left for a
longer report from bad players only. -/
private theorem correctedReport_eq (hN : 3 * t < Fintype.card N) (hF : F.card ≤ t) [DecidableEq N]
    (i i' : N) (m : ℕ) (σ : List N) (h : σ.length + m = t + 1)
    (hσ : (F.filter fun j => j ∉ σ).card < m) :
    correctedReport d (reports d t F x b (t + 1) i) m σ =
      correctedReport d (reports d t F x b (t + 1) i') m σ := by
  induction m generalizing σ with
  | zero => omega
  | succ m ih =>
    rw [correctedReport, correctedReport]
    refine majorityValue_congr fun j hj => ?_
    have hjσ : j ∉ σ := by simpa using hj
    by_cases hjF : j ∈ F
    · refine ih (j :: σ) (by rw [List.length_cons]; omega)
        (lt_of_lt_of_le ?_ (Nat.lt_succ_iff.1 hσ))
      refine Finset.card_lt_card (Finset.ssubset_iff_of_subset (fun k hk => ?_) |>.2 ⟨j, ?_, ?_⟩)
      · obtain ⟨hk, hk'⟩ := Finset.mem_filter.1 hk
        exact Finset.mem_filter.2 ⟨hk, fun h => hk' (List.mem_cons_of_mem _ h)⟩
      · exact Finset.mem_filter.2 ⟨hjF, hjσ⟩
      · simp
    · rw [correctedReport_cons hN hF i hjF m σ (by omega),
        correctedReport_cons hN hF i' hjF m σ (by omega)]

end

/-- **Fewer than a third of the players can be bad.** If `3 * t < n`, then the protocol of Lamport,
Shostak and Pease reaches agreement against `t` bad players. It has `t + 1` rounds.

Reference: Linial, *Game-Theoretic Aspects of Computing*, in *Handbook of Game Theory* 2 (1994),
Theorem 2.1 (i) and (ii) (Pease, Shostak and Lamport). -/
theorem reachesAgreement_reportProtocol {t : ℕ} (hN : 3 * t < Fintype.card N) (d : V) :
    (reportProtocol N d t).ReachesAgreement t := by
  classical
  refine fun F x b hF => ⟨fun i _ j _ => ?_, fun a hx i _ => ?_⟩
  · exact correctedReport_eq hN hF i j (t + 1) [] (by simp)
      ((Finset.card_filter_le _ _).trans_lt (Nat.lt_succ_of_le hF))
  · change correctedReport d (reports d t F x b (t + 1) i) (t + 1) [] = a
    rw [correctedReport]
    refine majorityValue_eq ?_
    have := card_lt_two_mul (σ := []) (p := fun j =>
      correctedReport d (reports d t F x b (t + 1) i) t [j] = a) hN hF (Nat.zero_le _)
      fun j hj _ => by
        rw [correctedReport_cons hN hF i hj t [] (by simp; omega), reports_nil, hx]
    convert this

/-- **When can the players agree?** Let there be at least two players and two values. Then there is
a protocol that reaches agreement against `t` bad players if and only if fewer than a third of the
players are bad.

Reference: Linial, *Game-Theoretic Aspects of Computing*, in *Handbook of Game Theory* 2 (1994),
Theorem 2.1 (i) (Pease, Shostak and Lamport). -/
theorem exists_reachesAgreement_iff [Nontrivial V] (hN : 2 ≤ Fintype.card N) (t : ℕ) :
    (∃ P : RoundProtocol.{u, u, u} N V, P.ReachesAgreement t) ↔ 3 * t < Fintype.card N := by
  constructor
  · rintro ⟨P, hP⟩
    by_contra! h
    exact P.not_reachesAgreement hN h hP
  · intro h
    obtain ⟨d, -, -⟩ := exists_pair_ne V
    exact ⟨_, reachesAgreement_reportProtocol h d⟩

end

end GameTheoryLib
