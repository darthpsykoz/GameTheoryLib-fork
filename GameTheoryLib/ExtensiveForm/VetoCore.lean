module

public import GameTheoryLib.ExtensiveForm.VetoVoting
public import GameTheoryLib.NormalForm.VetoPower
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Set.Card

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Sigma
import Mathlib.Dynamics.PeriodicPts.Lemmas

/-!
# The veto core

The voters strike out one option after another, and they can work together. A strong equilibrium is
a plan from which no group of voters can change so that all its members gain.

- The outcomes of the strong equilibria form the veto core. It is never empty. It only depends on
  the number of turns of each voter, not on the order of the turns.
- An option is in the veto core if and only if the voters can share the work of striking out all
  other options. Each voter then only strikes out options that are worse for this voter.
- An option is in the veto core if and only if it wins for sincere voters in some order. The same
  holds for voters who look ahead.
-/

namespace GameTheoryLib

public section

universe u v w x

variable {N : Type u} {A : Type v} {U : Type x} [DecidableEq A]

/-! ### Strong equilibria -/

namespace SequentialRules

/-- The plans `p` and `q` are only different in the answers of the players in `T`. -/
@[expose]
def IsGroupDeviation (T : Set N) : (t : SequentialRules.{u, v, w} N A) → t.Plan → t.Plan → Prop
  | .result _, _, _ => True
  | .ask j _ next, p, q => (j ∈ T ∨ q.1 = p.1) ∧ ∀ m, (next m).IsGroupDeviation T (p.2 m) (q.2 m)

omit [DecidableEq A] in
theorem isGroupDeviation_singleton_iff (i : N) (t : SequentialRules.{u, v, w} N A)
    (p q : t.Plan) : t.IsGroupDeviation {i} p q ↔ t.IsDeviation i p q := by
  induction t with
  | result => rfl
  | ask j M next ih =>
    simp only [IsGroupDeviation, IsDeviation, Set.mem_singleton_iff, ih]

/-- No group of players can change its answers so that all its members gain.

Reference: Moulin, *Social Choice*, in *Handbook of Game Theory* 2 (1994), Definition 5. -/
@[expose]
def IsStrongEquilibrium [LE U] (u : N → A → U) (t : SequentialRules.{u, v, w} N A) (p : t.Plan) :
    Prop := ∀ T : Set N, T.Nonempty → ∀ q, t.IsGroupDeviation T p q →
      ∃ i ∈ T, u i (t.outcome q) ≤ u i (t.outcome p)

omit [DecidableEq A] in
theorem isGroupDeviation_self {T : Set N} (t : SequentialRules.{u, v, w} N A) (p : t.Plan) :
    t.IsGroupDeviation T p p := by
  induction t with
  | result => trivial
  | ask j M next ih => exact ⟨Or.inr rfl, fun m => ih m (p.2 m)⟩

omit [DecidableEq A] in
/-- A strong equilibrium is a Nash equilibrium. -/
theorem IsStrongEquilibrium.isNashEquilibrium [LE U] {u : N → A → U}
    {t : SequentialRules.{u, v, w} N A} {p : t.Plan} (h : t.IsStrongEquilibrium u p) :
    t.IsNashEquilibrium u p := fun i q hq => by
  obtain ⟨j, hj, hle⟩ := h {i} (Set.singleton_nonempty i) q
    ((isGroupDeviation_singleton_iff i t p q).2 hq)
  rwa [Set.mem_singleton_iff.1 hj] at hle

end SequentialRules

open SequentialRules

variable [DecidableEq N]

/-- A plan for sharing the work. Each option other than `a` belongs to the voter `φ b`. Each voter
strikes out own options as long as there are any. Then only `a` or options of the voters that change
their plan can win. -/
private theorem exists_plan (φ : A → N) (a : A) (σ : List N) (B : Finset A)
    (h : σ.length < B.card) : ∃ p : (vetoRules σ B h).Plan, ∀ (T : Set N) (q : _),
      (vetoRules σ B h).IsGroupDeviation T p q →
      (∀ j ∉ T, (B.filter fun b => b ≠ a ∧ φ b = j).card ≤ σ.count j) →
      (vetoRules σ B h).outcome q = a ∨ φ ((vetoRules σ B h).outcome q) ∈ T := by
  induction σ generalizing B with
  | nil =>
    refine ⟨PUnit.unit, fun T q _ hT => ?_⟩
    by_contra! hno
    have hmem := (Finset.card_pos.1 h).choose_spec
    refine absurd (hT _ hno.2) (not_le.2 (Finset.card_pos.2 ⟨_, Finset.mem_filter.2
      ⟨hmem, hno.1, rfl⟩⟩))
  | cons i σ ih =>
    have hlen (b : {b // b ∈ B}) : σ.length < (B.erase b).card := by
      have := Finset.card_erase_add_one b.2
      rw [List.length_cons] at h
      omega
    choose p hp using fun b : {b // b ∈ B} => ih (B.erase b) (hlen b)
    obtain ⟨m, hm⟩ : ∃ m : {b // b ∈ B}, (B.filter fun b => b ≠ a ∧ φ b = i).Nonempty →
        m.1 ≠ a ∧ φ m = i := by
      by_cases hne : (B.filter fun b => b ≠ a ∧ φ b = i).Nonempty
      · obtain ⟨b, hb⟩ := hne
        rw [Finset.mem_filter] at hb
        exact ⟨⟨b, hb.1⟩, fun _ => hb.2⟩
      · obtain ⟨b, hb⟩ := Finset.card_pos.1 ((Nat.zero_le _).trans_lt h)
        exact ⟨⟨b, hb⟩, fun h => absurd h hne⟩
    refine ⟨⟨m, p⟩, fun T q hq hT => hp q.1 T (q.2 q.1) (hq.2 q.1) fun j hj => ?_⟩
    have hTj := hT j hj
    have hsub : ((B.erase q.1).filter fun b => b ≠ a ∧ φ b = j) ⊆
        B.filter fun b => b ≠ a ∧ φ b = j :=
      Finset.filter_subset_filter _ (Finset.erase_subset _ _)
    by_cases hij : i = j
    · subst hij
      rw [hq.1.resolve_left hj] at hsub ⊢
      rw [List.count_cons_self] at hTj
      rcases (B.filter fun b => b ≠ a ∧ φ b = i).eq_empty_or_nonempty with he | hne
      · rw [he, Finset.subset_empty] at hsub
        rw [hsub, Finset.card_empty]
        exact Nat.zero_le _
      · have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hsub, fun he => ?_⟩)
        · omega
        · have : m.1 ∈ B.filter fun b => b ≠ a ∧ φ b = i := Finset.mem_filter.2 ⟨m.2, hm hne⟩
          rw [← he] at this
          exact Finset.notMem_erase _ _ (Finset.mem_filter.1 this).1
    · rw [List.count_cons_of_ne hij] at hTj
      exact (Finset.card_le_card hsub).trans hTj

omit [DecidableEq N] in
/-- A group of voters can strike out all options in `D` if it has enough turns. -/
private theorem exists_groupDeviation (T : Set N) [DecidablePred (· ∈ T)] (D : Finset A)
    (σ : List N) (B : Finset A) (h : σ.length < B.card) (p : (vetoRules σ B h).Plan)
    (hD : (B ∩ D).card ≤ σ.countP (· ∈ T)) :
    ∃ q, (vetoRules σ B h).IsGroupDeviation T p q ∧ (vetoRules σ B h).outcome q ∉ D := by
  induction σ generalizing B with
  | nil =>
    refine ⟨p, trivial, fun hmem => ?_⟩
    have : (Finset.card_pos.1 h).choose ∈ B ∩ D :=
      Finset.mem_inter.2 ⟨(Finset.card_pos.1 h).choose_spec, hmem⟩
    exact absurd hD (not_le.2 (Finset.card_pos.2 ⟨_, this⟩))
  | cons i σ ih =>
    have hlen (b : {b // b ∈ B}) : σ.length < (B.erase b).card := by
      have := Finset.card_erase_add_one b.2
      rw [List.length_cons] at h
      omega
    -- It is enough to find a good first step.
    suffices hm : ∃ m : {b // b ∈ B}, (i ∈ T ∨ m = p.1) ∧
        (B.erase m ∩ D).card ≤ σ.countP (· ∈ T) by
      obtain ⟨m, hm, hm'⟩ := hm
      obtain ⟨q, hq, hq'⟩ := ih (B.erase m) (hlen m) (p.2 m) hm'
      classical
      refine ⟨⟨m, fun b => if hb : b = m then hb ▸ q else p.2 b⟩, ⟨hm, fun b => ?_⟩, ?_⟩
      · by_cases hb : b = m
        · subst hb
          simpa using hq
        · simp only [hb, dite_false]
          exact isGroupDeviation_self _ _
      · simpa [SequentialRules.outcome, vetoRules] using hq'
    have hsub (m : A) : B.erase m ∩ D ⊆ B ∩ D :=
      Finset.inter_subset_inter_right (Finset.erase_subset _ _)
    by_cases hi : i ∈ T
    · rw [List.countP_cons_of_pos (by simpa using hi)] at hD
      rcases (B ∩ D).eq_empty_or_nonempty with he | ⟨b, hb⟩
      · obtain ⟨b, hb⟩ := Finset.card_pos.1 ((Nat.zero_le _).trans_lt h)
        have hb' := hsub b
        rw [he, Finset.subset_empty] at hb'
        refine ⟨⟨b, hb⟩, Or.inl hi, ?_⟩
        rw [hb', Finset.card_empty]
        exact Nat.zero_le _
      · refine ⟨⟨b, (Finset.mem_inter.1 hb).1⟩, Or.inl hi, ?_⟩
        have := Finset.card_erase_add_one hb
        rw [Finset.erase_inter]
        dsimp only
        omega
    · rw [List.countP_cons_of_neg (by simpa using hi)] at hD
      exact ⟨p.1, Or.inr rfl, (Finset.card_le_card (hsub _)).trans hD⟩

/-! ### Which options can win? -/

/-- The voters share the work of striking out all options of `B` except `a`. Voter `φ b` strikes out
`b` and likes `a` better. Voter `i` strikes out `β i` options.

Reference: Moulin, *Social Choice*, in *Handbook of Game Theory* 2 (1994), Lemma 4. -/
@[expose]
def IsVetoShare [LT U] (u : N → A → U) (β : N → ℕ) (B : Finset A) (a : A) (φ : A → N) : Prop :=
  (∀ b ∈ B, b ≠ a → u (φ b) b < u (φ b) a) ∧
    ∀ i, (B.filter fun b => b ≠ a ∧ φ b = i).card = β i

/-- The veto core. Voter `i` can strike out `β i` options. If all members of a group like some
options better than `a`, then the group cannot strike out all other options.

Reference: Moulin, *Social Choice*, in *Handbook of Game Theory* 2 (1994), Definition 6. -/
@[expose]
def vetoCore [Fintype A] [LT U] [DecidableLT U] (u : N → A → U) (β : N → ℕ) : Set A :=
  {a | ∀ T : Finset N, T.Nonempty →
    ∑ i ∈ T, β i + ({b | ∀ i ∈ T, u i a < u i b} : Finset A).card < Fintype.card A}

variable [LinearOrder U] {u : N → A → U} {β : N → ℕ}

omit [DecidableEq A] [DecidableEq N] in
/-- The veto core as a set of stable options. The group `T` can force the outcome to be in `B` if
its members have enough turns to strike out all other options.

Reference: Moulin, *Social Choice*, in *Handbook of Game Theory* 2 (1994), §4.4. -/
theorem vetoCore_eq_effectivityCore [Fintype A] (u : N → A → U) (β : N → ℕ) :
    vetoCore u β = effectivityCore (fun T B => T.Nonempty ∧
      ∃ T' : Finset N, (T' : Set N) = T ∧ Fintype.card A ≤ ∑ i ∈ T', β i + B.ncard) u := by
  ext a
  have hcard (T : Finset N) : (commonlyBetter u (T : Set N) a).ncard =
      ({b | ∀ i ∈ T, u i a < u i b} : Finset A).card := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext b
    simp [commonlyBetter]
  constructor
  · rintro h _ ⟨hT, T, rfl, hle⟩
    rw [hcard] at hle
    exact (h T (Finset.coe_nonempty.1 hT)).not_ge hle
  · intro h T hT
    by_contra! hle
    exact h T ⟨Finset.coe_nonempty.2 hT, T, rfl, by rwa [hcard]⟩

/-- If sincere voters leave only `a`, then they share the work. -/
theorem VetoLeaves.exists_isVetoShare [Nonempty N] (hu : ∀ i, Function.Injective (u i))
    {σ : List N} {B : Finset A} {a : A} (h : VetoLeaves u σ B {a}) :
    ∃ φ, IsVetoShare u (fun i => σ.count i) B a φ := by
  induction σ generalizing B with
  | nil =>
    obtain rfl : {a} = B := h
    refine ⟨fun _ => Classical.arbitrary N, fun b hb hba => absurd (Finset.mem_singleton.1 hb) hba,
      fun i => ?_⟩
    dsimp only
    rw [List.count_nil, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun b hb h => h.1 (Finset.mem_singleton.1 hb)
  | cons i σ ih =>
    obtain ⟨w, hw, hmin, h⟩ := h
    obtain ⟨φ, hφ, hcount⟩ := ih h
    have ha := Finset.mem_erase.1 (h.subset (Finset.mem_singleton_self a))
    refine ⟨Function.update φ w i, fun b hb hba => ?_, fun j => ?_⟩
    · by_cases hbw : b = w
      · subst hbw
        rw [Function.update_self]
        exact (hmin a ha.2).lt_of_ne ((hu i).ne hba)
      · rw [Function.update_of_ne hbw]
        exact hφ b (Finset.mem_erase.2 ⟨hbw, hb⟩) hba
    · have hrest : ((B.filter fun b => b ≠ a ∧ Function.update φ w i b = j).erase w) =
          (B.erase w).filter fun b => b ≠ a ∧ φ b = j := by
        ext b
        by_cases hbw : b = w <;> simp [hbw]
      by_cases hij : i = j
      · have hmem : w ∈ B.filter fun b => b ≠ a ∧ Function.update φ w i b = j :=
          Finset.mem_filter.2 ⟨hw, ha.1.symm, by rw [Function.update_self, hij]⟩
        rw [← Finset.card_erase_add_one hmem, hrest, hcount, hij]
        exact List.count_cons_self.symm
      · have hmem : w ∉ B.filter fun b => b ≠ a ∧ Function.update φ w i b = j := fun h => by
          have := (Finset.mem_filter.1 h).2.2
          rw [Function.update_self] at this
          exact hij this
        rw [← Finset.erase_eq_of_notMem hmem, hrest, hcount]
        exact (List.count_cons_of_ne hij).symm

/-- If the voters share the work, then they can exchange options such that some voter strikes out an
option that is the worst one for this voter. -/
private theorem IsVetoShare.exists_worst [Finite N] {B : Finset A} {a : A} {φ : A → N}
    (h : IsVetoShare u β B a φ) (hne : ∃ b ∈ B, b ≠ a) :
    ∃ ψ, IsVetoShare u β B a ψ ∧ ∃ w ∈ B, w ≠ a ∧ ∀ c ∈ B, u (ψ w) w ≤ u (ψ w) c := by
  classical
  obtain ⟨hφ, hcount⟩ := h
  -- The voters who strike out at least one option.
  let V := {i // ∃ b ∈ B, b ≠ a ∧ φ b = i}
  have hw (i : V) : ∃ w ∈ B, (∀ c ∈ B, u i w ≤ u i c) ∧ u i w < u i a := by
    obtain ⟨b, hb, hba, hbi⟩ := i.2
    obtain ⟨w, hw, hmin⟩ := B.exists_min_image (u i) ⟨b, hb⟩
    exact ⟨w, hw, hmin, (hmin b hb).trans_lt (hbi ▸ hφ b hb hba)⟩
  choose w hwB hmin hlt using hw
  have hwa (i : V) : w i ≠ a := fun h => (h ▸ hlt i).false
  -- Each voter asks the one who strikes out the own worst option.
  let f : V → V := fun i => ⟨φ (w i), w i, hwB i, hwa i, rfl⟩
  let C := Function.periodicPts f
  have hC : Set.BijOn f C C := Function.bijOn_periodicPts f
  obtain ⟨i₀, hi₀⟩ : ∃ i₀, i₀ ∈ C := by
    obtain ⟨b, hb, hba⟩ := hne
    let i : V := ⟨φ b, b, hb, hba, rfl⟩
    obtain ⟨m, n, hmn, he⟩ := Finite.exists_ne_map_eq_of_infinite fun n : ℕ => f^[n] i
    wlog hlt : m < n generalizing m n
    · exact this n m hmn.symm he.symm (by omega)
    refine ⟨f^[m] i, Function.mk_mem_periodicPts (n := n - m) (by omega) ?_⟩
    rw [Function.IsPeriodicPt, Function.IsFixedPt, ← Function.iterate_add_apply,
      Nat.sub_add_cancel hlt.le]
    exact he.symm
  have hinj {i j : V} (hi : i ∈ C) (hj : j ∈ C) (h : w i = w j) : i = j :=
    hC.injOn hi hj (Subtype.ext (congrArg φ h))
  let ψ : A → N := fun b => if h : ∃ i ∈ C, w i = b then h.choose else φ b
  have hψ {i : V} (hi : i ∈ C) : ψ (w i) = i := by
    have h : ∃ j ∈ C, w j = w i := ⟨i, hi, rfl⟩
    simp only [ψ, h, dite_true]
    exact congrArg Subtype.val (hinj h.choose_spec.1 hi h.choose_spec.2)
  have hψ' {b : A} (h : ¬ ∃ i ∈ C, w i = b) : ψ b = φ b := by simp only [ψ, h, dite_false]
  refine ⟨ψ, ⟨fun b hb hba => ?_, fun j => ?_⟩, w i₀, hwB i₀, hwa i₀, ?_⟩
  · by_cases hb' : ∃ i ∈ C, w i = b
    · obtain ⟨i, hi, rfl⟩ := hb'
      rw [hψ hi]
      exact hlt i
    · rw [hψ' hb']
      exact hφ b hb hba
  · rw [← hcount j]
    by_cases hj : ∃ k ∈ C, k.1 = j
    · -- Voter `j` gives away one option and gets another one.
      obtain ⟨j, hj, rfl⟩ := hj
      obtain ⟨i, hi, hij⟩ := hC.surjOn hj
      have hij' : φ (w i) = j := congrArg Subtype.val hij
      have hset : (B.filter fun b => b ≠ a ∧ ψ b = j) =
          insert (w j) ((B.filter fun b => b ≠ a ∧ φ b = j).erase (w i)) := by
        ext b
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
        by_cases hb : ∃ k ∈ C, w k = b
        · obtain ⟨k, hk, rfl⟩ := hb
          rw [hψ hk]
          constructor
          · rintro ⟨-, -, hkj⟩
            exact Or.inl (congrArg w (Subtype.ext hkj))
          · rintro (h | ⟨hki, -, -, hkj⟩)
            · exact ⟨hwB k, hwa k, congrArg Subtype.val (hinj hk hj h)⟩
            · exact absurd (congrArg w (hC.injOn hk hi (Subtype.ext (hkj.trans hij'.symm)))) hki
        · rw [hψ' hb]
          constructor
          · intro h
            exact Or.inr ⟨fun h' => hb ⟨i, hi, h'.symm⟩, h⟩
          · rintro (h | h)
            · exact absurd ⟨j, hj, h.symm⟩ hb
            · exact h.2
      have hmem : w i ∈ B.filter fun b => b ≠ a ∧ φ b = j :=
        Finset.mem_filter.2 ⟨hwB i, hwa i, hij'⟩
      rw [hset, Finset.card_insert_of_notMem, Finset.card_erase_add_one hmem]
      intro h
      obtain ⟨h1, h2⟩ := Finset.mem_erase.1 h
      have h3 := (Finset.mem_filter.1 h2).2.2
      exact h1 (congrArg w (hC.injOn hj hi (Subtype.ext (h3.trans hij'.symm))))
    · congr 1
      refine Finset.filter_congr fun b _ => and_congr_right fun _ => ?_
      by_cases hb : ∃ k ∈ C, w k = b
      · obtain ⟨k, hk, rfl⟩ := hb
        rw [hψ hk]
        exact ⟨fun h => absurd ⟨k, hk, h⟩ hj, fun h => absurd ⟨f k, hC.mapsTo hk, h⟩ hj⟩
      · rw [hψ' hb]
  · rw [hψ hi₀]
    exact hmin i₀

/-- If the voters share the work, then `a` wins for sincere voters in some order. -/
theorem IsVetoShare.exists_vetoLeaves [Finite N] {B : Finset A} {a : A} {φ : A → N} (ha : a ∈ B)
    (h : IsVetoShare u β B a φ) : ∃ σ : List N, (∀ i, σ.count i = β i) ∧ VetoLeaves u σ B {a} := by
  induction hn : B.card generalizing B φ β with
  | zero => exact absurd ha (by simp [Finset.card_eq_zero.1 hn])
  | succ n ih =>
    by_cases hne : ∃ b ∈ B, b ≠ a
    · obtain ⟨ψ, ⟨hψ, hcount⟩, w, hw, hwa, hmin⟩ := h.exists_worst hne
      have := Finset.card_erase_add_one hw
      obtain ⟨σ, hσ, hσ'⟩ := ih (B := B.erase w) (φ := ψ)
        (β := fun i => ((B.erase w).filter fun b => b ≠ a ∧ ψ b = i).card)
        (Finset.mem_erase.2 ⟨hwa.symm, ha⟩)
        ⟨fun b hb hba => hψ b (Finset.mem_of_mem_erase hb) hba, fun _ => rfl⟩ (by omega)
      refine ⟨ψ w :: σ, fun i => ?_, w, hw, hmin, hσ'⟩
      rw [← hcount i]
      have herase : ((B.erase w).filter fun b => b ≠ a ∧ ψ b = i) =
          (B.filter fun b => b ≠ a ∧ ψ b = i).erase w := Finset.filter_erase _ _ _
      by_cases hi : ψ w = i
      · subst hi
        rw [List.count_cons_self, hσ, herase]
        exact Finset.card_erase_add_one (Finset.mem_filter.2 ⟨hw, hwa, rfl⟩)
      · rw [List.count_cons_of_ne hi, hσ, herase, Finset.erase_eq_of_notMem fun h =>
          hi (Finset.mem_filter.1 h).2.2]
    · push Not at hne
      refine ⟨[], fun i => ?_, (Finset.eq_singleton_iff_unique_mem.2 ⟨ha, hne⟩).symm⟩
      rw [← h.2 i, List.count_nil, eq_comm, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      exact fun b hb h => h.1 (hne b hb)

variable [Fintype A] [Fintype N]

/-- **The veto core and sharing the work.** Let the preferences be without ties, and let all voters
together strike out all options except one. Then `a` is in the veto core if and only if the voters
can share the work of striking out all other options, such that each voter only strikes out options
that are worse than `a` for this voter.

Reference: Moulin, *Social Choice*, in *Handbook of Game Theory* 2 (1994), Lemma 5 (Moulin and
Peleg). -/
theorem mem_vetoCore_iff_exists_isVetoShare [Nonempty N] (hu : ∀ i, Function.Injective (u i))
    (hβ : ∑ i, β i + 1 = Fintype.card A) (a : A) :
    a ∈ vetoCore u β ↔ ∃ φ, IsVetoShare u β Finset.univ a φ := by
  classical
  constructor
  · intro ha
    -- Hall's theorem gives each option a turn of some voter.
    let t : {b // b ≠ a} → Finset ((i : N) × Fin (β i)) := fun b => {s | u s.1 b < u s.1 a}
    obtain ⟨f, hf, hft⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).1 fun X => by
      let T : Finset N := {i | ∀ b ∈ X, u i a < u i b}
      have hsub : Tᶜ.sigma (fun i => (Finset.univ : Finset (Fin (β i)))) ⊆ X.biUnion t := by
        rintro ⟨i, k⟩ hi
        rw [Finset.mem_sigma, Finset.mem_compl, Finset.mem_filter] at hi
        obtain ⟨b, hb, hle⟩ : ∃ b ∈ X, u i b ≤ u i a := by simpa using hi.1
        exact Finset.mem_biUnion.2 ⟨b, hb, Finset.mem_filter.2
          ⟨Finset.mem_univ _, hle.lt_of_ne ((hu i).ne b.2)⟩⟩
      have h1 := Finset.card_le_card hsub
      rw [Finset.card_sigma] at h1
      simp only [Finset.card_univ, Fintype.card_fin] at h1
      have h2 := Finset.sum_add_sum_compl T β
      rcases T.eq_empty_or_nonempty with hT | hT
      · have h3 : X.card ≤ Fintype.card {b // b ≠ a} := Finset.card_le_univ X
        rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq] at h3
        rw [hT, Finset.sum_empty] at h2
        rw [hT] at h1
        omega
      · let Y : Finset A := {b | ∀ i ∈ T, u i a < u i b}
        have h3 : ∑ i ∈ T, β i + Y.card < Fintype.card A := by convert ha T hT
        have h4 : X.card ≤ Y.card := by
          rw [← Finset.card_map (Function.Embedding.subtype _)]
          refine Finset.card_le_card fun b hb => ?_
          obtain ⟨c, hc, rfl⟩ := Finset.mem_map.1 hb
          exact Finset.mem_filter.2 ⟨Finset.mem_univ _, fun i hi => (Finset.mem_filter.1 hi).2 c hc⟩
        omega
    have hbij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).2 ⟨hf, by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_sigma]
      simp only [Fintype.card_fin]
      omega⟩
    refine ⟨fun b => if h : b = a then Classical.arbitrary N else (f ⟨b, h⟩).1, fun b _ hb => ?_,
      fun i => ?_⟩
    · simp only [hb, dite_false]
      exact (Finset.mem_filter.1 (hft ⟨b, hb⟩)).2
    · rw [← Fintype.card_fin (β i), ← Finset.card_univ]
      symm
      refine Finset.card_bij (fun k _ => ((Equiv.ofBijective f hbij).symm ⟨i, k⟩).1)
        (fun k _ => ?_) (fun k _ l _ h => ?_) fun b hb => ?_
      · have h1 := ((Equiv.ofBijective f hbij).symm ⟨i, k⟩).2
        have h2 := (Equiv.ofBijective f hbij).apply_symm_apply ⟨i, k⟩
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, h1, ?_⟩
        simp only [h1, dite_false]
        exact congrArg Sigma.fst h2
      · have := (Equiv.ofBijective f hbij).symm.injective (Subtype.ext h)
        simpa using this
      · obtain ⟨-, hba, hb⟩ := Finset.mem_filter.1 hb
        simp only [hba, dite_false] at hb
        subst hb
        refine ⟨(f ⟨b, hba⟩).2, Finset.mem_univ _, ?_⟩
        exact congrArg Subtype.val ((Equiv.ofBijective f hbij).symm_apply_apply ⟨b, hba⟩)
  · rintro ⟨φ, hφ, hcount⟩ T hT
    obtain ⟨i₀, hi₀⟩ := hT
    -- The options of the group, the options that it likes better, and `a` are different.
    let X : Finset A := {b | b ≠ a ∧ φ b ∈ T}
    let Y : Finset A := {b | ∀ i ∈ T, u i a < u i b}
    have hX : X.card = ∑ i ∈ T, β i := by
      rw [Finset.card_eq_sum_card_fiberwise (f := φ) (t := T)
        fun b hb => (Finset.mem_filter.1 hb).2.2]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [← hcount i, Finset.filter_filter]
      congr 1
      refine Finset.filter_congr fun b _ => ?_
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2 ▸ hi⟩, h.2⟩⟩
    have hdisj : Disjoint X Y := Finset.disjoint_left.2 fun b hb hb' => by
      obtain ⟨-, hba, hbT⟩ := Finset.mem_filter.1 hb
      exact ((Finset.mem_filter.1 hb').2 _ hbT).not_gt (hφ b (Finset.mem_univ b) hba)
    suffices h : ∑ i ∈ T, β i + Y.card < Fintype.card A by convert h
    rw [← hX, ← Finset.card_union_of_disjoint hdisj, ← Finset.card_univ]
    refine Finset.card_lt_card (Finset.ssubset_univ_iff.2 fun hall => ?_)
    rcases Finset.mem_union.1 (hall ▸ Finset.mem_univ a) with h | h
    · exact (Finset.mem_filter.1 h).2.1 rfl
    · exact ((Finset.mem_filter.1 h).2 i₀ hi₀).false

/-- **The veto core and sincere voters.** Under the same conditions, `a` is in the veto core if and
only if `a` wins for sincere voters in some order in which voter `i` has `β i` turns.

Reference: Moulin, *Social Choice*, in *Handbook of Game Theory* 2 (1994), Lemma 5 (Moulin and
Peleg). -/
theorem mem_vetoCore_iff_exists_vetoLeaves [Nonempty N] (hu : ∀ i, Function.Injective (u i))
    (hβ : ∑ i, β i + 1 = Fintype.card A) (a : A) :
    a ∈ vetoCore u β ↔
      ∃ σ : List N, (∀ i, σ.count i = β i) ∧ VetoLeaves u σ Finset.univ {a} := by
  rw [mem_vetoCore_iff_exists_isVetoShare hu hβ]
  constructor
  · rintro ⟨φ, hφ⟩
    exact hφ.exists_vetoLeaves (Finset.mem_univ a)
  · rintro ⟨σ, hσ, h⟩
    obtain ⟨φ, hφ⟩ := h.exists_isVetoShare hu
    exact ⟨φ, hφ.1, fun i => (hφ.2 i).trans (hσ i)⟩

omit [DecidableEq A] [LinearOrder U] [Fintype A] in
private theorem sum_count_univ (σ : List N) : ∑ i, σ.count i = σ.length := by
  induction σ with
  | nil => simp
  | cons j σ ih => simp [List.count_cons, Finset.sum_add_distrib, ih, eq_comm (a := j)]

omit [DecidableEq A] [LinearOrder U] [Fintype A] [Fintype N] in
private theorem sum_count (σ : List N) (T : Finset N) :
    ∑ i ∈ T, σ.count i = σ.countP (· ∈ T) := by
  induction σ with
  | nil => simp
  | cons j σ ih => simp [List.count_cons, List.countP_cons, Finset.sum_add_distrib, ih]

/-- **The veto core and voters who look ahead.** Under the same conditions, `a` is in the veto core
if and only if `a` wins in some order for voters who look ahead, where voter `i` has `β i` turns. -/
theorem mem_vetoCore_iff_exists_isResult [Nonempty N] (hu : ∀ i, Function.Injective (u i))
    (hβ : ∑ i, β i + 1 = Fintype.card A) (a : A) :
    a ∈ vetoCore u β ↔ ∃ (σ : List N) (h : σ.length < (Finset.univ : Finset A).card),
      (∀ i, σ.count i = β i) ∧ (vetoRules σ Finset.univ h).IsResult u a := by
  have hlen {σ : List N} (hσ : ∀ i, σ.count i = β i) :
      σ.length + 1 = (Finset.univ : Finset A).card := by
    rw [← sum_count_univ, Finset.sum_congr rfl fun i _ => hσ i, hβ, Finset.card_univ]
  rw [mem_vetoCore_iff_exists_vetoLeaves hu hβ]
  constructor
  · rintro ⟨σ, hσ, h⟩
    have hσ' (i : N) : σ.reverse.count i = β i := List.count_reverse.trans (hσ i)
    refine ⟨σ.reverse, by have := hlen hσ'; omega, hσ', ?_⟩
    rwa [isResult_vetoRules_iff hu (hlen hσ'), List.reverse_reverse]
  · rintro ⟨σ, h, hσ, ha⟩
    exact ⟨σ.reverse, fun i => List.count_reverse.trans (hσ i),
      (isResult_vetoRules_iff hu (hlen hσ) h a).1 ha⟩

omit [DecidableEq A] [Fintype N] in
/-- The veto core is not empty.

Reference: Moulin, *Social Choice*, in *Handbook of Game Theory* 2 (1994), §4.2. -/
theorem vetoCore_nonempty [Finite N] [Nonempty N] (hu : ∀ i, Function.Injective (u i)) {σ : List N}
    (hσ : σ.length + 1 = Fintype.card A) : (vetoCore u fun i => σ.count i).Nonempty := by
  classical
  have := Fintype.ofFinite N
  obtain ⟨C, hC⟩ := VetoLeaves.exists_of_length_le (u := u) (σ := σ) (B := Finset.univ)
    (by rw [Finset.card_univ]; omega)
  have hcard := hC.card_add_length
  rw [Finset.card_univ] at hcard
  obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 (by omega : C.card = 1)
  exact ⟨a, (mem_vetoCore_iff_exists_vetoLeaves hu (by rw [sum_count_univ, hσ]) a).2
    ⟨σ, fun _ => rfl, hC⟩⟩

/-- **The outcomes of the strong equilibria.** Let the preferences be without ties, and let exactly
one option be left at the end. Then the outcomes of the strong equilibria are exactly the options in
the veto core. So the order of the turns does not matter for them.

Reference: Moulin, *Social Choice*, in *Handbook of Game Theory* 2 (1994), Theorem 6 (Moulin and
Peleg). -/
theorem exists_isStrongEquilibrium_iff {N : Type u} [DecidableEq N] [Finite N] [Nonempty N]
    {u : N → A → U} (hu : ∀ i, Function.Injective (u i))
    {σ : List N} (hσ : σ.length + 1 = Fintype.card A)
    (h : σ.length < (Finset.univ : Finset A).card) (a : A) :
    (∃ p, IsStrongEquilibrium u (vetoRules σ Finset.univ h) p ∧
      (vetoRules σ Finset.univ h).outcome p = a) ↔ a ∈ vetoCore u fun i => σ.count i := by
  classical
  have := Fintype.ofFinite N
  constructor
  · rintro ⟨p, hp, rfl⟩ T hT
    by_contra! hle
    let Y : Finset A := {b | ∀ i ∈ T, u i ((vetoRules σ Finset.univ h).outcome p) < u i b}
    replace hle : Fintype.card A ≤ ∑ i ∈ T, σ.count i + Y.card := by convert hle
    obtain ⟨q, hq, hqY⟩ := exists_groupDeviation (T : Set N) Yᶜ σ Finset.univ h p (by
      have h1 := Finset.card_compl_add_card Y
      have h2 := sum_count σ T
      rw [Finset.univ_inter]
      simp only [Finset.mem_coe]
      rw [← h2]
      omega)
    rw [Finset.mem_compl, not_not] at hqY
    obtain ⟨i, hi, hlt⟩ := hp T hT q hq
    exact hlt.not_gt ((Finset.mem_filter.1 hqY).2 i hi)
  · intro ha
    obtain ⟨φ, hφ, hcount⟩ := (mem_vetoCore_iff_exists_isVetoShare hu
      (by rw [sum_count_univ, hσ]) a).1 ha
    obtain ⟨p, hp⟩ := exists_plan φ a σ Finset.univ h
    have hpa : (vetoRules σ Finset.univ h).outcome p = a :=
      (hp ∅ p (isGroupDeviation_self _ _) fun i _ => (hcount i).le).resolve_right
        (Set.notMem_empty _)
    refine ⟨p, fun T _ q hq => ?_, hpa⟩
    rcases hp T q hq fun i _ => (hcount i).le with h' | h'
    · obtain ⟨i, hi⟩ := ‹T.Nonempty›
      exact ⟨i, hi, by rw [h', hpa]⟩
    · by_cases hqa : (vetoRules σ Finset.univ h).outcome q = a
      · exact ⟨_, h', by rw [hqa, hpa]⟩
      · exact ⟨_, h', hpa ▸ (hφ _ (Finset.mem_univ _) hqa).le⟩

end

end GameTheoryLib
