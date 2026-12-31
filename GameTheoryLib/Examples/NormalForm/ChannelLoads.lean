module

public import GameTheoryLib.NormalForm.Satisfaction
public import GameTheoryLib.NormalForm.WeaklyAcyclic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Users who look for a channel that is good enough

Each user selects a channel. The rate of a channel falls with the number of its users, and each user
needs the rate `U`. So channel `c` is good enough for at most `M c` users.

- All users can be satisfied if and only if there are at most `∑ c, M c` users
  (`exists_isSatisfactionEquilibrium_iff`).
- Let users who are not satisfied move, one after the other, to a channel where they are satisfied.
  There can be at most as many moves as there are users in excess at the start
  (`length_le_excess`). If all users can be satisfied, then they are satisfied at the end.
- If the moves are random, then all users are satisfied after some time, with probability one
  (`ae_eventually_isSatisfactionEquilibrium`).

## References

* `[LT11]`, §6.8
-/

namespace GameTheoryLib.Examples.ChannelLoads

@[expose] public section

open Filter Finset Function MathlibExtras MeasureTheory StrategicGame

variable {N C : Type*} [Fintype N] [DecidableEq C]

/-- The number of users of the channel `c`. -/
def load (σ : N → C) (c : C) : ℕ :=
  #{i | σ i = c}

/-- Each user gets the rate of the own channel, which depends on the number of its users. -/
def loadGame (N : Type*) [Fintype N] (rate : C → ℕ → ℝ) : StrategicGame N ℝ where
  strategy _ := C
  payoff σ i := rate (σ i) (load σ (σ i))

/-- The number of users that are too many, for all channels together.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), §6.8, the
function `L`. -/
def excess [Fintype C] (M : C → ℕ) (σ : N → C) : ℕ :=
  ∑ c, (load σ c - M c)

variable {rate : C → ℕ → ℝ} {U : ℝ} {M : C → ℕ}

theorem sum_load [Fintype C] (σ : N → C) : ∑ c, load σ c = Fintype.card N :=
  (card_eq_sum_card_fiberwise fun _ _ => mem_coe.2 (mem_univ _)).symm

theorem excess_le [Fintype C] (M : C → ℕ) (σ : N → C) : excess M σ ≤ Fintype.card N :=
  (sum_le_sum fun _ _ => Nat.sub_le _ _).trans_eq (sum_load σ)

/-- All users are satisfied if and only if no channel has too many users. -/
theorem isSatisfactionEquilibrium_iff (hM : ∀ c n, U ≤ rate c n ↔ n ≤ M c) (σ : N → C) :
    (loadGame N rate).IsSatisfactionEquilibrium (fun _ => U) σ ↔ ∀ c, load σ c ≤ M c := by
  constructor
  · intro h c
    rcases Finset.eq_empty_or_nonempty {i | σ i = c} with h₁ | ⟨i, hi⟩
    · rw [load, h₁, card_empty]
      exact Nat.zero_le _
    · obtain rfl := (mem_filter.1 hi).2
      exact (hM _ _).1 (h i)
  · exact fun h i => (hM _ _).2 (h _)

variable [DecidableEq N]

private theorem load_update (σ : N → C) (i : N) {a : C} (ha : a ≠ σ i) :
    load (update σ i a) a = load σ a + 1 ∧ load (update σ i a) (σ i) + 1 = load σ (σ i) ∧
      ∀ c, c ≠ a → c ≠ σ i → load (update σ i a) c = load σ c := by
  refine ⟨?_, ?_, fun c hca hcσ => ?_⟩
  · have h₁ : ({j | update σ i a j = a} : Finset N) = insert i ({j | σ j = a} : Finset N) := by
      ext j
      rcases eq_or_ne j i with rfl | h
      · simp
      · simp [h]
    rw [load, h₁, card_insert_of_notMem (by simp [ha.symm]), load]
  · have h₁ : ({j | update σ i a j = σ i} : Finset N) =
        ({j | σ j = σ i} : Finset N).erase i := by
      ext j
      rcases eq_or_ne j i with rfl | h
      · simp [ha]
      · simp [h]
    rw [load, h₁, card_erase_add_one (by simp), load]
  · unfold load
    congr 1
    ext j
    rcases eq_or_ne j i with rfl | h
    · simp [hca.symm, hcσ.symm]
    · simp [h]

private theorem le_payoff_update_iff (hM : ∀ c n, U ≤ rate c n ↔ n ≤ M c) (σ : N → C) (i : N)
    (a : C) : U ≤ (loadGame N rate).payoff (update σ i a) i ↔ load (update σ i a) a ≤ M a := by
  change U ≤ rate (update σ i a i) (load (update σ i a) (update σ i a i)) ↔ _
  rw [update_self, hM]

/-- **Each move helps.** If an unsatisfied user moves and is satisfied then, then the excess
falls. -/
theorem excess_lt [Fintype C] (hM : ∀ c n, U ≤ rate c n ↔ n ≤ M c) {σ τ : N → C}
    (h : ((loadGame N rate).satisfactionGame fun _ => U).Improves σ τ) :
    excess M τ < excess M σ := by
  obtain ⟨i, (a : C), rfl, h₁, h₂⟩ := improves_satisfactionGame_iff.1 h
  have h₃ : M (σ i) < load σ (σ i) := not_le.1 fun h => h₁ ((hM _ _).2 h)
  replace h₂ := (le_payoff_update_iff hM σ i a).1 h₂
  have ha : a ≠ σ i := by
    rintro rfl
    rw [update_eq_self] at h₂
    exact h₂.not_gt h₃
  obtain ⟨h₄, h₅, h₆⟩ := load_update σ i ha
  change ∑ c, (load (update σ i a) c - M c) < ∑ c, (load σ c - M c)
  refine sum_lt_sum (fun c _ => ?_) ⟨σ i, mem_univ _, by omega⟩
  rcases eq_or_ne c a with rfl | hca
  · omega
  · rcases eq_or_ne c (σ i) with rfl | hcσ
    · omega
    · rw [h₆ c hca hcσ]

/-- **There are only a few moves.** The number of moves is at most the excess at the start, so it is
at most the number of users. -/
theorem length_le_excess [Fintype C] (hM : ∀ c n, U ≤ rate c n ↔ n ≤ M c) {p : ℕ → N → C} {n : ℕ}
    (hp : ∀ k < n, ((loadGame N rate).satisfactionGame fun _ => U).Improves (p k) (p (k + 1))) :
    n ≤ excess M (p 0) := by
  have key : ∀ k ≤ n, k + excess M (p k) ≤ excess M (p 0) := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have h₁ := ih (Nat.le_of_succ_le hk)
      have h₂ := excess_lt hM (hp k hk)
      omega
  exact (Nat.le_add_right _ _).trans (key n le_rfl)

/-- **No better channel means that all are satisfied.** Let there be enough space for all users. If
no unsatisfied user has a channel that is good enough, then all users are satisfied. -/
theorem isNashEquilibrium_satisfactionGame_iff [Fintype C] (hM : ∀ c n, U ≤ rate c n ↔ n ≤ M c)
    (hspace : Fintype.card N ≤ ∑ c, M c) (σ : N → C) :
    ((loadGame N rate).satisfactionGame fun _ => U).IsNashEquilibrium σ ↔
      (loadGame N rate).IsSatisfactionEquilibrium (fun _ => U) σ := by
  refine ⟨fun h => ?_, fun h => h.isNashEquilibrium⟩
  by_contra hno
  obtain ⟨i, hi⟩ := not_forall.1 hno
  have hi' : M (σ i) < load σ (σ i) := not_le.1 fun h => hi ((hM _ _).2 h)
  have hfull (c : C) : M c ≤ load σ c := by
    rcases eq_or_ne c (σ i) with rfl | hc
    · exact hi'.le
    · by_contra! hlt
      refine ((StrategicGame.isNashEquilibrium_satisfactionGame_iff.1 h i).resolve_left hi) c ?_
      exact (le_payoff_update_iff hM σ i c).2 ((load_update σ i hc).1.trans_le hlt)
  have h₁ : ∑ c, M c < ∑ c, load σ c :=
    sum_lt_sum (fun c _ => hfull c) ⟨σ i, mem_univ _, hi'⟩
  rw [sum_load] at h₁
  exact h₁.not_ge hspace

/-- The moves lead to a profile in which no unsatisfied user can move to a channel that is good
enough. -/
theorem isWeaklyAcyclic [Finite C] (hM : ∀ c n, U ≤ rate c n ↔ n ≤ M c) :
    ((loadGame N rate).satisfactionGame fun _ => U).IsWeaklyAcyclic := by
  have := Fintype.ofFinite C
  have h₁ : Finite ((loadGame N rate).satisfactionGame fun _ => U).Profile :=
    inferInstanceAs (Finite (N → C))
  have h₂ (i : N) : Finite (((loadGame N rate).satisfactionGame fun _ => U).strategy i) :=
    inferInstanceAs (Finite C)
  exact (IsGeneralizedOrdinalPotential.isWeaklyAcyclicUnderBestReplies
    (Φ := fun σ => OrderDual.toDual (excess M σ)) fun _ _ h => excess_lt hM h).isWeaklyAcyclic

omit [DecidableEq N] in
/-- **When can all users be satisfied?** There must be enough space for all of them. -/
theorem exists_isSatisfactionEquilibrium_iff [Fintype C] (hM : ∀ c n, U ≤ rate c n ↔ n ≤ M c) :
    (∃ σ, (loadGame N rate).IsSatisfactionEquilibrium (fun _ => U) σ) ↔
      Fintype.card N ≤ ∑ c, M c := by
  classical
  constructor
  · rintro ⟨σ, hσ⟩
    rw [← sum_load σ]
    exact sum_le_sum fun c _ => (isSatisfactionEquilibrium_iff hM σ).1 hσ c
  · intro hspace
    have hne : Nonempty (N → C) := by
      rcases isEmpty_or_nonempty N with h₁ | h₁
      · infer_instance
      · have h₂ : 0 < ∑ c, M c := Fintype.card_pos.trans_le hspace
        obtain ⟨c, -, -⟩ := exists_ne_zero_of_sum_ne_zero h₂.ne'
        exact ⟨fun _ => c⟩
    obtain ⟨σ⟩ := hne
    obtain ⟨τ, hτ, -⟩ := isWeaklyAcyclic (N := N) hM σ
    exact ⟨τ, (isNashEquilibrium_satisfactionGame_iff hM hspace τ).1 hτ⟩

/-- **Random moves are enough.** In each step, some unsatisfied user moves to a channel that is good
enough, or nothing happens, and each such move has a positive probability. If there is enough space,
then all users are satisfied after some time, with probability one.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), §6.8. There,
many users move at the same time, and they do not know which channels are good enough. -/
theorem ae_eventually_isSatisfactionEquilibrium [Fintype C]
    (hM : ∀ c n, U ≤ rate c n ↔ n ≤ M c) (hspace : Fintype.card N ≤ ∑ c, M c)
    [MeasurableSpace (N → C)] [MeasurableSingletonClass (N → C)]
    {P : (N → C) → Convexity.StdSimplex ℝ (N → C)}
    (hP : IsRandomWalkAlong ((loadGame N rate).satisfactionGame fun _ => U).Improves P)
    (σ : N → C) : ∀ᵐ x ∂chainLaw P σ, ∃ τ,
      (loadGame N rate).IsSatisfactionEquilibrium (fun _ => U) τ ∧
        ∀ᶠ n in atTop, chainState σ n x = τ := by
  let _ : MeasurableSpace ((loadGame N rate).satisfactionGame fun _ => U).Profile :=
    inferInstanceAs (MeasurableSpace (N → C))
  have : MeasurableSingletonClass ((loadGame N rate).satisfactionGame fun _ => U).Profile :=
    inferInstanceAs (MeasurableSingletonClass (N → C))
  have : Finite ((loadGame N rate).satisfactionGame fun _ => U).Profile :=
    inferInstanceAs (Finite (N → C))
  have h₁ := (isWeaklyAcyclic_iff_ae_eventually hP).1 (isWeaklyAcyclic hM) σ
  exact h₁.mono fun x ⟨τ, hτ, hx⟩ =>
    ⟨τ, (isNashEquilibrium_satisfactionGame_iff hM hspace τ).1 hτ, hx⟩

end

end GameTheoryLib.Examples.ChannelLoads
