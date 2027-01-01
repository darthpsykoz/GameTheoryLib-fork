module

public import GameTheoryLib.Information.Knowledge.Consistency
public import Mathlib.Topology.Instances.Real.Lemmas

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# What Ann expects Bob to expect

Ann has an expectation of a random variable. Bob does not know it, but he has an expectation of it.
Ann has an expectation of Bob's expectation, and so on. Let every player appear infinitely often in
this sequence. If the players always consider the true state possible, and if there is no smaller
belief subspace, then the sequence converges to a constant.

The constant can depend on the order of the players. It never does if and only if the players have
a common prior. Then it is the expectation for the common prior.

The usual proof applies the theory of Markov chains. Here, we follow the states in which the
expectation is not close to its minimum. This set grows whenever a player appears who cannot
distinguish one of its states from another state.
-/

namespace GameTheoryLib.BeliefSpace

public section

open Convexity Filter MathlibExtras Topology

variable {N Y : Type*} (M : BeliefSpace N Y) {i : N} {p : StdSimplex ℝ Y} {s : ℕ → N}

/-- What player `i` expects of the random variable `y`, in each state.

Reference: Aumann & Heifetz, *Incomplete information*, in: Handbook of Game Theory 3 (2002),
Section 9. -/
@[expose]
noncomputable def expectation (i : N) (y : Y → ℝ) (ω : Y) : ℝ := (M.belief i ω).iConvexComb y

/-- The iterated expectations of `y`: player `s 0` has an expectation of `y`, player `s 1` has an
expectation of this expectation, and so on.

Reference: Aumann & Heifetz, *Incomplete information*, in: Handbook of Game Theory 3 (2002),
Section 9, (9.3) and (9.4). -/
@[expose]
noncomputable def iteratedExpectation (s : ℕ → N) (y : Y → ℝ) : ℕ → Y → ℝ
  | 0 => y
  | n + 1 => M.expectation (s n) (iteratedExpectation s y n)

/-- The first player can also be seen as a part of the random variable. -/
theorem iteratedExpectation_succ (s : ℕ → N) (y : Y → ℝ) (n : ℕ) :
    M.iteratedExpectation s y (n + 1) =
      M.iteratedExpectation (fun k => s (k + 1)) (M.expectation (s 0) y) n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (M.expectation (s (n + 1))) ih

/-- Players know their own expectations. -/
theorem expectation_expectation (i : N) (y : Y → ℝ) :
    M.expectation i (M.expectation i y) = M.expectation i y := by
  funext ω
  refine (iConvexComb_congr fun ω' h => ?_).trans (iConvexComb_const _ (M.expectation i y ω))
  rw [expectation, expectation, M.coherent i ω ω' h]

variable {M} in
/-- With a common prior, iterated expectations do not change the average. -/
theorem IsConsistent.iConvexComb_iteratedExpectation (h : M.IsConsistent p) (s : ℕ → N)
    (y : Y → ℝ) (n : ℕ) : p.iConvexComb (M.iteratedExpectation s y n) = p.iConvexComb y := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [← ih]
    conv_rhs => rw [← h (s n)]
    exact iConvexComb_assoc p (M.belief (s n)) (M.iteratedExpectation s y n)

section Finite

variable [Finite Y]

omit [Finite Y] in
private theorem expectation_eq [Fintype Y] (i : N) (y : Y → ℝ) (ω : Y) :
    M.expectation i y ω = ∑ ω', (M.belief i ω).weights ω' * y ω' :=
  iConvexComb_eq_univ_sum _ _

private theorem le_expectation {y : Y → ℝ} {a : ℝ} {ω : Y}
    (h : ∀ ω' ∈ M.possible i ω, a ≤ y ω') : a ≤ M.expectation i y ω := by
  have := Fintype.ofFinite Y
  rw [expectation_eq]
  calc a = ∑ ω', (M.belief i ω).weights ω' * a := by
        rw [← Finset.sum_mul, StdSimplex.total_of_fintype, one_mul]
    _ ≤ _ := Finset.sum_le_sum fun ω' _ => by
        by_cases h' : (M.belief i ω).weights ω' = 0
        · simp [h']
        · exact mul_le_mul_of_nonneg_left (h ω' h') ((M.belief i ω).weights_nonneg ω')

private theorem expectation_le {y : Y → ℝ} {a : ℝ} {ω : Y} (h : ∀ ω', y ω' ≤ a) :
    M.expectation i y ω ≤ a := by
  have := Fintype.ofFinite Y
  rw [expectation_eq]
  calc _ ≤ ∑ ω', (M.belief i ω).weights ω' * a := Finset.sum_le_sum fun ω' _ =>
        mul_le_mul_of_nonneg_left (h ω') ((M.belief i ω).weights_nonneg ω')
    _ = a := by rw [← Finset.sum_mul, StdSimplex.total_of_fintype, one_mul]

/-- One state with a high value is enough for a higher expectation. -/
private theorem add_mul_le_expectation {y : Y → ℝ} {m a d : ℝ} {ω ω₁ : Y} (hm : ∀ ω', m ≤ y ω')
    (ha : 0 ≤ a) (h₁ : m + a ≤ y ω₁) (hd : d ≤ (M.belief i ω).weights ω₁) :
    m + d * a ≤ M.expectation i y ω := by
  have := Fintype.ofFinite Y
  classical
  rw [expectation_eq]
  calc m + d * a ≤ m + (M.belief i ω).weights ω₁ * a := by gcongr
    _ = ∑ ω', (M.belief i ω).weights ω' * (m + if ω' = ω₁ then a else 0) := by
        simp only [mul_add, Finset.sum_add_distrib]
        rw [← Finset.sum_mul, StdSimplex.total_of_fintype, one_mul]
        simp
    _ ≤ _ := Finset.sum_le_sum fun ω' _ =>
        mul_le_mul_of_nonneg_left (by split_ifs with h; exacts [h ▸ h₁, by simpa using hm ω'])
          ((M.belief i ω).weights_nonneg ω')

variable {M}

private theorem le_iteratedExpectation {y : Y → ℝ} {m : ℝ} {n k : ℕ} (hnk : n ≤ k)
    (h : ∀ ω, m ≤ M.iteratedExpectation s y n ω) (ω : Y) :
    m ≤ M.iteratedExpectation s y k ω := by
  induction k, hnk using Nat.le_induction generalizing ω with
  | base => exact h ω
  | succ k _ ih => exact M.le_expectation fun ω' _ => ih ω'

private theorem iteratedExpectation_le {y : Y → ℝ} {m : ℝ} {n k : ℕ} (hnk : n ≤ k)
    (h : ∀ ω, M.iteratedExpectation s y n ω ≤ m) (ω : Y) :
    M.iteratedExpectation s y k ω ≤ m := by
  induction k, hnk using Nat.le_induction generalizing ω with
  | base => exact h ω
  | succ k _ ih => exact M.expectation_le ih

omit [Finite Y] in
/-- The states with a high expectation become more, until they are all states. -/
private theorem exists_forall_le [Fintype Y] [DecidableEq Y]
    (hself : ∀ i ω, ω ∈ M.possible i ω)
    (hY : ∀ Z : Set Y, Z.Nonempty → M.IsSubspace Z → Z = Set.univ)
    (hs : ∀ i, ∃ᶠ n in atTop, s n = i) {d : ℝ} (hd : 0 < d) (hd₁ : d ≤ 1)
    (hdM : ∀ i, ∀ ω, ∀ ω' ∈ M.possible i ω, d ≤ (M.belief i ω).weights ω') (y : Y → ℝ) {m : ℝ}
    (c : ℕ) : ∀ (S : Finset Y) (a : ℝ) (n : ℕ), S.Nonempty → Sᶜ.card ≤ c → 0 ≤ a →
      (∀ ω, m ≤ M.iteratedExpectation s y n ω) →
      (∀ ω ∈ S, m + a ≤ M.iteratedExpectation s y n ω) →
      ∃ k, n ≤ k ∧ ∀ ω, m + d ^ c * a ≤ M.iteratedExpectation s y k ω := by
  classical
  induction c with
  | zero =>
    intro S a n _ hc _ _ h
    have hS : S = Finset.univ := by simpa using hc
    exact ⟨n, le_rfl, fun ω => by simpa using h ω (by simp [hS])⟩
  | succ c ih =>
    intro S a n hS hc ha hm h
    by_cases hS' : (S : Set Y) = Set.univ
    · refine ⟨n, le_rfl, fun ω => le_trans ?_ (h ω ?_)⟩
      · have := mul_le_mul_of_nonneg_right (pow_le_one₀ (n := c + 1) hd.le hd₁) ha
        linarith
      · exact Finset.mem_coe.mp (hS' ▸ Set.mem_univ ω)
    -- Wait for the first player who cannot distinguish a state in `S` from another state.
    have hex : ∃ k, n ≤ k ∧ ∃ ω ∈ S, ¬ M.possible (s k) ω ⊆ S := by
      have : ¬ M.IsSubspace (S : Set Y) := fun h' => hS' (hY _ hS h')
      simp only [IsSubspace, not_forall] at this
      obtain ⟨ω, hω, i, hi⟩ := this
      obtain ⟨k, hk, rfl⟩ := (frequently_atTop.mp (hs i)) n
      exact ⟨k, hk, ω, hω, hi⟩
    let k := Nat.find hex
    obtain ⟨hnk, ω₀, hω₀, hk⟩ := Nat.find_spec hex
    have hwait : ∀ j, n ≤ j → j ≤ k → ∀ ω ∈ S, m + a ≤ M.iteratedExpectation s y j ω := by
      intro j hj
      induction j, hj using Nat.le_induction with
      | base => exact fun _ => h
      | succ j hj ih' =>
        intro hjk ω hω
        refine M.le_expectation fun ω' hω' => ih' (by lia) ω' ?_
        have := Nat.find_min hex (m := j) (by lia)
        push Not at this
        exact this hj ω hω hω'
    obtain ⟨ω₁, hω₁, hω₁S⟩ := Set.not_subset.mp hk
    let S' := Finset.univ.filter fun ω => ∃ ω' ∈ S, ω' ∈ M.possible (s k) ω
    have hsub : S ⊆ S' := fun ω hω => by
      simpa [S'] using ⟨ω, hω, hself _ ω⟩
    have hmem : ω₁ ∈ S' := by
      simpa [S'] using ⟨ω₀, hω₀, (possible_eq hω₁).symm ▸ hself _ ω₀⟩
    have hcard : S'ᶜ.card < Sᶜ.card := Finset.card_lt_card <| by
      refine Finset.compl_ssubset_compl.mpr ((Finset.ssubset_iff_of_subset hsub).mpr ?_)
      exact ⟨ω₁, hmem, hω₁S⟩
    obtain ⟨l, hl, h'⟩ := ih S' (d * a) (k + 1) (hS.mono hsub) (by lia) (by positivity)
      (le_iteratedExpectation (by lia) hm) fun ω hω => by
        obtain ⟨ω', hω', hp⟩ := (Finset.mem_filter.mp hω).2
        exact M.add_mul_le_expectation (le_iteratedExpectation hnk hm) ha
          (hwait k hnk le_rfl ω' hω') (hdM _ _ _ hp)
    exact ⟨l, by lia, fun ω => by rw [pow_succ, mul_assoc]; exact h' ω⟩

end Finite

/-- **Iterated expectations converge to a constant.** The beliefs need not come from a common prior.
Let the players always consider the true state possible, and let there be no smaller belief
subspace. Then it is enough that every player appears infinitely often.

Reference: Aumann & Heifetz, *Incomplete information*, in: Handbook of Game Theory 3 (2002),
Proposition 9.5, after Samet (1998). -/
theorem exists_tendsto_iteratedExpectation [Finite N] [Finite Y]
    (hself : ∀ i ω, ω ∈ M.possible i ω)
    (hY : ∀ Z : Set Y, Z.Nonempty → M.IsSubspace Z → Z = Set.univ)
    (hs : ∀ i, ∃ᶠ n in atTop, s n = i) (y : Y → ℝ) :
    ∃ c, ∀ ω, Tendsto (fun n => M.iteratedExpectation s y n ω) atTop (𝓝 c) := by
  classical
  have := Fintype.ofFinite Y
  have := Fintype.ofFinite N
  rcases isEmpty_or_nonempty Y with hE | hE
  · exact ⟨0, fun ω => hE.elim ω⟩
  -- All positive probabilities are at least `d`.
  obtain ⟨d, hd, hd₁, hdM⟩ : ∃ d : ℝ, 0 < d ∧ d ≤ 1 ∧
      ∀ i, ∀ ω, ∀ ω' ∈ M.possible i ω, d ≤ (M.belief i ω).weights ω' := by
    let T : Finset ℝ := insert 1 ((Finset.univ.image fun q : N × Y × Y =>
      (M.belief q.1 q.2.1).weights q.2.2).filter (0 < ·))
    have hT : T.Nonempty := Finset.insert_nonempty _ _
    refine ⟨T.min' hT, ?_, T.min'_le _ (Finset.mem_insert_self _ _), fun i ω ω' h => ?_⟩
    · rcases Finset.mem_insert.mp (T.min'_mem hT) with h | h
      · rw [h]; exact one_pos
      · exact (Finset.mem_filter.mp h).2
    · refine T.min'_le _ (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨?_, ?_⟩))
      · exact Finset.mem_image.mpr ⟨(i, ω, ω'), Finset.mem_univ _, rfl⟩
      · exact ((M.belief i ω).weights_nonneg ω').lt_of_ne' h
  let f (n : ℕ) := M.iteratedExpectation s y n
  let lo (n : ℕ) := ⨅ ω, f n ω
  let hi (n : ℕ) := ⨆ ω, f n ω
  have hlo (n : ℕ) (ω : Y) : lo n ≤ f n ω := ciInf_le (Set.finite_range _).bddBelow ω
  have hhi (n : ℕ) (ω : Y) : f n ω ≤ hi n := le_ciSup (Set.finite_range (f n)).bddAbove ω
  have hlo' : Monotone lo := fun n k hnk =>
    le_ciInf fun ω => le_iteratedExpectation hnk (hlo n) ω
  have hhi' : Antitone hi := fun n k hnk =>
    ciSup_le fun ω => iteratedExpectation_le hnk (hhi n) ω
  have hle (n k : ℕ) : lo n ≤ hi k := by
    obtain ⟨ω⟩ := hE
    exact (hlo' (le_max_left n k)).trans
      (((hlo _ ω).trans (hhi _ ω)).trans (hhi' (le_max_right n k)))
  have hl := tendsto_atTop_ciSup hlo' ⟨hi 0, Set.forall_mem_range.mpr fun n => hle n 0⟩
  have hh := tendsto_atTop_ciInf hhi' ⟨lo 0, Set.forall_mem_range.mpr fun n => hle 0 n⟩
  set l := ⨆ n, lo n
  set h := ⨅ n, hi n
  have hlh : h = l := by
    refine le_antisymm ?_ (le_of_tendsto_of_tendsto' hl hh fun n => hle n n)
    have hstep (n : ℕ) : lo n + d ^ Fintype.card Y * (h - l) ≤ l := by
      obtain ⟨ω, hω⟩ := exists_eq_ciSup_of_finite (f := f n)
      have h₁ : l ≤ hi n := le_of_tendsto' hl fun k => hle k n
      have h₂ : h ≤ hi n := hhi'.le_of_tendsto hh n
      have h₃ : lo n ≤ l := hlo'.ge_of_tendsto hl n
      obtain ⟨k, -, hk⟩ := exists_forall_le hself hY hs hd hd₁ hdM y (m := lo n)
        (Fintype.card Y) {ω} (hi n - lo n) n (Finset.singleton_nonempty ω)
        (Finset.card_le_univ _) (sub_nonneg.mpr (hle n n)) (hlo n) fun ω' hω' => by
          rw [Finset.mem_singleton.mp hω', add_sub_cancel]
          exact hω.ge
      calc lo n + d ^ Fintype.card Y * (h - l) ≤ lo n + d ^ Fintype.card Y * (hi n - lo n) := by
            gcongr
        _ ≤ lo k := le_ciInf hk
        _ ≤ l := hlo'.ge_of_tendsto hl k
    have := le_of_tendsto' (hl.add_const (d ^ Fintype.card Y * (h - l))) hstep
    have h₁ : d ^ Fintype.card Y * (h - l) ≤ 0 := by linarith
    have := nonpos_of_mul_nonpos_right h₁ (pow_pos hd _)
    linarith
  exact ⟨l, fun ω => tendsto_of_tendsto_of_tendsto_of_le_of_le hl (hlh ▸ hh)
    (fun n => hlo n ω) fun n => hhi n ω⟩

variable {M} in
/-- With a common prior `p`, the limit is the expectation for `p`. So it does not depend on the
order of the players.

Reference: Aumann & Heifetz, *Incomplete information*, in: Handbook of Game Theory 3 (2002),
Proposition 9.5, after Samet (1998). -/
theorem IsConsistent.tendsto_iteratedExpectation [Finite N] [Finite Y] (h : M.IsConsistent p)
    (hself : ∀ i ω, ω ∈ M.possible i ω)
    (hY : ∀ Z : Set Y, Z.Nonempty → M.IsSubspace Z → Z = Set.univ)
    (hs : ∀ i, ∃ᶠ n in atTop, s n = i) (y : Y → ℝ) (ω : Y) :
    Tendsto (fun n => M.iteratedExpectation s y n ω) atTop (𝓝 (p.iConvexComb y)) := by
  have := Fintype.ofFinite Y
  obtain ⟨c, hc⟩ := M.exists_tendsto_iteratedExpectation hself hY hs y
  have h₁ : Tendsto (fun n => p.iConvexComb (M.iteratedExpectation s y n)) atTop (𝓝 c) := by
    simp only [iConvexComb_eq_univ_sum]
    have := tendsto_finsetSum Finset.univ fun ω _ => (hc ω).const_mul (p.weights ω)
    rwa [← Finset.sum_mul, StdSimplex.total_of_fintype, one_mul] at this
  simp only [h.iConvexComb_iteratedExpectation] at h₁
  exact tendsto_nhds_unique tendsto_const_nhds h₁ ▸ hc ω

/-- Let the iterated expectations for one order of the players converge. If the limit for `y` is
also the limit for the expectation of any player of `y`, then there is a common prior. -/
theorem exists_isConsistent_of_tendsto [Finite Y] [Nonempty Y] (s : ℕ → N)
    (h : ∀ y : Y → ℝ, ∃ c, ∀ ω, Tendsto (fun n => M.iteratedExpectation s y n ω) atTop (𝓝 c) ∧
      ∀ i, Tendsto (fun n => M.iteratedExpectation s (M.expectation i y) n ω) atTop (𝓝 c)) :
    ∃ p, M.IsConsistent p := by
  classical
  have := Fintype.ofFinite Y
  let ω₀ := Classical.arbitrary Y
  choose L hL using h
  let e (ω : Y) : Y → ℝ := Pi.single ω 1
  have hsum (y : Y → ℝ) (n : ℕ) (ω : Y) : M.iteratedExpectation s y n ω =
      ∑ ω', y ω' * M.iteratedExpectation s (e ω') n ω := by
    induction n generalizing ω with
    | zero => simp [iteratedExpectation, e, Pi.single_apply]
    | succ n ih =>
      simp only [iteratedExpectation, expectation_eq]
      simp only [ih, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hlin (y : Y → ℝ) (c : ℝ)
      (hc : Tendsto (fun n => M.iteratedExpectation s y n ω₀) atTop (𝓝 c)) :
      ∑ ω', y ω' * L (e ω') = c := by
    refine tendsto_nhds_unique ?_ hc
    simp only [hsum y]
    exact tendsto_finsetSum _ fun ω' _ => ((hL (e ω') ω₀).1).const_mul _
  have hpos (ω : Y) : 0 ≤ L (e ω) := by
    refine ge_of_tendsto' (hL (e ω) ω₀).1 fun n =>
      le_iteratedExpectation (Nat.zero_le n) (fun ω' => ?_) ω₀
    simp only [iteratedExpectation, e, Pi.single_apply]
    split_ifs <;> simp
  have hone : ∑ ω, L (e ω) = 1 := by
    have h₁ := hlin (fun _ => 1) 1 (tendsto_const_nhds.congr fun n => ?_)
    · simpa using h₁
    · exact le_antisymm (le_iteratedExpectation (Nat.zero_le n) (fun _ => le_rfl) ω₀)
        (iteratedExpectation_le (Nat.zero_le n) (fun _ => le_rfl) ω₀)
  let p : StdSimplex ℝ Y := ⟨Finsupp.equivFunOnFinite.symm fun ω => L (e ω), hpos, by
    rw [Finsupp.sum_fintype _ _ fun _ => rfl]
    exact hone⟩
  refine ⟨p, fun i => StdSimplex.weights_inj.mp (Finsupp.ext fun ω' => ?_)⟩
  rw [weights_iConvexComb_apply, iConvexComb_eq_univ_sum]
  refine Eq.trans (Finset.sum_congr rfl fun ω _ => ?_)
    (hlin (M.expectation i (e ω')) _ ((hL (e ω') ω₀).2 i))
  rw [expectation_eq]
  simp [e, p, Pi.single_apply, mul_comm]

/-- **There is a common prior if and only if the limit of the iterated expectations never depends on
the order of the players.** Every player must appear infinitely often.

Reference: Aumann & Heifetz, *Incomplete information*, in: Handbook of Game Theory 3 (2002),
Proposition 9.5, after Samet (1998). -/
theorem exists_isConsistent_iff_tendsto [Finite N] [Nonempty N] [Finite Y] [Nonempty Y]
    (hself : ∀ i ω, ω ∈ M.possible i ω)
    (hY : ∀ Z : Set Y, Z.Nonempty → M.IsSubspace Z → Z = Set.univ) :
    (∃ p, M.IsConsistent p) ↔ ∀ y : Y → ℝ, ∃ c, ∀ s : ℕ → N, (∀ i, ∃ᶠ n in atTop, s n = i) →
      ∀ ω, Tendsto (fun n => M.iteratedExpectation s y n ω) atTop (𝓝 c) := by
  refine ⟨fun ⟨p, hp⟩ y => ⟨_, fun s hs ω => hp.tendsto_iteratedExpectation hself hY hs y ω⟩,
    fun h => ?_⟩
  -- In this order, each player appears infinitely often.
  obtain ⟨e, he⟩ := exists_surjective_nat N
  let s (n : ℕ) : N := e n.unpair.1
  have hs (i : N) : ∃ᶠ n in atTop, s n = i := by
    obtain ⟨k, rfl⟩ := he i
    refine frequently_atTop.mpr fun n => ⟨Nat.pair k n, Nat.right_le_pair k n, ?_⟩
    simp [s]
  refine M.exists_isConsistent_of_tendsto s fun y => ?_
  obtain ⟨c, hc⟩ := h y
  refine ⟨c, fun ω => ⟨hc s hs ω, fun i => ?_⟩⟩
  have h₁ := (tendsto_add_atTop_iff_nat 1).mpr
    (hc (fun n => Nat.casesOn n i s) (fun j => ?_) ω)
  · simp only [iteratedExpectation_succ] at h₁
    exact h₁
  · refine frequently_atTop.mpr fun n => ?_
    obtain ⟨k, hk, h'⟩ := frequently_atTop.mp (hs j) n
    exact ⟨k + 1, by lia, h'⟩

/-- Two players take turns, and player `i` begins. -/
@[expose]
def takeTurns (i : Fin 2) (n : ℕ) : Fin 2 := if Even n then i else 1 - i

/-- If two players take turns, then both appear infinitely often. -/
theorem frequently_takeTurns (i j : Fin 2) : ∃ᶠ n in atTop, takeTurns i n = j := by
  refine frequently_atTop.mpr fun n => ?_
  by_cases h : j = i
  · exact ⟨2 * n, by lia, by simp [takeTurns, h]⟩
  · refine ⟨2 * n + 1, by lia, ?_⟩
    simp only [takeTurns, Nat.not_even_bit1, ite_false]
    lia

/-- **For two players who take turns, it only matters who begins.** There is a common prior if and
only if this never changes the limit.

Reference: Aumann & Heifetz, *Incomplete information*, in: Handbook of Game Theory 3 (2002),
Proposition 9.5, after Samet (1998). -/
theorem exists_isConsistent_iff_tendsto_takeTurns [Finite Y] [Nonempty Y]
    (M : BeliefSpace (Fin 2) Y) (hself : ∀ i ω, ω ∈ M.possible i ω)
    (hY : ∀ Z : Set Y, Z.Nonempty → M.IsSubspace Z → Z = Set.univ) :
    (∃ p, M.IsConsistent p) ↔ ∀ y : Y → ℝ, ∃ c, ∀ i ω,
      Tendsto (fun n => M.iteratedExpectation (takeTurns i) y n ω) atTop (𝓝 c) := by
  refine ⟨fun ⟨p, hp⟩ y => ⟨_, fun i ω =>
    hp.tendsto_iteratedExpectation hself hY (frequently_takeTurns i) y ω⟩, fun h => ?_⟩
  refine M.exists_isConsistent_of_tendsto (takeTurns 0) fun y => ?_
  obtain ⟨c, hc⟩ := h y
  have hnext (i : Fin 2) : (fun k => takeTurns i (k + 1)) = takeTurns (1 - i) := by
    funext k
    by_cases hk : Even k <;> simp [takeTurns, hk, Nat.even_add_one]
  have h₁ (ω : Y) := (tendsto_add_atTop_iff_nat 1).mpr (hc 1 ω)
  simp only [iteratedExpectation_succ, hnext] at h₁
  refine ⟨c, fun ω => ⟨hc 0 ω, fun i => ?_⟩⟩
  fin_cases i
  · -- The first player knows their own expectation.
    refine (tendsto_add_atTop_iff_nat 1).mp ?_
    have h₂ := (tendsto_add_atTop_iff_nat 1).mpr (hc 0 ω)
    simp only [iteratedExpectation_succ] at h₂ ⊢
    simpa [takeTurns, expectation_expectation] using h₂
  · simpa [takeTurns] using h₁ ω

end

end GameTheoryLib.BeliefSpace
