module

public import GameTheoryLib.NormalForm.AdditiveIntegral

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Savage's theorem for all acts

A player compares acts, which give an outcome in each state. In
`GameTheoryLib.NormalForm.SavageUtility`, Savage's conditions `P1` to `P6` lead to probabilities and
utilities for the acts with finitely many outcomes. Here we add the condition `P7`
(`IsDominancePreference`). It compares an act with the single outcomes of another act. Then the
utility function is bounded, and the player compares all acts by their expected utility
(`IsSavagePreference.exists_meanValue`).

The probability is additive for finitely many events only. So the expected utility is the
`GameTheoryLib.meanValue`, and not an integral of measure theory.

**The proof.** If there were outcomes with larger and larger utilities, then there would be an act
that is better than each outcome. By `P7`, no act would be better than this one. But it gets better
if we improve one of its outcomes. For the theorem, compare an act `f` with acts that have finitely
many outcomes. Where `f` has room below its outcomes, `P7` gives a slightly worse act. The difficult
part is an event in which all outcomes of `f` are nearly as bad as possible
(`RepresentsSimpleActs.not_better_of_worst`). There we divide the event into two parts and improve
`f` in one of them. By `P7`, the result is at least as good as one of the outcomes of `f`.

Reference: Fishburn, *Utility and Subjective Probability*, in: *Handbook of Game Theory* 2 (1994),
ch. 39, §7, Theorem 7.1, after Savage (1954) and Fishburn (1970).
-/

namespace GameTheoryLib

public section

open Set

variable {S X : Type*}

/-- In the event `A`, the act `f` is better than `g`, whatever happens in the other states. -/
@[expose] def BetterIn (P : (S → X) → (S → X) → Prop) (A : Set S) (f g : S → X) : Prop :=
  ∀ k, P (splice A f k) (splice A g k)

/-- Savage's condition P7. Let `f` be better in the event `A` than each single outcome of `g` in
`A`. Then `g` is not better than `f` in `A`. The same holds if each outcome of `f` in `A` is better
than `g`.

Reference: Fishburn, *Utility and Subjective Probability* (1994), §7, P7. -/
structure IsDominancePreference (P : (S → X) → (S → X) → Prop) : Prop where
  /-- The act `f` is better than each outcome of `g`. -/
  left : ∀ {A : Set S} {f g}, (∀ s ∈ A, BetterIn P A f fun _ => g s) →
    ∀ k, ¬ P (splice A g k) (splice A f k)
  /-- Each outcome of `f` is better than `g`. -/
  right : ∀ {A : Set S} {f g}, (∀ s ∈ A, BetterIn P A (fun _ => f s) g) →
    ∀ k, ¬ P (splice A g k) (splice A f k)

/-! ### The proof -/

/-- What the proof of Savage's theorem uses about the preference `P`, the probability `π` and the
utility `u`. They describe the choices between acts with finitely many outcomes (`simple`). All
these conditions also hold for the opposite preference and the utility `-u`. -/
structure RepresentsSimpleActs (P : (S → X) → (S → X) → Prop) (π : Set S → ℝ) (u : X → ℝ) :
    Prop where
  /-- The probability is additive. -/
  prob : IsAdditiveProbability π
  /-- Each event has parts with all smaller probabilities. -/
  divide : ∀ A c, 0 ≤ c → c ≤ 1 → ∃ B ⊆ A, π B = c * π A
  /-- P1, first part. -/
  asymm : ∀ {f g}, P f g → ¬ P g f
  /-- P1, second part. -/
  negTrans : ∀ {f h} (g), P f h → P f g ∨ P g h
  /-- P2. -/
  sureThing : ∀ {A : Set S} {f g f' g'}, EqOn f f' A → EqOn g g' A → EqOn f g Aᶜ → EqOn f' g' Aᶜ →
    P f g → P f' g'
  /-- Events with the probability zero do not matter. -/
  null : ∀ {A : Set S} {f g}, π A = 0 → EqOn f g Aᶜ → ¬ P f g
  /-- P6. -/
  small : ∀ {f g}, P f g → ∀ x, ∃ T : Set (Set S), T.Finite ∧ T.PairwiseDisjoint id ∧
    ⋃₀ T = univ ∧ ∀ C ∈ T, P (splice C (fun _ => x) f) g ∧ P f (splice C (fun _ => x) g)
  /-- The utility function is not constant. -/
  nontrivial : ∃ x y, u y < u x
  /-- P7. -/
  dominance : IsDominancePreference P
  /-- Acts with finitely many outcomes are compared by their expected utility. -/
  simple : ∀ f g : S → X, (range f).Finite → (range g).Finite →
    (P f g ↔ actUtility π u g < actUtility π u f)

namespace RepresentsSimpleActs

variable {P : (S → X) → (S → X) → Prop} {π : Set S → ℝ} {u : X → ℝ} (h : RepresentsSimpleActs P π u)
  {f g k q : S → X} {x y z : X} {A B C : Set S}

include h

private theorem neg : RepresentsSimpleActs (fun f g => P g f) π fun x => -u x where
  prob := h.prob
  divide := h.divide
  asymm := h.asymm
  negTrans g h' := (h.negTrans g h').symm
  sureThing h₁ h₂ h₃ h₄ h' := h.sureThing h₂ h₁ h₃.symm h₄.symm h'
  null h₁ h₂ := h.null h₁ h₂.symm
  small h' x := by
    obtain ⟨T, hT, hTd, hT', hTC⟩ := h.small h' x
    exact ⟨T, hT, hTd, hT', fun C hC => (hTC C hC).symm⟩
  nontrivial := by
    obtain ⟨x, y, hxy⟩ := h.nontrivial
    exact ⟨y, x, neg_lt_neg hxy⟩
  dominance := ⟨fun h' k => h.dominance.right h' k, fun h' k => h.dominance.left h' k⟩
  simple f g hf hg := by
    have hneg (f : S → X) (hf : (range f).Finite) :
        actUtility π (fun x => -u x) f = -actUtility π u f := by
      have := actUtility_mul_add h.prob (u := u) hf (-1) 0
      simpa only [neg_one_mul, add_zero] using this
    rw [hneg f hf, hneg g hg, neg_lt_neg_iff]
    exact h.simple g f hg hf

private theorem trans (h₁ : ¬ P f g) (h₂ : ¬ P g k) : ¬ P f k := fun h' =>
  (h.negTrans g h').elim h₁ h₂

private theorem le_refl (f : S → X) : ¬ P f f := fun h' => h.asymm h' h'

private theorem sure_iff {f g f' g' : S → X} (h₁ : EqOn f f' A) (h₂ : EqOn g g' A)
    (h₃ : EqOn f g Aᶜ) (h₄ : EqOn f' g' Aᶜ) : P f g ↔ P f' g' :=
  ⟨h.sureThing h₁ h₂ h₃ h₄, h.sureThing h₁.symm h₂.symm h₄ h₃⟩

private theorem splice_iff (A : Set S) (f g k k' : S → X) :
    P (splice A f k) (splice A g k) ↔ P (splice A f k') (splice A g k') :=
  h.sure_iff (A := A) (fun s hs => by rw [splice_of_mem hs, splice_of_mem hs])
    (fun s hs => by rw [splice_of_mem hs, splice_of_mem hs])
    (fun s hs => by rw [splice_of_notMem hs, splice_of_notMem hs])
    fun s hs => by rw [splice_of_notMem hs, splice_of_notMem hs]

/-! #### The expected utility -/

private theorem value_simple (hf : (range f).Finite) :
    meanValue π (fun s => u (f s)) = actUtility π u f := by
  rw [h.prob.meanValue_eq ((hf.image u).subset (range_subset_iff.2 fun s =>
    mem_image_of_mem u (mem_range_self s))), h.prob.actUtility_id hf]

private theorem simple_iff (hf : (range f).Finite) (hg : (range g).Finite) :
    P f g ↔ meanValue π (fun s => u (g s)) < meanValue π fun s => u (f s) := by
  rw [h.value_simple hf, h.value_simple hg]
  exact h.simple f g hf hg

/-- Two acts with finitely many outcomes can be compared in each event. -/
private theorem splice_iff_part (hf : (range f).Finite) (hg : (range g).Finite) (A : Set S)
    (k : S → X) : P (splice A f k) (splice A g k) ↔ eventUtility π u A g < eventUtility π u A f :=
        by
  obtain ⟨y, -, -⟩ := h.nontrivial
  have hy : (range fun _ : S => y).Finite := finite_range_const
  rw [h.splice_iff A f g k fun _ => y, h.simple_iff (finite_range_splice hf hy)
    (finite_range_splice hg hy),
    h.prob.meanValue_splice (IsBoundedFunction.comp_of_finite u hf)
      (IsBoundedFunction.comp_of_finite u hy),
    h.prob.meanValue_splice (IsBoundedFunction.comp_of_finite u hg)
      (IsBoundedFunction.comp_of_finite u hy), add_lt_add_iff_right]

private theorem betterIn_const (hA : 0 < π A) (hyx : u y < u x) :
    BetterIn P A (fun _ => x) fun _ => y := fun k => by
  rw [h.splice_iff_part finite_range_const finite_range_const, h.prob.eventUtility_const,
    h.prob.eventUtility_const]
  exact mul_lt_mul_of_pos_left hyx hA

/-! #### The utility function is bounded -/

private theorem bddAbove : ∃ M, ∀ x, u x ≤ M := by
  by_contra! hM
  obtain ⟨y, -, -⟩ := h.nontrivial
  obtain ⟨i, hi⟩ := h.prob.exists_index h.divide
  choose x hx using fun n : ℕ => hM (u y + (n + 1) / π (i ⁻¹' {n}))
  have hxy (n) : u y < u (x n) := by
    have : 0 < (n + 1 : ℝ) / π (i ⁻¹' {n}) := div_pos (by positivity) (hi n)
    linarith [hx n]
  have hbetter (w : X) : P (fun s => x (i s)) fun _ => w := by
    obtain ⟨n, hn⟩ := exists_nat_gt (u w - u y)
    have h₁ : P (bet (x n) (i ⁻¹' {n}) y) fun _ => w := by
      rw [h.simple _ _ (finite_range_bet _ _ _) finite_range_const, actUtility_const h.prob,
        actUtility_bet h.prob]
      have := (div_lt_iff₀ (hi n)).1 (lt_sub_iff_add_lt'.2 (hx n))
      linarith
    have h₂ : ¬ P (bet (x n) (i ⁻¹' {n}) y) fun s => x (i s) := by
      have := h.dominance.right (A := (i ⁻¹' {n})ᶜ) (f := fun s => x (i s)) (g := fun _ => y)
        (fun s _ => ?_) fun _ => x n
      · convert this using 2
        · ext s
          by_cases hs : s ∈ i ⁻¹' {n}
          · rw [bet, splice_of_mem hs, splice_of_notMem (not_not.2 hs)]
          · rw [bet, splice_of_notMem hs, splice_of_mem hs]
        · ext s
          by_cases hs : s ∈ i ⁻¹' {n}
          · rw [splice_of_notMem (not_not.2 hs), show i s = n from hs]
          · rw [splice_of_mem hs]
      · exact h.betterIn_const ((hi (n + 1)).trans_le (h.prob.mono fun s hs h' => by
          have h₁ : i s = n + 1 := hs
          have h₂ : i s = n := h'
          omega)) (hxy _)
    exact (h.negTrans _ h₁).resolve_left h₂
  obtain ⟨z, hz⟩ := hM (u (x 0))
  have huniv (f k : S → X) : splice univ f k = f := funext fun s => splice_of_mem (mem_univ s)
  have h₁ := h.dominance.left (A := univ) (f := fun s => x (i s))
    (g := splice (i ⁻¹' {0}) (fun _ => z) fun s => x (i s)) (fun s _ k => by
      rw [huniv, huniv]
      exact hbetter _) fun _ => y
  rw [huniv, huniv] at h₁
  have h₂ := h.betterIn_const (hi 0) hz fun s => x (i s)
  have h₃ : splice (i ⁻¹' {0}) (fun _ => x 0) (fun s => x (i s)) = fun s => x (i s) := by
    ext s
    by_cases hs : s ∈ i ⁻¹' {0}
    · rw [splice_of_mem hs, show i s = 0 from hs]
    · rw [splice_of_notMem hs]
  rw [h₃] at h₂
  exact h₁ h₂

/-- The utility function is bounded. -/
private theorem exists_abs_le : ∃ M, ∀ x, |u x| ≤ M := by
  obtain ⟨M, hM⟩ := h.bddAbove
  obtain ⟨N, hN⟩ := h.neg.bddAbove
  exact ⟨max M N, fun x => abs_le'.2 ⟨(hM x).trans (le_max_left _ _),
    (hN x).trans (le_max_right _ _)⟩⟩

private theorem isBounded (f : S → X) : IsBoundedFunction fun s => u (f s) := by
  obtain ⟨M, hM⟩ := h.exists_abs_le
  exact ⟨M, fun s => hM (f s)⟩

/-! #### Comparisons in an event -/

omit h in
/-- In the event `A`, the act `g` is not better than `f`. -/
private def LeIn (P : (S → X) → (S → X) → Prop) (A : Set S) (g f : S → X) : Prop :=
  ∀ k, ¬ P (splice A g k) (splice A f k)

private theorem LeIn.union (hd : Disjoint A B) (hA : LeIn P A g f) (hB : LeIn P B g f) :
    LeIn P (A ∪ B) g f := fun k => by
  have e₁ : splice A g (splice (A ∪ B) g k) = splice (A ∪ B) g k := by
    ext s
    by_cases hs : s ∈ A <;> simp [splice, hs]
  have e₂ : splice A f (splice (A ∪ B) g k) = splice B g (splice (A ∪ B) f k) := by
    ext s
    by_cases hs : s ∈ A
    · simp [splice, hs, Set.disjoint_left.1 hd hs]
    · by_cases hs' : s ∈ B <;> simp [splice, hs, hs']
  have e₃ : splice B f (splice (A ∪ B) f k) = splice (A ∪ B) f k := by
    ext s
    by_cases hs : s ∈ B <;> simp [splice, hs]
  have h₁ := hA (splice (A ∪ B) g k)
  have h₂ := hB (splice (A ∪ B) f k)
  rw [e₁, e₂] at h₁
  rw [e₃] at h₂
  exact h.trans h₁ h₂

omit h in
private theorem LeIn.congr (hA : LeIn P A g f) (hgk : EqOn g k A) : LeIn P A k f := fun m => by
  have : splice A k m = splice A g m := by
    ext s
    by_cases hs : s ∈ A
    · rw [splice_of_mem hs, splice_of_mem hs, hgk hs]
    · rw [splice_of_notMem hs, splice_of_notMem hs]
  rw [this]
  exact hA m

private theorem leIn_of_null (hA : π A = 0) : LeIn P A g f := fun k =>
  h.null hA fun s hs => by rw [splice_of_notMem hs, splice_of_notMem hs]

/-! #### Approximation from below -/

/-- Where an act is better than `y`, there is a slightly worse act with finitely many outcomes. Here
we only look at outcomes that are not much better than `y`. -/
private theorem exists_approx_step (f : S → X) (y : X) {ε : ℝ} (hε : 0 < ε) (n : ℕ) :
    ∃ k : S → X, (range k).Finite ∧
      LeIn P {s | u y < u (f s) ∧ u (f s) ≤ u y + n * ε} k f ∧
      eventUtility π u {s | u y < u (f s) ∧ u (f s) ≤ u y + n * ε} f ≤
        eventUtility π u {s | u y < u (f s) ∧ u (f s) ≤ u y + n * ε} k +
          π {s | u y < u (f s) ∧ u (f s) ≤ u y + n * ε} * ε := by
  induction n with
  | zero =>
    have hempty : {s | u y < u (f s) ∧ u (f s) ≤ u y + (0 : ℕ) * ε} = ∅ :=
      eq_empty_of_forall_notMem fun s hs => by
        have h₁ := hs.1
        have h₂ := hs.2
        rw [Nat.cast_zero, zero_mul, add_zero] at h₂
        exact h₁.not_ge h₂
    rw [hempty]
    refine ⟨fun _ => y, finite_range_const, h.leIn_of_null h.prob.empty, ?_⟩
    rw [h.prob.empty, zero_mul, add_zero, eventUtility_congr (g := fun _ => y) (eqOn_empty _ _)]
  | succ n ih =>
    obtain ⟨k, hk, hkf, hkε⟩ := ih
    set A : Set S := {s | u y < u (f s) ∧ u (f s) ≤ u y + n * ε}
    set L : Set S := {s | u y + n * ε < u (f s) ∧ u (f s) ≤ u y + (n + 1 : ℕ) * ε} with hL
    have hn : 0 ≤ n * ε := by positivity
    have hunion : {s | u y < u (f s) ∧ u (f s) ≤ u y + (n + 1 : ℕ) * ε} = A ∪ L := by
      ext s
      constructor
      · rintro ⟨h₁, h₂⟩
        rcases le_or_gt (u (f s)) (u y + n * ε) with h₃ | h₃
        exacts [Or.inl ⟨h₁, h₃⟩, Or.inr ⟨h₃, h₂⟩]
      · rintro (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩)
        · refine ⟨h₁, h₂.trans ?_⟩
          push_cast
          linarith
        · exact ⟨by linarith, h₂⟩
    have hd : Disjoint A L := Set.disjoint_left.2 fun s h₁ h₂ => h₁.2.not_gt h₂.1
    obtain ⟨b, hb, hbf, hbL⟩ : ∃ b : S → X, (range b).Finite ∧ LeIn P L b f ∧
        eventUtility π u L b = π L * (u y + n * ε) := by
      rcases (h.prob.nonneg L).eq_or_lt with h₀ | h₀
      · exact ⟨fun _ => y, finite_range_const, h.leIn_of_null h₀.symm, by
          rw [h.prob.eventUtility_const, ← h₀, zero_mul, zero_mul]⟩
      · obtain ⟨t, ht⟩ : L.Nonempty := by
          by_contra! hne
          rw [hne, h.prob.empty] at h₀
          exact lt_irrefl _ h₀
        obtain ⟨B, -, hB⟩ := h.prob.exists_eventUtility_bet h.divide L (y := y) (x := f t)
          (c := u y + n * ε)
          (by linarith) ht.1.le
        refine ⟨_, finite_range_bet _ B _, fun m => h.dominance.right (fun s hs m => ?_) m, hB⟩
        rw [h.splice_iff_part finite_range_const (finite_range_bet _ _ _), hB,
          h.prob.eventUtility_const]
        exact mul_lt_mul_of_pos_left hs.1 h₀
    have hkA : EqOn k (splice L b k) A := fun s hs => by
      rw [splice_of_notMem (Set.disjoint_left.1 hd hs)]
    have hbL' : EqOn b (splice L b k) L := fun s hs => by rw [splice_of_mem hs]
    rw [hunion]
    refine ⟨splice L b k, finite_range_splice hb hk,
      LeIn.union h hd (hkf.congr hkA) (hbf.congr hbL'), ?_⟩
    rw [h.prob.eventUtility_union (h.isBounded _) hd, h.prob.eventUtility_union (h.isBounded _) hd,
      ← eventUtility_congr hkA, ← eventUtility_congr hbL', hbL,
      h.prob.union _ _ hd]
    have := h.prob.eventUtility_le (h.isBounded f) (A := L) fun s hs => hs.2
    push_cast at this
    linarith

/-- Where an act is better than `y`, there is a slightly worse act with finitely many outcomes. -/
private theorem exists_approx (f : S → X) (y : X) {ε : ℝ} (hε : 0 < ε) :
    ∃ k : S → X, (range k).Finite ∧ LeIn P {s | u y < u (f s)} k f ∧
      eventUtility π u {s | u y < u (f s)} f ≤ eventUtility π u {s | u y < u (f s)} k + ε := by
  obtain ⟨M, hM⟩ := h.bddAbove
  obtain ⟨n, hn⟩ := exists_nat_ge ((M - u y) / ε)
  rw [div_le_iff₀ hε] at hn
  have heq : {s | u y < u (f s) ∧ u (f s) ≤ u y + n * ε} = {s | u y < u (f s)} :=
    ext fun s => and_iff_left_of_imp fun _ => by linarith [hM (f s)]
  obtain ⟨k, hk, h₁, h₂⟩ := h.exists_approx_step f y hε n
  rw [heq] at h₁ h₂
  refine ⟨k, hk, h₁, h₂.trans (add_le_add_right (mul_le_of_le_one_left hε.le ?_) _)⟩
  exact (h.prob.mono (subset_univ _)).trans_eq h.prob.univ

/-! #### The worst outcomes -/

/-- If all outcomes of `f` in `C` are not better than `y`, then a slightly better act with finitely
many outcomes is better than `f` in `C`. -/
private theorem betterIn_of_le {b : S → X} {ε : ℝ} (hε : 0 < ε) (hx : u y + ε ≤ u x)
    (hC : 0 < π C) (hf : ∀ s ∈ C, u (f s) ≤ u y) (hb : (range b).Finite)
    (hbC : eventUtility π u C b = π C * (u y + ε)) : BetterIn P C b f := fun k => by
  obtain ⟨B, -, hB⟩ := h.prob.exists_eventUtility_bet (u := u) h.divide C (y := y) (x := x)
    (c := u y + ε / 2)
    (by linarith) (by linarith)
  have h₁ : ¬ P (splice C f k) (splice C (bet x B y) k) := h.dominance.left (fun s hs m => by
    rw [h.splice_iff_part (finite_range_bet _ _ _) finite_range_const, hB,
      h.prob.eventUtility_const]
    exact mul_lt_mul_of_pos_left (by linarith [hf s hs]) hC) k
  have h₂ : P (splice C b k) (splice C (bet x B y) k) := by
    rw [h.splice_iff_part hb (finite_range_bet _ _ _), hB, hbC]
    exact mul_lt_mul_of_pos_left (by linarith) hC
  exact (h.negTrans _ h₂).resolve_right h₁

/-- If `f` gets better in a part of `A`, then it gets at least as good in `A` as one of its
outcomes. Otherwise, P7 says that `f` did not get better. -/
private theorem exists_le_of_betterIn {b : S → X} (hCA : C ⊆ A) (hb : BetterIn P C b f) :
    ∃ s ∈ A, LeIn P A (fun _ => f s) (splice C b f) := by
  by_contra! hno
  have h₁ := h.dominance.right (A := A) (f := f) (g := splice C b f) (fun s hs k => by
    have := hno s hs
    unfold LeIn at this
    push Not at this
    obtain ⟨m, hm⟩ := this
    exact (h.splice_iff A _ _ m k).1 hm) f
  have h₂ := hb f
  rw [splice_self] at h₁ h₂
  have e : splice A (splice C b f) f = splice C b f := by
    ext s
    by_cases hs : s ∈ A
    · rw [splice_of_mem hs]
    · rw [splice_of_notMem hs, splice_of_notMem fun h' => hs (hCA h')]
  rw [e] at h₁
  exact h₁ h₂

/-- Let all outcomes of `f` in the event `Z` be nearly as bad as possible. Then the preference for
`f` in `Z` is also nearly as small as possible, but not smaller. -/
private theorem not_better_of_worst {Z : Set S} {i ε : ℝ} (hZ : 0 < π Z)
    (hf : ∀ s ∈ Z, u (f s) ≤ u y) (hi : ∀ x, i ≤ u x) (hε : 0 < ε) (hx : u y + ε ≤ u x)
    (hk : (range k).Finite) (hq : (range q).Finite)
    (hroom : π Zᶜ * u y ≤ eventUtility π u Zᶜ k - π Z * (u y + ε - i))
    (hle : meanValue π (fun s => u (q s)) ≤
      π Z * i + (eventUtility π u Zᶜ k - π Z * (u y + ε - i))) : ¬ P q (splice Z f k) := by
  intro hP
  obtain ⟨t, ht⟩ : Z.Nonempty := by
    by_contra! hne
    rw [hne, h.prob.empty] at hZ
    exact lt_irrefl _ hZ
  have hδ : 0 < π Z * (u y + ε - i) := mul_pos hZ (by linarith [hi y])
  -- A worse act outside of `Z`.
  obtain ⟨k', hk', hk'Z⟩ : ∃ k' : S → X, (range k').Finite ∧
      eventUtility π u Zᶜ k' = eventUtility π u Zᶜ k - π Z * (u y + ε - i) := by
    obtain ⟨_, ⟨t', rfl⟩, hmax⟩ := hk.exists_maximalFor u _ ⟨k t, mem_range_self t⟩
    have hmax' (s) : u (k s) ≤ u (k t') := by
      by_contra! hlt
      exact hlt.not_ge (hmax (mem_range_self s) hlt.le)
    have h₁ := h.prob.eventUtility_le (h.isBounded k) (A := Zᶜ) fun s _ => hmax' s
    have h₀ : 0 < π Zᶜ := by
      refine (h.prob.nonneg _).lt_of_ne fun h₀ => ?_
      rw [← h₀, zero_mul] at h₁ hroom
      linarith
    obtain ⟨B, -, hB⟩ := h.prob.exists_eventUtility_bet h.divide Zᶜ (y := y) (x := k t')
      (c := (eventUtility π u Zᶜ k - π Z * (u y + ε - i)) / π Zᶜ)
      ((le_div_iff₀ h₀).2 (by linarith)) ((div_le_iff₀ h₀).2 (by linarith))
    exact ⟨_, finite_range_bet _ B _, by rw [hB, mul_div_cancel₀ _ h₀.ne']⟩
  -- Two halves of `Z`.
  obtain ⟨C, hCZ, hC⟩ := h.divide Z (1 / 2) (by norm_num) (by norm_num)
  have hd : Disjoint C (Z \ C) := disjoint_sdiff_right
  have hR := h.prob.union C (Z \ C) hd
  rw [union_sdiff_cancel hCZ] at hR
  obtain ⟨B₁, -, hB₁⟩ := h.prob.exists_eventUtility_bet h.divide C (y := y) (x := x) (c := u y + ε)
    (by linarith) hx
  obtain ⟨B₂, -, hB₂⟩ := h.prob.exists_eventUtility_bet h.divide (Z \ C) (y := y) (x := x)
    (c := u y + ε)
    (by linarith) hx
  have hb₁ : (range (bet x B₁ y)).Finite := finite_range_bet _ _ _
  have hb₂ : (range (bet x B₂ y)).Finite := finite_range_bet _ _ _
  obtain ⟨s₁, hs₁, h₁⟩ := h.exists_le_of_betterIn hCZ (h.betterIn_of_le hε hx (by linarith)
    (fun s hs => hf s (hCZ hs)) hb₁ hB₁)
  obtain ⟨s₂, hs₂, h₂⟩ := h.exists_le_of_betterIn sdiff_subset (h.betterIn_of_le hε hx
    (by linarith) (fun s hs => hf s hs.1) hb₂ hB₂)
  generalize bet x B₁ y = b₁ at *
  generalize bet x B₂ y = b₂ at *
  have hpart : eventUtility π u Z (splice C b₁ b₂) = π Z * (u y + ε) := by
    conv_lhs => rw [← union_sdiff_cancel hCZ]
    rw [h.prob.eventUtility_union (h.isBounded _) hd, eventUtility_congr
      (A := C) fun s hs => splice_of_mem hs,
      eventUtility_congr (A := Z \ C) fun s hs => splice_of_notMem hs.2, hB₁, hB₂, hR]
    ring
  have h₃ : ¬ P (splice Z (splice C b₁ b₂) k') (splice Z (fun _ => f s₁) k) := by
    rw [h.simple_iff (finite_range_splice (finite_range_splice hb₁ hb₂) hk')
      (finite_range_splice finite_range_const hk), h.prob.meanValue_splice (h.isBounded _)
          (h.isBounded _),
      h.prob.meanValue_splice (h.isBounded _) (h.isBounded _), hpart, hk'Z,
        h.prob.eventUtility_const, not_lt]
    have := mul_le_mul_of_nonneg_left (hi (f s₁)) hZ.le
    linarith
  have h₄ := h.trans h₃ (h₁ k)
  rw [h.sure_iff (A := Cᶜ) (f' := splice Z (splice (Z \ C) b₂ f) k') (g' := splice Z f k)
    (fun s hs => by
      have hs : s ∉ C := hs
      by_cases hZ : s ∈ Z <;> simp [splice, hs, hZ])
    (fun s hs => by
      have hs : s ∉ C := hs
      by_cases hZ : s ∈ Z <;> simp [splice, hs, hZ])
    (fun s hs => by
      have hs := not_not.1 hs
      simp [splice, hs, hCZ hs])
    (fun s hs => by
      have hs := not_not.1 hs
      simp [splice, hs, hCZ hs])] at h₄
  have h₅ : ¬ P q (splice Z (fun _ => f s₂) k') := by
    rw [h.simple_iff hq (finite_range_splice finite_range_const hk'),
      h.prob.meanValue_splice (h.isBounded _) (h.isBounded _), hk'Z, h.prob.eventUtility_const,
        not_lt]
    have := mul_le_mul_of_nonneg_left (hi (f s₂)) hZ.le
    linarith
  exact h.trans h₅ (h.trans (h₂ k') h₄) hP

/-! #### All acts -/

/-- An act with finitely many outcomes and a smaller expected utility is not better. -/
private theorem not_better_of_lt (hq : (range q).Finite)
    (hlt : meanValue π (fun s => u (q s)) < meanValue π fun s => u (f s)) : ¬ P q f := by
  intro hP
  obtain ⟨M, hM⟩ := h.exists_abs_le
  obtain ⟨a, b, hab⟩ := h.nontrivial
  have hbdd : BddBelow (range u) := ⟨-M, by rintro _ ⟨x, rfl⟩; exact (abs_le.1 (hM x)).1⟩
  have : Nonempty X := ⟨a⟩
  have hi (x) : sInf (range u) ≤ u x := csInf_le hbdd (mem_range_self x)
  set i := sInf (range u)
  obtain ⟨ε, hε, hε₁, hε₂⟩ : ∃ ε > 0, 5 * ε ≤
      meanValue π (fun s => u (f s)) - meanValue π (fun s => u (q s)) ∧ 2 * ε ≤ u a - u b :=
    ⟨min ((meanValue π (fun s => u (f s)) - meanValue π (fun s => u (q s))) / 5) ((u a - u b) / 2),
      lt_min (by linarith) (by linarith),
      by linarith [min_le_left ((meanValue π (fun s => u (f s)) -
        meanValue π (fun s => u (q s))) / 5) ((u a - u b) / 2)],
      by linarith [min_le_right ((meanValue π (fun s => u (f s)) -
        meanValue π (fun s => u (q s))) / 5) ((u a - u b) / 2)]⟩
  obtain ⟨_, ⟨y, rfl⟩, hy⟩ := exists_lt_of_csInf_lt (range_nonempty u) (lt_add_of_pos_right i hε)
  obtain ⟨k, hk, hkf, hkε⟩ := h.exists_approx f y hε
  set A : Set S := {s | u y < u (f s)}
  have hA := h.prob.union A Aᶜ disjoint_compl_right
  rw [union_compl_self, h.prob.univ] at hA
  have hsum := h.prob.meanValue_eq_eventUtility_add (h.isBounded f) A
  have hZ := h.prob.eventUtility_le (h.isBounded f) (A := Aᶜ) (c := u y) fun s hs => not_lt.1 hs
  have hqi : i ≤ meanValue π fun s => u (q s) := by
    rw [← h.prob.meanValue_const i]
    exact h.prob.meanValue_mono ⟨|i|, fun _ => le_rfl⟩ (h.isBounded q) fun s => hi _
  have hP' : P q (splice Aᶜ f k) := by
    refine (h.negTrans _ hP).resolve_right ?_
    have := hkf f
    rw [splice_self] at this
    have e : splice Aᶜ f k = splice A k f := by
      ext s
      by_cases hs : s ∈ A
      · rw [splice_of_mem hs, splice_of_notMem (not_not.2 hs)]
      · rw [splice_of_notMem hs, splice_of_mem (show s ∈ Aᶜ from hs)]
    rwa [e]
  have hyi : π Aᶜ * u y ≤ π Aᶜ * i + π Aᶜ * ε := by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left hy.le (h.prob.nonneg _)
  have hA₁ : π Aᶜ * ε ≤ ε := mul_le_of_le_one_left hε.le (by linarith [h.prob.nonneg A])
  have hA₂ : π A * u y ≤ π A * i + ε := by
    have h₁ := mul_le_mul_of_nonneg_left hy.le (h.prob.nonneg A)
    have h₂ : π A * ε ≤ ε := mul_le_of_le_one_left hε.le (by linarith [h.prob.nonneg Aᶜ])
    linarith
  have hAi : π A * i + π Aᶜ * i = i := by rw [← add_mul, ← hA, one_mul]
  rcases (h.prob.nonneg Aᶜ).eq_or_lt with h₀ | h₀
  · have h₁ : P q k := by
      refine (h.negTrans _ hP').resolve_right (h.null h₀.symm fun s hs => ?_)
      rw [splice_of_notMem hs]
    rw [h.simple_iff hq hk, h.prob.meanValue_eq_eventUtility_add (h.isBounded k) A] at h₁
    have h₂ : 0 ≤ eventUtility π u Aᶜ k := by
      have := h.prob.le_meanValue_indicator (h.isBounded k) (A := Aᶜ) (c := i) fun s _ => hi _
      rwa [← h₀, zero_mul] at this
    rw [← h₀, zero_mul] at hZ
    linarith
  · refine h.not_better_of_worst h₀ (fun s hs => not_lt.1 hs) hi hε (x := a) ?_ hk hq ?_ ?_ hP'
    · linarith [hi b]
    · rw [compl_compl, mul_sub, mul_add]
      linarith
    · rw [compl_compl, mul_sub, mul_add]
      linarith

private theorem better_of_lt (hlt : meanValue π (fun s => u (g s)) < meanValue π fun s => u (f s)) :
    P f g := by
  obtain ⟨c, hc₁, hc₂⟩ := exists_between hlt
  obtain ⟨d, hd₁, hd₂⟩ := exists_between hc₂
  have hbelow : ∃ y, u y ≤ c := by
    by_contra! hno
    have := h.prob.meanValue_mono ⟨|c|, fun _ => le_rfl⟩ (h.isBounded g) fun s => (hno (g s)).le
    rw [h.prob.meanValue_const] at this
    linarith
  have habove : ∃ x, d ≤ u x := by
    by_contra! hno
    have := h.prob.meanValue_mono (h.isBounded f) ⟨|d|, fun _ => le_rfl⟩ fun s => (hno (f s)).le
    rw [h.prob.meanValue_const] at this
    linarith
  obtain ⟨y, hy⟩ := hbelow
  obtain ⟨x, hx⟩ := habove
  have hbet {c : ℝ} (h₁ : u y ≤ c) (h₂ : c ≤ u x) : ∃ q : S → X, (range q).Finite ∧
      meanValue π (fun s => u (q s)) = c := by
    obtain ⟨B, -, hB⟩ := h.prob.exists_eventUtility_bet h.divide univ h₁ h₂
    refine ⟨_, finite_range_bet x B y, ?_⟩
    rw [eventUtility, indicator_univ, h.prob.univ, one_mul] at hB
    exact hB
  obtain ⟨q, hq, hqc⟩ := hbet hy (by linarith)
  obtain ⟨q', hq', hqd⟩ := hbet (by linarith) hx
  have h₁ : ¬ P q' f := h.not_better_of_lt hq' (by rwa [hqd])
  have h₂ : ¬ P g q := h.neg.not_better_of_lt (q := q) (f := g) hq (by
    rw [h.prob.meanValue_neg (h.isBounded q), h.prob.meanValue_neg (h.isBounded g), hqc]
    exact neg_lt_neg hc₁)
  have h₃ : P q' q := by rwa [h.simple_iff hq' hq, hqc, hqd]
  exact (h.negTrans _ ((h.negTrans _ h₃).resolve_left h₁)).resolve_right h₂

private theorem not_eq_of_better (hP : P f g) (hx : meanValue π (fun s => u (g s)) < u x) :
    meanValue π (fun s => u (f s)) ≠ meanValue π fun s => u (g s) := by
  intro heq
  obtain ⟨T, hT, hTd, hT', hTC⟩ := h.small hP x
  obtain ⟨C, hC, hlt⟩ := h.prob.exists_eventUtility_lt (h.isBounded g) hT hTd hT' hx
  refine h.asymm (hTC C hC).2 (h.better_of_lt ?_)
  rw [heq, h.prob.meanValue_splice (h.isBounded _) (h.isBounded g), h.prob.eventUtility_const,
    h.prob.meanValue_eq_eventUtility_add (h.isBounded g) C]
  linarith

/-- The player compares all acts by their expected utility. -/
private theorem better_iff :
    P f g ↔ meanValue π (fun s => u (g s)) < meanValue π fun s => u (f s) := by
  refine ⟨fun hP => ?_, h.better_of_lt⟩
  by_contra! hle
  rcases hle.lt_or_eq with hlt | heq
  · exact h.asymm hP (h.better_of_lt hlt)
  obtain ⟨a, b, hab⟩ := h.nontrivial
  rcases lt_or_ge (meanValue π fun s => u (g s)) (u a) with ha | ha
  · exact h.not_eq_of_better hP ha heq
  · refine h.neg.not_eq_of_better (f := g) (g := f) (x := b) hP ?_ ?_
    · rw [h.prob.meanValue_neg (h.isBounded f), heq]
      exact neg_lt_neg (hab.trans_le ha)
    · rw [h.prob.meanValue_neg (h.isBounded f), h.prob.meanValue_neg (h.isBounded g), heq]

end RepresentsSimpleActs

/-- **Savage's theorem.** If a preference over acts satisfies Savage's conditions `P1` to `P7`, then
there are a probability and a bounded utility function such that the player always prefers the act
with the larger expected utility. The acts can have infinitely many outcomes.

Reference: Fishburn, *Utility and Subjective Probability* (1994), Theorem 7.1. -/
theorem IsSavagePreference.exists_meanValue {P : (S → X) → (S → X) → Prop}
    (h : IsSavagePreference P) (h₇ : IsDominancePreference P) :
    ∃ (π : Set S → ℝ) (u : X → ℝ), IsAdditiveProbability π ∧
      (∀ A c, 0 ≤ c → c ≤ 1 → ∃ B ⊆ A, π B = c * π A) ∧ (∃ M, ∀ x, |u x| ≤ M) ∧
      ∀ f g, P f g ↔ meanValue π (fun s => u (g s)) < meanValue π fun s => u (f s) := by
  obtain ⟨π, u, hπ, hdiv, hu⟩ := h.exists_actUtility
  have hconst (x y : X) : P (fun _ => x) (fun _ => y) ↔ u y < u x := by
    rw [hu _ _ finite_range_const finite_range_const, actUtility_const hπ, actUtility_const hπ]
  have hP (x y : X) (hxy : P (fun _ => x) fun _ => y) (A B : Set S) :
      P (bet x A y) (bet x B y) ↔ π B < π A := by
    have h₀ : 0 < u x - u y := sub_pos.2 ((hconst x y).1 hxy)
    rw [hu _ _ (finite_range_bet _ _ _) (finite_range_bet _ _ _), actUtility_bet hπ,
      actUtility_bet hπ, ← mul_lt_mul_iff_left₀ (b := π B) h₀]
    constructor <;> intro h' <;> linarith
  have hr : RepresentsSimpleActs P π u :=
    { prob := hπ
      divide := hdiv
      asymm := h.asymm
      negTrans := h.negTrans
      sureThing := h.sureThing
      null := fun hA hfg => (h.isNullEvent_iff hπ hP).2 hA _ _ hfg
      small := h.small
      nontrivial := by
        obtain ⟨x, y, hxy⟩ := h.nontrivial
        exact ⟨x, y, (hconst x y).1 hxy⟩
      dominance := h₇
      simple := hu }
  exact ⟨π, u, hπ, hdiv, hr.exists_abs_le, fun f g => hr.better_iff⟩

end

end GameTheoryLib
