module

public import GameTheoryLib.NormalForm.SavageUtility

import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The expected value for an additive probability

In Savage's theorem, the probability of two events that do not overlap is a sum, but this does not
have to be true for infinitely many events. So the integrals of measure theory cannot be used. But a
bounded function still has an expected value.

If a function `v` has finitely many values, the expected value is a finite sum. In general, the
expected value `meanValue π v` is the supremum of these sums for all functions below `v` with
finitely many values. For bounded functions, the expected value has the usual properties: it is
monotone (`IsAdditiveProbability.meanValue_mono`) and additive
(`IsAdditiveProbability.meanValue_add`). For an act `f` with utilities `u`, the part of the expected
utility that comes from the event `A` is `eventUtility π u A f`.

This is a well-known construction. In game theory, it is used for Savage's theorem, in
`GameTheoryLib.NormalForm.SavageIntegral`.

Reference: Fishburn, *Utility and Subjective Probability*, in: *Handbook of Game Theory* 2 (1994),
ch. 39, §7, where the integral is used without a definition.
-/

namespace GameTheoryLib

public section

open Set

variable {S X : Type*}

/-- The expected value of a bounded function: the supremum of the expected values of all functions
below it with finitely many values. -/
@[expose] noncomputable def meanValue (π : Set S → ℝ) (v : S → ℝ) : ℝ :=
  sSup {r | ∃ h : S → ℝ, (range h).Finite ∧ (∀ s, h s ≤ v s) ∧ r = actUtility π id h}

/-- The function `v` is bounded. -/
@[expose] def IsBoundedFunction (v : S → ℝ) : Prop := ∃ M, ∀ s, |v s| ≤ M

/-- A function with finitely many values is bounded. -/
theorem IsBoundedFunction.of_finite {v : S → ℝ} (hv : (range v).Finite) : IsBoundedFunction v := by
  obtain ⟨M, hM⟩ := (hv.image fun x => |x|).bddAbove
  exact ⟨M, fun s => hM (mem_image_of_mem _ (mem_range_self s))⟩

/-- The sum of two bounded functions is bounded. -/
theorem IsBoundedFunction.add {v w : S → ℝ} (hv : IsBoundedFunction v) (hw : IsBoundedFunction w) :
    IsBoundedFunction fun s => v s + w s := by
  obtain ⟨M, hM⟩ := hv
  obtain ⟨N, hN⟩ := hw
  exact ⟨M + N, fun s => (abs_add_le _ _).trans (add_le_add (hM s) (hN s))⟩

/-- A bounded function that is changed to zero outside of an event is bounded. -/
theorem IsBoundedFunction.indicator {v : S → ℝ} (hv : IsBoundedFunction v) (A : Set S) :
    IsBoundedFunction (A.indicator v) := by
  obtain ⟨M, hM⟩ := hv
  refine ⟨M, fun s => ?_⟩
  by_cases hs : s ∈ A
  · rw [indicator_of_mem hs]
    exact hM s
  · rw [indicator_of_notMem hs, abs_zero]
    exact (abs_nonneg _).trans (hM s)

/-- Near a bounded function, there is a function with finitely many values. -/
theorem IsBoundedFunction.exists_approx {v : S → ℝ} (hv : IsBoundedFunction v) {ε : ℝ}
    (hε : 0 < ε) : ∃ h : S → ℝ, (range h).Finite ∧ ∀ s, h s ≤ v s ∧ v s ≤ h s + ε := by
  obtain ⟨M, hM⟩ := hv
  refine ⟨fun s => ε * ⌊v s / ε⌋, ?_, fun s => ?_⟩
  · refine ((finite_Icc ⌊-M / ε⌋ ⌊M / ε⌋).image fun n : ℤ => ε * (n : ℝ)).subset ?_
    rintro _ ⟨s, rfl⟩
    have := abs_le.1 (hM s)
    exact ⟨_, ⟨Int.floor_le_floor (by gcongr; exact this.1),
      Int.floor_le_floor (by gcongr; exact this.2)⟩, rfl⟩
  · have h₁ := Int.floor_le (v s / ε)
    have h₂ := (Int.lt_floor_add_one (v s / ε)).le
    rw [le_div_iff₀ hε] at h₁
    rw [div_le_iff₀ hε] at h₂
    constructor <;> linarith

namespace IsAdditiveProbability

variable {π : Set S → ℝ} (hπ : IsAdditiveProbability π) {u : X → ℝ} {v w : S → ℝ}

include hπ

/-- The expected utility of an act is the sum over a second act, if the utility only depends on the
outcome of the second act. -/
private theorem actUtility_eq {Y : Type*} {F : S → Y} (hF : (range F).Finite) (φ : Y → X) :
    actUtility π u (fun s => φ (F s)) = ∑ y ∈ hF.toFinset, π (F ⁻¹' {y}) * u (φ y) := by
  classical
  have hV (s) : F s ∈ hF.toFinset := hF.mem_toFinset.2 (mem_range_self s)
  rw [actUtility_eq_sum hπ (V := hF.toFinset.image φ) fun s => Finset.mem_image_of_mem φ (hV s),
    ← Finset.sum_fiberwise_of_maps_to (g := φ) (t := hF.toFinset.image φ)
      (fun y hy => Finset.mem_image_of_mem φ hy)]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hsum := hπ.sum_preimage (f := F) ((fun s => φ (F s)) ⁻¹' {x}) (hF.toFinset.filter (φ · = x))
  rw [inter_eq_left.2 (fun s hs => by
    simp only [Finset.coe_filter, mem_preimage, Set.mem_ofPred_eq]
    exact ⟨hV s, hs⟩)] at hsum
  rw [← hsum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun y hy => ?_
  rw [Finset.mem_filter] at hy
  have hsub : F ⁻¹' {y} ⊆ (fun s => φ (F s)) ⁻¹' {x} := fun s hs => by
    rw [mem_preimage, mem_singleton_iff] at hs ⊢
    rw [hs, hy.2]
  rw [inter_eq_right.2 hsub, hy.2]

/-- The expected utility of an act is the expected value of the utility. -/
theorem actUtility_id {f : S → X} (hf : (range f).Finite) :
    actUtility π id (fun s => u (f s)) = actUtility π u f := by
  rw [actUtility_eq hπ hf u]
  exact (actUtility_eq hπ (u := u) hf id).symm

private theorem simple_add {h k : S → ℝ} (hh : (range h).Finite) (hk : (range k).Finite) :
    actUtility π id (fun s => h s + k s) = actUtility π id h + actUtility π id k := by
  have hF : (range fun s => (h s, k s)).Finite :=
    (hh.prod hk).subset (range_subset_iff.2 fun s => ⟨mem_range_self s, mem_range_self s⟩)
  rw [actUtility_eq hπ hF fun p => p.1 + p.2, show actUtility π id h = _ from
    actUtility_eq hπ hF Prod.fst, show actUtility π id k = _ from actUtility_eq hπ hF Prod.snd,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun p _ => mul_add _ _ _

private theorem simple_mono {h k : S → ℝ} (hh : (range h).Finite) (hk : (range k).Finite)
    (hhk : ∀ s, h s ≤ k s) : actUtility π id h ≤ actUtility π id k := by
  have hF : (range fun s => (h s, k s)).Finite :=
    (hh.prod hk).subset (range_subset_iff.2 fun s => ⟨mem_range_self s, mem_range_self s⟩)
  rw [show actUtility π id h = _ from actUtility_eq hπ hF Prod.fst,
    show actUtility π id k = _ from actUtility_eq hπ hF Prod.snd]
  refine Finset.sum_le_sum fun p hp => ?_
  obtain ⟨s, rfl⟩ := hF.mem_toFinset.1 hp
  exact mul_le_mul_of_nonneg_left (hhk s) (hπ.nonneg _)

/-- A function below `v` with finitely many values has a smaller expected value. -/
theorem le_meanValue (hv : IsBoundedFunction v) {h : S → ℝ} (hh : (range h).Finite)
    (hhv : ∀ s, h s ≤ v s) : actUtility π id h ≤ meanValue π v := by
  obtain ⟨M, hM⟩ := hv
  refine le_csSup ⟨M, ?_⟩ ⟨h, hh, hhv, rfl⟩
  rintro _ ⟨k, hk, hkv, rfl⟩
  exact (simple_mono hπ hk finite_range_const fun s =>
    (hkv s).trans (abs_le.1 (hM s)).2).trans_eq (actUtility_const hπ M)

/-- A function above `v` with finitely many values has a larger expected value. -/
theorem meanValue_le (hv : IsBoundedFunction v) {h : S → ℝ} (hh : (range h).Finite)
    (hvh : ∀ s, v s ≤ h s) : meanValue π v ≤ actUtility π id h := by
  obtain ⟨k, hk, hkv⟩ := hv.exists_approx one_pos
  refine csSup_le ⟨_, k, hk, fun s => (hkv s).1, rfl⟩ ?_
  rintro _ ⟨k, hk, hkv, rfl⟩
  exact simple_mono hπ hk hh fun s => (hkv s).trans (hvh s)

/-- For finitely many values, the expected value is the finite sum. -/
theorem meanValue_eq {h : S → ℝ} (hh : (range h).Finite) :
    meanValue π h = actUtility π id h :=
  le_antisymm (hπ.meanValue_le (.of_finite hh) hh fun _ => le_rfl)
    (hπ.le_meanValue (.of_finite hh) hh fun _ => le_rfl)

/-- The expected value of a constant. -/
theorem meanValue_const (c : ℝ) : meanValue π (fun _ => c) = c :=
  (hπ.meanValue_eq finite_range_const).trans (actUtility_const hπ c)

/-- The expected value is additive. -/
theorem meanValue_add (hv : IsBoundedFunction v) (hw : IsBoundedFunction w) :
    meanValue π (fun s => v s + w s) = meanValue π v + meanValue π w := by
  have hfin {h : S → ℝ} (hh : (range h).Finite) (ε : ℝ) : (range fun s => h s + ε).Finite :=
    (hh.image (· + ε)).subset (range_subset_iff.2 fun s => ⟨h s, mem_range_self s, rfl⟩)
  have hplus {h : S → ℝ} (hh : (range h).Finite) (ε : ℝ) :
      actUtility π id (fun s => h s + ε) = actUtility π id h + ε := by
    rw [simple_add hπ hh finite_range_const, actUtility_const hπ, id]
  have hkey (ε : ℝ) (hε : 0 < ε) :
      |meanValue π (fun s => v s + w s) - (meanValue π v + meanValue π w)| ≤ 2 * ε := by
    obtain ⟨h, hh, hhv⟩ := hv.exists_approx hε
    obtain ⟨k, hk, hkw⟩ := hw.exists_approx hε
    have hhk : (range fun s => h s + k s).Finite :=
      (hh.image2 (· + ·) hk).subset (range_subset_iff.2 fun s =>
        ⟨_, mem_range_self s, _, mem_range_self s, rfl⟩)
    have h₁ := hπ.le_meanValue hv hh fun s => (hhv s).1
    have h₂ := hπ.le_meanValue hw hk fun s => (hkw s).1
    have h₃ := hπ.meanValue_le hv (hfin hh ε) fun s => (hhv s).2
    have h₄ := hπ.meanValue_le hw (hfin hk ε) fun s => (hkw s).2
    have h₅ := hπ.le_meanValue (hv.add hw) hhk fun s => add_le_add (hhv s).1 (hkw s).1
    have h₆ := hπ.meanValue_le (hv.add hw) (hfin hhk (2 * ε)) fun s => by
      linarith [(hhv s).2, (hkw s).2]
    rw [hplus hh] at h₃
    rw [hplus hk] at h₄
    rw [hplus hhk, simple_add hπ hh hk] at h₆
    rw [simple_add hπ hh hk] at h₅
    rw [abs_le]
    constructor <;> linarith
  refine sub_eq_zero.1 (abs_nonpos_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_))
  have := hkey (ε / 2) (half_pos hε)
  linarith

/-- The expected value is monotone. -/
theorem meanValue_mono (hv : IsBoundedFunction v) (hw : IsBoundedFunction w)
    (hvw : ∀ s, v s ≤ w s) : meanValue π v ≤ meanValue π w := by
  obtain ⟨h, hh, hhv⟩ := hv.exists_approx one_pos
  refine csSup_le ⟨_, h, hh, fun s => (hhv s).1, rfl⟩ ?_
  rintro _ ⟨k, hk, hkv, rfl⟩
  exact hπ.le_meanValue hw hk fun s => (hkv s).trans (hvw s)

/-- The expected value is the sum of a part for the event `A` and a part for the other states. -/
theorem meanValue_eq_add (hv : IsBoundedFunction v) (A : Set S) :
    meanValue π v = meanValue π (A.indicator v) + meanValue π (Aᶜ.indicator v) := by
  rw [← hπ.meanValue_add (hv.indicator A) (hv.indicator Aᶜ)]
  exact congrArg _ (funext fun s => (congrFun (indicator_self_add_compl A v) s).symm)

/-- The part of a constant for the event `A`. -/
theorem meanValue_indicator_const (A : Set S) (c : ℝ) :
    meanValue π (A.indicator fun _ => c) = π A * c := by
  have : (A.indicator fun _ => c) = bet c A 0 := by
    ext s
    by_cases hs : s ∈ A
    · rw [indicator_of_mem hs, bet, splice_of_mem hs]
    · rw [indicator_of_notMem hs, bet, splice_of_notMem hs]
  rw [this, hπ.meanValue_eq (finite_range_bet _ _ _), actUtility_bet hπ, id, id, mul_zero, add_zero]

/-- If all values in the event `A` are at least `c`, then so is their average. -/
theorem le_meanValue_indicator (hv : IsBoundedFunction v) {A : Set S} {c : ℝ}
    (hc : ∀ s ∈ A, c ≤ v s) : π A * c ≤ meanValue π (A.indicator v) := by
  rw [← hπ.meanValue_indicator_const]
  refine hπ.meanValue_mono (.indicator ⟨|c|, fun _ => le_rfl⟩ A) (hv.indicator A) fun s => ?_
  by_cases hs : s ∈ A
  · rw [indicator_of_mem hs, indicator_of_mem hs]
    exact hc s hs
  · rw [indicator_of_notMem hs, indicator_of_notMem hs]

/-- If all values in the event `A` are at most `c`, then so is their average. -/
theorem meanValue_indicator_le (hv : IsBoundedFunction v) {A : Set S} {c : ℝ}
    (hc : ∀ s ∈ A, v s ≤ c) : meanValue π (A.indicator v) ≤ π A * c := by
  rw [← hπ.meanValue_indicator_const]
  refine hπ.meanValue_mono (hv.indicator A) (.indicator ⟨|c|, fun _ => le_rfl⟩ A) fun s => ?_
  by_cases hs : s ∈ A
  · rw [indicator_of_mem hs, indicator_of_mem hs]
    exact hc s hs
  · rw [indicator_of_notMem hs, indicator_of_notMem hs]

/-- The expected value of the opposite function. -/
theorem meanValue_neg (hv : IsBoundedFunction v) :
    meanValue π (fun s => -v s) = -meanValue π v := by
  have hneg : IsBoundedFunction fun s => -v s := by
    obtain ⟨M, hM⟩ := hv
    exact ⟨M, fun s => (abs_neg (v s)).trans_le (hM s)⟩
  have h₁ := hπ.meanValue_add hv hneg
  simp only [add_neg_cancel] at h₁
  rw [hπ.meanValue_const] at h₁
  linarith

end IsAdditiveProbability

/-! ### The part of the expected utility in an event -/

/-- If two acts have finitely many outcomes, then so does a combination of them. -/
theorem finite_range_splice {A : Set S} {f g : S → X} (hf : (range f).Finite)
    (hg : (range g).Finite) : (range (splice A f g)).Finite :=
  (hf.union hg).subset (range_subset_iff.2 fun s => by
    by_cases hs : s ∈ A
    · rw [splice_of_mem hs]
      exact Or.inl (mem_range_self s)
    · rw [splice_of_notMem hs]
      exact Or.inr (mem_range_self s))

/-- The utility of an act with finitely many outcomes is bounded. -/
theorem IsBoundedFunction.comp_of_finite {f : S → X} (u : X → ℝ) (hf : (range f).Finite) :
    IsBoundedFunction fun s => u (f s) :=
  .of_finite ((hf.image u).subset (range_subset_iff.2 fun s =>
    mem_image_of_mem u (mem_range_self s)))

/-- The part of the expected utility for the event `A`. -/
@[expose] noncomputable def eventUtility (π : Set S → ℝ) (u : X → ℝ) (A : Set S) (f : S → X) : ℝ :=
  meanValue π (A.indicator fun s => u (f s))

/-- The part for the event `A` only depends on the act in `A`. -/
theorem eventUtility_congr {π : Set S → ℝ} {u : X → ℝ} {A : Set S} {f g : S → X}
    (hfg : EqOn f g A) : eventUtility π u A f = eventUtility π u A g := by
  unfold eventUtility
  congr 1
  ext s
  by_cases hs : s ∈ A
  · rw [indicator_of_mem hs, indicator_of_mem hs, hfg hs]
  · rw [indicator_of_notMem hs, indicator_of_notMem hs]

namespace IsAdditiveProbability

variable {π : Set S → ℝ} (hπ : IsAdditiveProbability π) {u : X → ℝ} {f k : S → X} {x y : X}
  {A B : Set S}

include hπ

/-- The expected utility is the sum of the part for an event and the part for the other states. -/
theorem meanValue_eq_eventUtility_add (hf : IsBoundedFunction fun s => u (f s)) (A : Set S) :
    meanValue π (fun s => u (f s)) = eventUtility π u A f + eventUtility π u Aᶜ f :=
  hπ.meanValue_eq_add hf A

/-- The expected utility of a combination of two acts. -/
theorem meanValue_splice (hf : IsBoundedFunction fun s => u (f s))
    (hk : IsBoundedFunction fun s => u (k s)) (A : Set S) :
    meanValue π (fun s => u (splice A f k s)) = eventUtility π u A f + eventUtility π u Aᶜ k := by
  have hb : IsBoundedFunction fun s => u (splice A f k s) := by
    obtain ⟨M, hM⟩ := hf
    obtain ⟨N, hN⟩ := hk
    refine ⟨max M N, fun s => ?_⟩
    beta_reduce
    by_cases hs : s ∈ A
    · rw [splice_of_mem hs]
      exact (hM s).trans (le_max_left _ _)
    · rw [splice_of_notMem hs]
      exact (hN s).trans (le_max_right _ _)
  rw [hπ.meanValue_eq_eventUtility_add hb A, eventUtility_congr
    (A := A) fun s hs => splice_of_mem hs,
    eventUtility_congr (A := Aᶜ) fun s hs => splice_of_notMem hs]

/-- The part of the expected utility for a fixed outcome. -/
theorem eventUtility_const (A : Set S) (x : X) : eventUtility π u A (fun _ => x) = π A * u x :=
  hπ.meanValue_indicator_const A (u x)

/-- A bet in the event `A` can have each expected utility between two outcomes. -/
theorem exists_eventUtility_bet
    (hdiv : ∀ A c, 0 ≤ c → c ≤ 1 → ∃ B ⊆ A, π B = c * π A) (A : Set S) {c : ℝ} (hyc : u y ≤ c)
        (hcx : c ≤ u x) :
    ∃ B ⊆ A, eventUtility π u A (bet x B y) = π A * c := by
  have hle := hyc.trans hcx
  obtain ⟨t, ht₀, ht₁, ht⟩ : ∃ t, 0 ≤ t ∧ t ≤ 1 ∧ t * (u x - u y) = c - u y := by
    rcases hle.eq_or_lt with heq | hlt
    · exact ⟨0, le_rfl, zero_le_one, by linarith⟩
    · have h₀ : 0 < u x - u y := sub_pos.2 hlt
      exact ⟨(c - u y) / (u x - u y), div_nonneg (sub_nonneg.2 hyc) h₀.le,
        (div_le_one h₀).2 (by linarith), div_mul_cancel₀ _ h₀.ne'⟩
  obtain ⟨B, hBA, hB⟩ := hdiv A t ht₀ ht₁
  refine ⟨B, hBA, ?_⟩
  have hbet : eventUtility π u A (bet x B y) = meanValue π fun s =>
      (B.indicator fun _ => u x - u y) s + (A.indicator fun _ => u y) s := by
    unfold eventUtility
    congr 1
    ext s
    by_cases hB : s ∈ B
    · rw [indicator_of_mem (hBA hB), indicator_of_mem (hBA hB), indicator_of_mem hB, bet,
        splice_of_mem hB, sub_add_cancel]
    · by_cases hA : s ∈ A
      · rw [indicator_of_mem hA, indicator_of_mem hA, indicator_of_notMem hB, bet,
          splice_of_notMem hB, zero_add]
      · rw [indicator_of_notMem hA, indicator_of_notMem hA, indicator_of_notMem hB, zero_add]
  have hconst (c : ℝ) : IsBoundedFunction fun _ : S => c := ⟨|c|, fun _ => le_rfl⟩
  rw [hbet, hπ.meanValue_add ((hconst _).indicator B) ((hconst _).indicator A),
    hπ.meanValue_indicator_const, hπ.meanValue_indicator_const, hB, mul_right_comm, ht]
  ring

/-- The parts for two events that do not overlap. -/
theorem eventUtility_union (hf : IsBoundedFunction fun s => u (f s)) (hd : Disjoint A B) :
    eventUtility π u (A ∪ B) f = eventUtility π u A f + eventUtility π u B f := by
  unfold eventUtility
  rw [indicator_union_of_disjoint hd]
  exact hπ.meanValue_add (hf.indicator A) (hf.indicator B)

/-- If all utilities in the event are at most `c`, then so is their average. -/
theorem eventUtility_le (hf : IsBoundedFunction fun s => u (f s)) {c : ℝ}
    (hc : ∀ s ∈ A, u (f s) ≤ c) : eventUtility π u A f ≤ π A * c :=
  hπ.meanValue_indicator_le hf hc

/-- If the average of `f` is smaller than `c`, then so is the average in one of finitely many events
that divide the states. -/
theorem exists_eventUtility_lt (hf : IsBoundedFunction fun s => u (f s)) {c : ℝ}
    {T : Set (Set S)} (hT : T.Finite) (hTd : T.PairwiseDisjoint id) (hT' : ⋃₀ T = Set.univ)
    (hlt : meanValue π (fun s => u (f s)) < c) : ∃ C ∈ T, eventUtility π u C f < π C * c := by
  by_contra! hno
  have hle : ∀ R ⊆ T, π (⋃₀ R) * c ≤ eventUtility π u (⋃₀ R) f := fun R hR => by
    induction R, hT.subset hR using Set.Finite.induction_on with
    | empty =>
      rw [sUnion_empty, hπ.empty, zero_mul]
      refine (hπ.le_meanValue_indicator hf (A := ∅) (c := 0)
        fun s hs => (notMem_empty s hs).elim).trans' ?_
      rw [mul_zero]
    | @insert C R hCR _ ih =>
      have hd : Disjoint C (⋃₀ R) := disjoint_sUnion_right.2 fun D hD =>
        hTd (hR (mem_insert C R)) (hR (mem_insert_of_mem C hD)) fun h' => hCR (h' ▸ hD)
      rw [sUnion_insert, hπ.union _ _ hd, hπ.eventUtility_union hf hd, add_mul]
      exact add_le_add (hno C (hR (mem_insert C R))) (ih fun D hD => hR (mem_insert_of_mem C hD))
  have := hle T Subset.rfl
  rw [hT', hπ.univ, one_mul, eventUtility, indicator_univ] at this
  linarith

/-- There are infinitely many events with positive probabilities that do not overlap. -/
theorem exists_index (hdiv : ∀ A c, 0 ≤ c → c ≤ 1 → ∃ B ⊆ A, π B = c * π A) :
    ∃ i : S → ℕ, ∀ n, 0 < π (i ⁻¹' {n}) := by
  choose F hFA hF using fun A => hdiv A (1 / 2) (by norm_num) (by norm_num)
  let D : ℕ → Set S := fun n => F^[n] Set.univ
  have hD (n) : D (n + 1) = F (D n) := Function.iterate_succ_apply' F n Set.univ
  have hanti : Antitone D := antitone_nat_of_succ_le fun n => by
    rw [hD]
    exact hFA _
  have hpos (n) : 0 < π (D n) := by
    induction n with
    | zero => rw [show D 0 = Set.univ from rfl, hπ.univ]; exact one_pos
    | succ n ih => rw [hD, hF]; positivity
  refine ⟨fun s => sInf {n | s ∉ D (n + 1)}, fun n => ?_⟩
  have hsub : D n \ D (n + 1) ⊆ (fun s => sInf {n | s ∉ D (n + 1)}) ⁻¹' {n} := by
    intro s hs
    refine le_antisymm (Nat.sInf_le hs.2) (le_csInf ⟨n, hs.2⟩ fun m hm => ?_)
    by_contra! hlt
    exact hm (hanti (Nat.succ_le_of_lt hlt) hs.1)
  refine lt_of_lt_of_le ?_ (hπ.mono hsub)
  have := hπ.union (D (n + 1)) (D n \ D (n + 1)) disjoint_sdiff_right
  rw [union_sdiff_cancel (hanti n.le_succ), hD, hF] at this
  rw [hD]
  linarith [hpos n]

end IsAdditiveProbability

end

end GameTheoryLib
