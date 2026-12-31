module

public import GameTheoryLib.NormalForm.SinglePeaked
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.BoundedOrder.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Interval
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# All votes on a line without a reason to lie

The options lie on a line with a smallest and a largest option. Each voter reports a favorite
option, and a rule chooses one option. A rule is strategyproof if no voter can gain by a false
report, for all payoffs with a single peak.

By a theorem of Moulin, the strategyproof rules that treat all voters in the same way are exactly
the medians with additional fixed votes. These votes are called phantom voters. For `n` voters,
there are `n + 1` of them. If each option can be the outcome, then `n - 1` phantom voters are
enough.

Without equal treatment, a number for each group of voters describes the rule. In all these rules,
no group of voters can gain together.
-/

namespace GameTheoryLib

public section

variable {N A : Type*} [LinearOrder A]

/-- No voter can gain by a false report. Here `p` are the true peaks, and the voters can have any
payoffs with these peaks.

Reference: Moulin, *Social Choice*, in *Handbook of Game Theory* 2 (1994), §2.2. -/
@[expose]
def IsStrategyproof [DecidableEq N] (f : (N → A) → A) : Prop :=
  ∀ (p : N → A) (i : N) (u : A → ℝ), IsSinglePeaked u (p i) →
    ∀ b, u (f (Function.update p i b)) ≤ u (f p)

/-- The rule treats all voters in the same way. -/
@[expose]
def IsAnonymous (f : (N → A) → A) : Prop :=
  ∀ (σ : Equiv.Perm N) (p : N → A), f (p ∘ σ) = f p

/-! ### One voter -/

/-- A payoff with the peak `p` and different slopes on both sides. -/
private theorem isSinglePeaked_slopes {e : A → ℝ} (he : StrictMono e) (p : A) {k l : ℝ}
    (hk : 0 < k) (hl : 0 < l) :
    IsSinglePeaked (fun a => if a ≤ p then k * (e a - e p) else l * (e p - e a)) p := by
  constructor
  · intro a b hab hb
    simp only [ite_eq_left hb, ite_eq_left (hab.le.trans hb)]
    exact mul_lt_mul_of_pos_left (sub_lt_sub_right (he hab) _) hk
  · intro a b ha hab
    have h₁ := he hab
    simp only [ite_eq_right (ha.trans_lt hab).not_ge]
    split_ifs with h
    · rw [le_antisymm h ha, sub_self, mul_zero]
      exact mul_neg_of_pos_of_neg hl (sub_neg.2 (he (ha.trans_lt hab)))
    · exact mul_lt_mul_of_pos_left (sub_lt_sub_left h₁ _) hl

/-- With the peak `p`, either side can be the better one. -/
private theorem exists_isSinglePeaked {e : A → ℝ} (he : StrictMono e) {x p y : A} (hx : x < p)
    (hy : p < y) : (∃ u : A → ℝ, IsSinglePeaked u p ∧ u x < u y) ∧
      ∃ u : A → ℝ, IsSinglePeaked u p ∧ u y < u x := by
  have h₁ := he hx
  have h₂ := he hy
  refine ⟨⟨_, isSinglePeaked_slopes he p (k := e y - e p + 1) (l := e p - e x) (by linarith)
    (by linarith), ?_⟩, ⟨_, isSinglePeaked_slopes he p (k := e y - e p) (l := e p - e x + 1)
    (by linarith) (by linarith), ?_⟩⟩ <;>
  · simp only [ite_eq_left hx.le, ite_eq_right hy.not_ge]
    nlinarith

variable [DecidableEq N] {f : (N → A) → A}

/-- The outcome can only be larger than the peak of a voter if each other report gives at least this
outcome. -/
private theorem IsStrategyproof.le_of_lt (hf : IsStrategyproof f) {e : A → ℝ} (he : StrictMono e)
    {p : N → A} {i : N} (h : p i < f p) (b : A) : f p ≤ f (Function.update p i b) := by
  by_contra! hlt
  rcases le_or_gt (p i) (f (Function.update p i b)) with hle | hgt
  · have hu := isSinglePeaked_slopes he (p i) one_pos one_pos
    exact (hf p i _ hu b).not_gt (hu.lt_of_peak_le hle hlt)
  · obtain ⟨-, u, hu, hlt'⟩ := exists_isSinglePeaked he hgt h
    exact (hf p i u hu b).not_gt hlt'

private theorem IsStrategyproof.ge_of_gt (hf : IsStrategyproof f) {e : A → ℝ} (he : StrictMono e)
    {p : N → A} {i : N} (h : f p < p i) (b : A) : f (Function.update p i b) ≤ f p := by
  by_contra! hlt
  rcases le_or_gt (f (Function.update p i b)) (p i) with hle | hgt
  · have hu := isSinglePeaked_slopes he (p i) one_pos one_pos
    exact (hf p i _ hu b).not_gt (hu.lt_of_le_peak hlt hle)
  · obtain ⟨⟨u, hu, hlt'⟩, -⟩ := exists_isSinglePeaked he h hgt
    exact (hf p i u hu b).not_gt hlt'

/-- A larger report of one voter does not make the outcome smaller. -/
private theorem IsStrategyproof.le_update (hf : IsStrategyproof f) {e : A → ℝ} (he : StrictMono e)
    {p : N → A} {i : N} {b : A} (h : p i ≤ b) : f p ≤ f (Function.update p i b) := by
  by_contra! hlt
  rcases lt_or_ge (p i) (f p) with h' | h'
  · exact (hf.le_of_lt he h' b).not_gt hlt
  · have := hf.ge_of_gt he (p := Function.update p i b) (i := i) (b := p i) (by
      rw [Function.update_self]
      exact hlt.trans_le (h'.trans h))
    rw [Function.update_idem, Function.update_eq_self] at this
    exact this.not_gt hlt

variable [BoundedOrder A]

/-- The outcome is at least `c` if and only if this is also true after a voter with a peak of at
least `c` reports the largest option. -/
private theorem IsStrategyproof.le_iff_top (hf : IsStrategyproof f) {e : A → ℝ} (he : StrictMono e)
    {p : N → A} {i : N} {c : A} (h : c ≤ p i) : c ≤ f p ↔ c ≤ f (Function.update p i ⊤) := by
  have h₁ := hf.ge_of_gt he (p := Function.update p i ⊤) (i := i) (b := p i)
  rw [Function.update_idem, Function.update_eq_self, Function.update_self] at h₁
  constructor
  · intro hc
    rcases (le_top : f (Function.update p i ⊤) ≤ ⊤).eq_or_lt with ht | ht
    · exact le_top.trans ht.ge
    · exact hc.trans (h₁ ht)
  · intro hc
    by_contra! hlt
    exact (hf.ge_of_gt he (hlt.trans_le h) ⊤).not_gt (hlt.trans_le hc)

/-- The outcome is at least `c` if and only if this is also true after a voter with a peak below `c`
reports the smallest option. -/
private theorem IsStrategyproof.le_iff_bot (hf : IsStrategyproof f) {e : A → ℝ} (he : StrictMono e)
    {p : N → A} {i : N} {c : A} (h : p i < c) : c ≤ f p ↔ c ≤ f (Function.update p i ⊥) := by
  have h₁ := hf.le_of_lt he (p := Function.update p i ⊥) (i := i) (b := p i)
  rw [Function.update_idem, Function.update_eq_self, Function.update_self] at h₁
  constructor
  · intro hc
    exact hc.trans (hf.le_of_lt he (h.trans_le hc) ⊥)
  · intro hc
    exact hc.trans (h₁ (bot_le.trans_lt (h.trans_le hc)))

/-! ### A number for each group -/

variable [Fintype N]

/-- The members of `S` report the largest option, and all others the smallest one. -/
private def extreme (S : Finset N) (i : N) : A := if i ∈ S then ⊤ else ⊥

private theorem IsStrategyproof.le_iff_extreme (hf : IsStrategyproof f) {e : A → ℝ}
    (he : StrictMono e) (p : N → A) (c : A) : c ≤ f p ↔ c ≤ f (extreme {i | c ≤ p i}) := by
  have key (T : Finset N) :
      c ≤ f p ↔ c ≤ f fun i => if i ∈ T then extreme {i | c ≤ p i} i else p i := by
    induction T using Finset.induction_on with
    | empty => simp
    | insert j T hj ih =>
      rw [ih]
      have hu : (fun i => if i ∈ insert j T then extreme {i | c ≤ p i} i else p i) =
          Function.update (fun i => if i ∈ T then extreme {i | c ≤ p i} i else p i) j
            (if c ≤ p j then ⊤ else ⊥) := by
        funext i
        rcases eq_or_ne i j with rfl | hij
        · simp [extreme]
        · simp [hij]
      rw [hu]
      split_ifs with hc
      · exact hf.le_iff_top he (by simpa [hj] using hc)
      · exact hf.le_iff_bot he (by simpa [hj] using hc)
  simpa using key Finset.univ

omit [Fintype N] in
private theorem extreme_empty : (extreme ∅ : N → A) = fun _ => ⊥ := by
  funext i
  simp [extreme]

private theorem extreme_univ : (extreme Finset.univ : N → A) = fun _ => ⊤ := by
  funext i
  simp [extreme]

omit [Fintype N] in
private theorem IsStrategyproof.monotone_extreme [Finite N] (hf : IsStrategyproof f) {e : A → ℝ}
    (he : StrictMono e) : Monotone fun S : Finset N => f (extreme S) := by
  refine Finset.monotone_iff_forall_le_insert.2 fun S j _ => ?_
  have hu : (extreme (insert j S) : N → A) = Function.update (extreme S) j ⊤ := by
    funext i
    rcases eq_or_ne i j with rfl | hij
    · simp [extreme]
    · simp [extreme, hij]
  rw [hu]
  exact hf.le_update he le_top

omit [DecidableEq N] in
private theorem sup_inf_iff {a : Finset N → A} (ha : Monotone a) {f : (N → A) → A} :
    (∀ p, f p = Finset.univ.sup fun S => a S ⊓ S.inf p) ↔
      ∀ p c, c ≤ f p ↔ c ≤ a {i | c ≤ p i} := by
  have key (p : N → A) (c : A) :
      c ≤ (Finset.univ.sup fun S => a S ⊓ S.inf p) ↔ c ≤ a {i | c ≤ p i} := by
    rcases (bot_le : ⊥ ≤ c).eq_or_lt with rfl | hc
    · simp
    rw [Finset.le_sup_iff hc]
    constructor
    · rintro ⟨S, -, hS⟩
      rw [le_inf_iff, Finset.le_inf_iff] at hS
      exact hS.1.trans (ha fun i hi => by simpa using hS.2 i hi)
    · intro h
      exact ⟨_, Finset.mem_univ _, le_inf h (Finset.le_inf fun i hi => by simpa using hi)⟩
  exact ⟨fun h p c => by rw [h, key], fun h p => eq_of_forall_le_iff fun c => by rw [h, key]⟩

/-- **A number for each group.** Every strategyproof rule has this form: each group `S` has a number
`a S`, and larger groups have larger numbers. The group can secure the smaller one of `a S` and
the smallest peak in `S`. The outcome is the largest option that some group can secure.

Reference: Moulin, *Social Choice*, in *Handbook of Game Theory* 2 (1994), §2.2, for equal
treatment. -/
theorem IsStrategyproof.exists_eq_sup (hf : IsStrategyproof f) {e : A → ℝ} (he : StrictMono e) :
    ∃ a : Finset N → A, Monotone a ∧ ∀ p, f p = Finset.univ.sup fun S => a S ⊓ S.inf p := by
  have ha := hf.monotone_extreme he
  exact ⟨_, ha, (sup_inf_iff ha).2 fun p c => hf.le_iff_extreme he p c⟩

omit [DecidableEq N] in
/-- No group can gain together. The outcome is given by a number for each group, where larger
groups have larger numbers. Let the members of a group `T` report something else. Then at least one
of them does not gain.

Reference: Moulin, *Social Choice*, in *Handbook of Game Theory* 2 (1994), §2.2. -/
theorem exists_le_of_group_of_eq_sup {U : Type*} [Preorder U] {a : Finset N → A} (ha : Monotone a)
    (h : ∀ p, f p = Finset.univ.sup fun S => a S ⊓ S.inf p) {u : N → A → U} {p q : N → A}
    {T : Finset N} (hT : T.Nonempty) (hu : ∀ i ∈ T, IsSinglePeaked (u i) (p i))
    (hq : ∀ i, i ∉ T → q i = p i) : ∃ i ∈ T, u i (f q) ≤ u i (f p) := by
  classical
  have h := (sup_inf_iff ha).1 h
  by_contra! hno
  rcases lt_trichotomy (f q) (f p) with hlt | heq | hlt
  · -- All members have peaks below the outcome.
    have hp (i) (hi : i ∈ T) : p i < f p := by
      by_contra! hge
      exact hno i hi ((hu i hi).le_of_mem (.inr ⟨hlt.le, hge⟩))
    refine hlt.not_ge ((h q _).2 (((h p _).1 le_rfl).trans (ha fun i hi => ?_)))
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    rwa [hq i fun hiT => (hp i hiT).not_ge hi]
  · obtain ⟨i, hi⟩ := hT
    exact hno i hi (by rw [heq])
  · -- All members have peaks above the outcome.
    have hp (i) (hi : i ∈ T) : f p < p i := by
      by_contra! hge
      exact hno i hi ((hu i hi).le_of_mem (.inl ⟨hge, hlt.le⟩))
    obtain ⟨j, hj, hmin⟩ := T.exists_min_image p hT
    have hc : f p < min (f q) (p j) := lt_min hlt (hp j hj)
    refine hc.not_ge ((h p _).2 (((h q _).1 (min_le_left _ _)).trans (ha fun i hi => ?_)))
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    by_cases hiT : i ∈ T
    · exact (min_le_right _ _).trans (hmin i hiT)
    · rwa [hq i hiT] at hi

/-- **All strategyproof rules.** A rule is strategyproof if and only if it is given by a number for
each group, where larger groups have larger numbers.

Reference: Moulin, *Social Choice*, in *Handbook of Game Theory* 2 (1994), §2.2, for equal
treatment. -/
theorem isStrategyproof_iff_exists_eq_sup {e : A → ℝ} (he : StrictMono e) :
    IsStrategyproof f ↔
      ∃ a : Finset N → A, Monotone a ∧ ∀ p, f p = Finset.univ.sup fun S => a S ⊓ S.inf p := by
  refine ⟨fun hf => hf.exists_eq_sup he, fun ⟨a, ha, h⟩ p i u hu b => ?_⟩
  obtain ⟨j, hj, hle⟩ := exists_le_of_group_of_eq_sup ha h (T := {i}) (u := fun _ => u) (p := p)
    (q := Function.update p i b) (Finset.singleton_nonempty i)
    (fun j hj => by rwa [Finset.mem_singleton.1 hj])
    fun j hj => Function.update_of_ne (by simpa using hj) _ _
  exact hle

omit [Fintype N] in
/-- **No group can gain together.** If no single voter can gain by a false report, then this is also
true for groups: at least one member does not gain.

Reference: Moulin, *Social Choice*, in *Handbook of Game Theory* 2 (1994), §2.2. -/
theorem IsStrategyproof.exists_le_of_group [Finite N] {U : Type*} [Preorder U]
    (hf : IsStrategyproof f) {e : A → ℝ} (he : StrictMono e) {u : N → A → U} {p q : N → A}
    {T : Finset N} (hT : T.Nonempty) (hu : ∀ i ∈ T, IsSinglePeaked (u i) (p i))
    (hq : ∀ i, i ∉ T → q i = p i) :
    ∃ i ∈ T, u i (f q) ≤ u i (f p) := by
  have := Fintype.ofFinite N
  obtain ⟨a, ha, h⟩ := hf.exists_eq_sup he
  exact exists_le_of_group_of_eq_sup ha h hT hu hq

/-! ### Phantom voters -/

omit [BoundedOrder A] in
/-- The median of the votes and some fixed votes is strategyproof. -/
theorem isStrategyproof_of_isMedian {K : Type*} [Fintype K]
    (hK : Odd (Fintype.card N + Fintype.card K)) {b : K → A}
    (h : ∀ p, IsMedian (Sum.elim p b) (f p)) : IsStrategyproof f := by
  classical
  obtain ⟨k, hk⟩ := hK
  have hkth (p : N → A) : IsKthPeak (k + 1) (Sum.elim p b) (f p) := by
    obtain ⟨m, hm⟩ := exists_isKthPeak (k := k + 1) (by omega)
      (by rw [Fintype.card_sum]; omega) (Sum.elim p b)
    have := hm.isMedian (by rw [Fintype.card_sum]; omega) (by rw [Fintype.card_sum]; omega)
    rwa [(h p).eq_of_odd (by rw [Fintype.card_sum]; exact ⟨k, hk⟩) this]
  intro p i u hu c
  obtain ⟨j, hj, hle⟩ := (hkth p).exists_le_of_group (S := {.inl i}) (u := fun _ => u)
    (Finset.singleton_nonempty _)
    (fun j hj => by rwa [Finset.mem_singleton.1 hj])
    (fun j hj => by
      rcases j with j | j
      · exact Function.update_of_ne (by simpa using hj) _ _
      · rfl) (hkth (Function.update p i c))
  exact hle

omit [BoundedOrder A] [DecidableEq N] in
/-- The median of the votes and some fixed votes treats all voters in the same way. -/
theorem isAnonymous_of_isMedian {K : Type*} [Fintype K]
    (hK : Odd (Fintype.card N + Fintype.card K)) {b : K → A}
    (h : ∀ p, IsMedian (Sum.elim p b) (f p)) : IsAnonymous f := by
  intro σ p
  refine IsMedian.eq_of_odd (by rwa [Fintype.card_sum]) ?_ (h p)
  have := h (p ∘ σ)
  have hcard (P : A → Prop) [DecidablePred P] :
      ({i | P (Sum.elim (p ∘ σ) b i)} : Finset (N ⊕ K)).card =
        ({i | P (Sum.elim p b i)} : Finset (N ⊕ K)).card :=
    Finset.card_equiv (σ.sumCongr (Equiv.refl K)) fun i => by rcases i with i | i <;> simp
  rwa [IsMedian, hcard (· ≤ f (p ∘ σ)), hcard (f (p ∘ σ) ≤ ·)] at this

omit [LinearOrder A] [BoundedOrder A] [DecidableEq N] in
private theorem card_filter_sumElim {K : Type*} [Fintype K] (p : N → A) (b : K → A) (P : A → Prop)
    [DecidablePred P] : ({i | P (Sum.elim p b i)} : Finset (N ⊕ K)).card =
      ({i | P (p i)} : Finset N).card + ({k | P (b k)} : Finset K).card := by
  simp only [Finset.card_filter, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  congr!

omit [Fintype N] in
/-- With equal treatment, the outcome only depends on the number of members of a group. -/
private theorem IsAnonymous.extreme_eq [Finite N] (hf : IsAnonymous f) {S T : Finset N}
    (h : S.card = T.card) : f (extreme S) = f (extreme T) := by
  let σ : Equiv.Perm N := (Finset.equivOfCardEq h).extendSubtype
  rw [← hf σ (extreme T)]
  congr 1
  funext i
  by_cases hi : i ∈ S
  · have : σ i ∈ T := Equiv.extendSubtype_mem _ i hi
    simp [extreme, hi, this]
  · have : σ i ∉ T := Equiv.extendSubtype_not_mem _ i hi
    simp [extreme, hi, this]

omit [DecidableEq N] [BoundedOrder A] in
private theorem isMedian_of_le_iff {p : N → A} {b : Fin (Fintype.card N + 1) → A}
    (hb : Monotone b) {m : A} (h : ∀ c, c ≤ m ↔
      c ≤ b ⟨({i | c ≤ p i} : Finset N).card, Nat.lt_succ_of_le (Finset.card_le_univ _)⟩) :
    IsMedian (Sum.elim p b) m := by
  rw [IsMedian, card_filter_sumElim p b (· ≤ m), card_filter_sumElim p b (m ≤ ·),
    Fintype.card_sum, Fintype.card_fin]
  constructor
  · -- Look at the voters with larger peaks.
    have hsum := Finset.card_filter_add_card_filter_not (s := Finset.univ) fun i => p i ≤ m
    simp only [not_le, Finset.card_univ] at hsum
    set T : Finset N := {i | m < p i} with hT
    have hlt : T.card < Fintype.card N + 1 := Nat.lt_succ_of_le (Finset.card_le_univ _)
    have hbT : b ⟨T.card, hlt⟩ ≤ m := by
      by_contra! hgt
      obtain ⟨c, hmc, hcb, hcT⟩ : ∃ c, m < c ∧ c ≤ b ⟨T.card, hlt⟩ ∧ ∀ i ∈ T, c ≤ p i := by
        rcases T.eq_empty_or_nonempty with he | hne
        · exact ⟨_, hgt, le_rfl, by simp [he]⟩
        · obtain ⟨j, hj, hmin⟩ := T.exists_min_image p hne
          exact ⟨min (b ⟨T.card, hlt⟩) (p j), lt_min hgt (by simpa [hT] using hj),
            min_le_left _ _, fun i hi => (min_le_right _ _).trans (hmin i hi)⟩
      refine hmc.not_ge ((h c).2 (hcb.trans (hb ?_)))
      exact Finset.card_le_card fun i hi => by simpa using hcT i hi
    have hle : (Finset.Iic (⟨T.card, hlt⟩ : Fin (Fintype.card N + 1))).card ≤
        ({k | b k ≤ m} : Finset (Fin (Fintype.card N + 1))).card :=
      Finset.card_le_card fun k hk => by simpa using (hb (Finset.mem_Iic.1 hk)).trans hbT
    rw [Fin.card_Iic] at hle
    simp only at hle
    omega
  · have hle := Finset.card_le_card (s := Finset.Ici (⟨({i | m ≤ p i} : Finset N).card,
      Nat.lt_succ_of_le (Finset.card_le_univ _)⟩ : Fin (Fintype.card N + 1)))
      (t := {k | m ≤ b k}) fun k hk => by
        simpa using ((h m).1 le_rfl).trans (hb (Finset.mem_Ici.1 hk))
    rw [Fin.card_Ici] at hle
    simp only at hle
    have := Finset.card_le_univ ({i | m ≤ p i} : Finset N)
    omega

private theorem IsStrategyproof.exists_isMedian (hf : IsStrategyproof f) (ha : IsAnonymous f)
    {e : A → ℝ} (he : StrictMono e) : ∃ b : Fin (Fintype.card N + 1) → A,
      b 0 = f (fun _ => ⊥) ∧ b (Fin.last _) = f (fun _ => ⊤) ∧
        ∀ p, IsMedian (Sum.elim p b) (f p) := by
  have hex (k : Fin (Fintype.card N + 1)) : ∃ S : Finset N, S.card = k := by
    obtain ⟨S, -, hS⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset N)) (n := k)
      (Nat.le_of_lt_succ k.2)
    exact ⟨S, hS⟩
  choose S hS using hex
  refine ⟨fun k => f (extreme (S k)), ?_, ?_, fun p => isMedian_of_le_iff ?_ fun c => ?_⟩
  · have : S 0 = ∅ := Finset.card_eq_zero.1 (hS 0)
    simp only [this, extreme_empty]
  · have : S (Fin.last _) = Finset.univ := Finset.card_eq_iff_eq_univ _ |>.1 (hS (Fin.last _))
    simp only [this, extreme_univ]
  · intro k l hkl
    obtain ⟨R, hR, hRc⟩ := Finset.exists_subset_card_eq (s := S l) (n := k) (by rw [hS]; exact hkl)
    simp only
    rw [ha.extreme_eq ((hS k).trans hRc.symm)]
    exact hf.monotone_extreme he hR
  · rw [hf.le_iff_extreme he, ha.extreme_eq (T := S ⟨_, Nat.lt_succ_of_le (Finset.card_le_univ _)⟩)
      (hS ⟨_, _⟩).symm]

/-- **Moulin's theorem on phantom voters.** A rule for `n` voters is strategyproof and treats all
voters in the same way if and only if it is the median of the `n` votes and `n + 1` fixed votes.

Reference: Moulin, *Social Choice*, in *Handbook of Game Theory* 2 (1994), §2.2. -/
theorem isStrategyproof_and_isAnonymous_iff {e : A → ℝ} (he : StrictMono e) :
    IsStrategyproof f ∧ IsAnonymous f ↔
      ∃ b : Fin (Fintype.card N + 1) → A, ∀ p, IsMedian (Sum.elim p b) (f p) := by
  constructor
  · rintro ⟨hf, ha⟩
    obtain ⟨b, -, -, hb⟩ := hf.exists_isMedian ha he
    exact ⟨b, hb⟩
  · rintro ⟨b, hb⟩
    have hK : Odd (Fintype.card N + Fintype.card (Fin (Fintype.card N + 1))) := by
      rw [Fintype.card_fin]
      exact ⟨Fintype.card N, by omega⟩
    exact ⟨isStrategyproof_of_isMedian hK hb, isAnonymous_of_isMedian hK hb⟩

/-- **Phantom voters, if each option can win.** A rule for `n` voters is strategyproof, treats all
voters in the same way, and can choose each option, if and only if it is the median of the `n` votes
and `n - 1` fixed votes.

Reference: Moulin, *Social Choice*, in *Handbook of Game Theory* 2 (1994), §2.2. -/
theorem isStrategyproof_and_isAnonymous_and_surjective_iff [Nonempty N] {e : A → ℝ}
    (he : StrictMono e) :
    IsStrategyproof f ∧ IsAnonymous f ∧ Function.Surjective f ↔
      ∃ b : Fin (Fintype.card N - 1) → A, ∀ p, IsMedian (Sum.elim p b) (f p) := by
  have hN := Fintype.card_pos (α := N)
  constructor
  · rintro ⟨hf, ha, hs⟩
    obtain ⟨b, hb₀, hb₁, hb⟩ := hf.exists_isMedian ha he
    have hbot : b 0 = ⊥ := by
      obtain ⟨p, hp⟩ := hs ⊥
      rw [hb₀, ← extreme_empty]
      exact le_bot_iff.1 (((hf.le_iff_extreme he p _).2
        (hf.monotone_extreme he (Finset.empty_subset _))).trans hp.le)
    have htop : b (Fin.last _) = ⊤ := by
      obtain ⟨p, hp⟩ := hs ⊤
      rw [hb₁, ← extreme_univ]
      exact top_le_iff.1 (hp.ge.trans (((hf.le_iff_extreme he p _).1 le_rfl).trans
        (hf.monotone_extreme he (Finset.subset_univ _))))
    refine ⟨fun k => b ⟨k + 1, by omega⟩, fun p => ?_⟩
    -- The smallest and the largest fixed vote cancel.
    have key (P : A → Prop) [DecidablePred P] (o : Fin (Fintype.card N + 1))
        (ho : o = 0 ∨ o = Fin.last _) (hP : ¬ P (b o)) :
        ({k | P (b k)} : Finset (Fin (Fintype.card N + 1))).card ≤
          ({k | P (b ⟨k + 1, by omega⟩)} : Finset (Fin (Fintype.card N - 1))).card + 1 := by
      let o' : Fin (Fintype.card N + 1) := if o = 0 then Fin.last _ else 0
      refine (Finset.card_le_card (t := insert o' (Finset.image
        (fun k : Fin (Fintype.card N - 1) => (⟨k + 1, by omega⟩ : Fin (Fintype.card N + 1)))
          {k | P (b ⟨k + 1, by omega⟩)})) fun k hk => ?_).trans
        ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_image_le 1))
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      have hko : k ≠ o := fun h => hP (h ▸ hk)
      rw [Finset.mem_insert]
      by_cases hk' : k = o'
      · exact .inl hk'
      have hk₀ : (k : ℕ) ≠ 0 ∧ (k : ℕ) ≠ Fintype.card N := by
        have hne : Fin.last (Fintype.card N) ≠ 0 := fun h => hN.ne' (congrArg Fin.val h)
        rcases ho with rfl | rfl
        · rw [show o' = Fin.last _ from ite_eq_left rfl] at hk'
          exact ⟨fun h => hko (Fin.ext h), fun h => hk' (Fin.ext h)⟩
        · rw [show o' = 0 from ite_eq_right hne] at hk'
          exact ⟨fun h => hk' (Fin.ext h), fun h => hko (Fin.ext h)⟩
      refine .inr (Finset.mem_image.2 ⟨⟨k - 1, by omega⟩, ?_, Fin.ext (by simp; omega)⟩)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      convert hk
      omega
    have h := hb p
    rw [IsMedian, card_filter_sumElim p b (· ≤ f p), card_filter_sumElim p b (f p ≤ ·),
      Fintype.card_sum, Fintype.card_fin] at h
    rw [IsMedian, card_filter_sumElim p _ (· ≤ f p), card_filter_sumElim p _ (f p ≤ ·),
      Fintype.card_sum, Fintype.card_fin]
    constructor
    · rcases (le_top : f p ≤ ⊤).eq_or_lt with ht | ht
      · simp only [ht, le_top, Finset.filter_true, Finset.card_univ, Fintype.card_fin]
        omega
      · have := key (· ≤ f p) (Fin.last _) (.inr rfl) (by rw [htop]; exact ht.not_ge)
        omega
    · rcases (bot_le : ⊥ ≤ f p).eq_or_lt with ht | ht
      · simp only [ht.symm, bot_le, Finset.filter_true, Finset.card_univ, Fintype.card_fin]
        omega
      · have := key (f p ≤ ·) 0 (.inl rfl) (by rw [hbot]; exact ht.not_ge)
        omega
  · rintro ⟨b, hb⟩
    have hK : Odd (Fintype.card N + Fintype.card (Fin (Fintype.card N - 1))) := by
      rw [Fintype.card_fin]
      exact ⟨Fintype.card N - 1, by omega⟩
    refine ⟨isStrategyproof_of_isMedian hK hb, isAnonymous_of_isMedian hK hb, fun a =>
      ⟨fun _ => a, (hb _).eq_of_odd (by rwa [Fintype.card_sum]) ?_⟩⟩
    rw [IsMedian, card_filter_sumElim _ b (· ≤ a), card_filter_sumElim _ b (a ≤ ·),
      Fintype.card_sum, Fintype.card_fin]
    simp only [le_refl, Finset.filter_true, Finset.card_univ]
    omega

end

end GameTheoryLib
