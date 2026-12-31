module

public import GameTheoryLib.NormalForm.Implementation
public import GameTheoryLib.NormalForm.TwoPlayer
public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Set.Operations
public import Mathlib.Algebra.Ring.Parity

import Mathlib.Data.Finset.Max
import Mathlib.Order.Preorder.Finite

/-!
# Votes over options on a line

The options lie on a line, for example from left to right, or from cheap to expensive. Each voter
has a favorite option, the peak, and likes other options less and less with the distance from it on
each side. A median is an option with at least half of the peaks on each side, where peaks at the
option count for both sides.

By a theorem of Black, the medians are exactly the options that do not lose a vote against any other
option. Two parties that want to win an election both choose a median. The median also invites no
lies: if voters only report their peaks, then no group of voters can gain by false reports. This
holds for every rule that chooses the `k`-th smallest peak.
-/

namespace GameTheoryLib

@[expose] public section

variable {N A U : Type*} [LinearOrder A]

/-- The payoff `u` increases up to the peak `p`, and decreases after it.

Reference: Moulin, *Social Choice*, in *Handbook of Game Theory* 2 (1994), §1.3. -/
structure IsSinglePeaked [LT U] (u : A → U) (p : A) : Prop where
  /-- Up to the peak, larger options are better. -/
  lt_of_le_peak : ∀ {a b}, a < b → b ≤ p → u a < u b
  /-- After the peak, smaller options are better. -/
  lt_of_peak_le : ∀ {a b}, p ≤ a → a < b → u b < u a

/-- Between the peak and another option, all options are at least as good as this other one. -/
theorem IsSinglePeaked.le_of_mem [Preorder U] {u : A → U} {p a b : A} (h : IsSinglePeaked u p)
    (hab : p ≤ a ∧ a ≤ b ∨ b ≤ a ∧ a ≤ p) : u b ≤ u a := by
  rcases hab with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · rcases h₂.eq_or_lt with rfl | h₂
    exacts [le_rfl, (h.lt_of_peak_le h₁ h₂).le]
  · rcases h₁.eq_or_lt with rfl | h₁
    exacts [le_rfl, (h.lt_of_le_peak h₁ h₂).le]

variable [Fintype N]

/-! ### The median wins every vote -/

/-- At least half of the peaks are not larger than `m`, and at least half of them are not
smaller. -/
def IsMedian (p : N → A) (m : A) : Prop :=
  Fintype.card N ≤ 2 * ({i | p i ≤ m} : Finset N).card ∧
    Fintype.card N ≤ 2 * ({i | m ≤ p i} : Finset N).card

/-- No other option gets more votes than `a` in a direct vote between them.

Reference: Moulin, *Social Choice*, in *Handbook of Game Theory* 2 (1994), §1.3. -/
def IsWeakCondorcetWinner [LinearOrder U] (u : N → A → U) (a : A) : Prop :=
  ∀ b, ({i | u i a < u i b} : Finset N).card ≤ ({i | u i b < u i a} : Finset N).card

omit [LinearOrder A] in
private theorem card_add_card_le [LinearOrder U] (u : N → A → U) (a b : A) :
    ({i | u i a < u i b} : Finset N).card + ({i | u i b < u i a} : Finset N).card ≤
      Fintype.card N := by
  classical
  rw [← Finset.card_union_of_disjoint]
  · exact Finset.card_le_univ _
  · refine Finset.disjoint_filter.2 fun i _ h => h.not_gt

/-- **Black's theorem.** The medians are exactly the options that do not lose a direct vote.

Reference: Moulin, *Social Choice*, in *Handbook of Game Theory* 2 (1994), §1.3 (Black). -/
theorem isWeakCondorcetWinner_iff_isMedian [LinearOrder U] {u : N → A → U} {p : N → A}
    (hu : ∀ i, IsSinglePeaked (u i) (p i)) {a : A} :
    IsWeakCondorcetWinner u a ↔ IsMedian p a := by
  constructor
  · intro h
    by_contra hm
    rw [IsMedian, not_and_or, not_le, not_le] at hm
    -- If more than half of the peaks lie on one side, then the closest of them wins against `a`.
    rcases hm with hm | hm
    · have hsum := Finset.card_filter_add_card_filter_not (s := Finset.univ) fun i => p i ≤ a
      simp only [not_le, Finset.card_univ] at hsum
      obtain ⟨j, hj, hmin⟩ := Finset.exists_min_image ({i | a < p i} : Finset N) p
        (Finset.card_pos.1 (by omega))
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj hmin
      have hle : ({i | a < p i} : Finset N).card ≤ ({i | u i a < u i (p j)} : Finset N).card :=
        Finset.card_le_card fun i hi => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          exact (hu i).lt_of_le_peak hj (hmin i hi)
      have := h (p j)
      have := card_add_card_le u a (p j)
      omega
    · have hsum := Finset.card_filter_add_card_filter_not (s := Finset.univ) fun i => a ≤ p i
      simp only [not_le, Finset.card_univ] at hsum
      obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image ({i | p i < a} : Finset N) p
        (Finset.card_pos.1 (by omega))
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj hmax
      have hle : ({i | p i < a} : Finset N).card ≤ ({i | u i a < u i (p j)} : Finset N).card :=
        Finset.card_le_card fun i hi => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          exact (hu i).lt_of_peak_le (hmax i hi) hj
      have := h (p j)
      have := card_add_card_le u a (p j)
      omega
  · intro h b
    have hsum := card_add_card_le u a b
    rcases lt_trichotomy b a with hb | rfl | hb
    · have hle : ({i | a ≤ p i} : Finset N).card ≤ ({i | u i b < u i a} : Finset N).card :=
        Finset.card_le_card fun i hi => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          exact (hu i).lt_of_le_peak hb hi
      have := h.2
      omega
    · exact le_rfl
    · have hle : ({i | p i ≤ a} : Finset N).card ≤ ({i | u i b < u i a} : Finset N).card :=
        Finset.card_le_card fun i hi => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          exact (hu i).lt_of_peak_le hi hb
      have := h.1
      omega

/-- With an odd number of voters, there is at most one median. -/
theorem IsMedian.eq_of_odd {p : N → A} {m m' : A} (hN : Odd (Fintype.card N))
    (h : IsMedian p m) (h' : IsMedian p m') : m = m' := by
  classical
  have key {a b : A} (ha : IsMedian p a) (hb : IsMedian p b) : ¬ a < b := fun hab => by
    have hd : Disjoint ({i | p i ≤ a} : Finset N) ({i | b ≤ p i} : Finset N) :=
      Finset.disjoint_filter.2 fun i _ h₁ h₂ => (h₁.trans_lt hab).not_ge h₂
    have := Finset.card_le_univ (({i | p i ≤ a} : Finset N) ∪ ({i | b ≤ p i} : Finset N))
    rw [Finset.card_union_of_disjoint hd] at this
    have := ha.1
    have := hb.2
    obtain ⟨k, hk⟩ := hN
    omega
  exact le_antisymm (not_lt.1 (key h' h)) (not_lt.1 (key h h'))

/-! ### The majority has no cycles -/

/-- More than half of the voters like `a` better than `b`.

Reference: Moulin, *Social Choice*, in *Handbook of Game Theory* 2 (1994), §1.3. -/
def MajorityPrefers [LT U] [DecidableLT U] (u : N → A → U) (a b : A) : Prop :=
  Fintype.card N < 2 * ({i | u i b < u i a} : Finset N).card

/-- Two groups of voters that are together larger than the number of all voters have a common
member. -/
private theorem exists_and_of_card_lt {P Q : N → Prop} [DecidablePred P] [DecidablePred Q]
    (h : Fintype.card N < ({i | P i} : Finset N).card + ({i | Q i} : Finset N).card) :
    ∃ i, P i ∧ Q i := by
  by_contra! hno
  have hd : Disjoint ({i | P i} : Finset N) ({i | Q i} : Finset N) :=
    Finset.disjoint_filter.2 fun i _ => hno i
  have := Finset.card_le_univ (Finset.disjUnion _ _ hd)
  rw [Finset.card_disjUnion] at this
  omega

/-- An option between two others is better than one of them. -/
theorem IsSinglePeaked.lt_or_lt [Preorder U] {u : A → U} {p a b c : A} (h : IsSinglePeaked u p)
    (hab : a < b) (hbc : b < c) : u a < u b ∨ u c < u b := by
  rcases le_total b p with hb | hb
  exacts [.inl (h.lt_of_le_peak hab hb), .inr (h.lt_of_peak_le hb hbc)]

/-- **The majority has no cycles.** If a majority likes `a` better than `b`, and a majority likes
`b` better than `c`, then a majority likes `a` better than `c`.

Reference: Moulin, *Social Choice*, in *Handbook of Game Theory* 2 (1994), §1.3 (Black). -/
theorem MajorityPrefers.trans [LinearOrder U] {u : N → A → U} {p : N → A}
    (hu : ∀ i, IsSinglePeaked (u i) (p i)) {a b c : A} (hab : MajorityPrefers u a b)
    (hbc : MajorityPrefers u b c) : MajorityPrefers u a c := by
  by_contra hac
  rw [MajorityPrefers] at hab hbc hac
  have hsum := Finset.card_filter_add_card_filter_not (s := Finset.univ) fun i => u i c < u i a
  simp only [not_lt, Finset.card_univ] at hsum
  -- For each two of the three votes, some voter agrees with both.
  obtain ⟨i, hi₁, hi₂⟩ := exists_and_of_card_lt (P := fun i => u i b < u i a)
    (Q := fun i => u i c < u i b) (by omega)
  obtain ⟨j, hj₁, hj₂⟩ := exists_and_of_card_lt (P := fun i => u i b < u i a)
    (Q := fun i => u i a ≤ u i c) (by omega)
  obtain ⟨k, hk₁, hk₂⟩ := exists_and_of_card_lt (P := fun i => u i c < u i b)
    (Q := fun i => u i a ≤ u i c) (by omega)
  -- One of the options lies between the others, and it is not the worst one for this voter.
  have hne₁ : a ≠ b := fun h => hi₁.ne (by rw [h])
  have hne₂ : b ≠ c := fun h => hi₂.ne (by rw [h])
  have hne₃ : a ≠ c := fun h => (hi₂.trans hi₁).ne (by rw [h])
  have key {v : A → U} {q x y z : A} (h : IsSinglePeaked v q) (hx : v y ≤ v x) (hz : v y ≤ v z) :
      ¬ (x < y ∧ y < z ∨ z < y ∧ y < x) := by
    rintro (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩) <;> rcases h.lt_or_lt h₁ h₂ with h | h
    exacts [h.not_ge hx, h.not_ge hz, h.not_ge hz, h.not_ge hx]
  have hb := key (hu j) hj₁.le (hj₁.le.trans hj₂)
  have ha := key (hu k) (hk₂.trans hk₁.le) hk₂
  have hc := key (hu i) (hi₂.trans hi₁).le hi₂.le
  rcases hne₁.lt_or_gt with h₁ | h₁ <;> rcases hne₂.lt_or_gt with h₂ | h₂ <;>
    rcases hne₃.lt_or_gt with h₃ | h₃ <;>
    first
    | exact hb (.inl ⟨h₁, h₂⟩)
    | exact hb (.inr ⟨h₂, h₁⟩)
    | exact ha (.inl ⟨h₁, h₃⟩)
    | exact ha (.inr ⟨h₃, h₁⟩)
    | exact hc (.inl ⟨h₃, h₂⟩)
    | exact hc (.inr ⟨h₂, h₃⟩)

omit [LinearOrder A] in
/-- With an odd number of voters who are never indifferent, one of two options always has a
majority. Together with `MajorityPrefers.trans`, the majority puts all options in an order.

Reference: Moulin, *Social Choice*, in *Handbook of Game Theory* 2 (1994), §1.3 (Black). -/
theorem majorityPrefers_or_majorityPrefers [LinearOrder U] {u : N → A → U}
    (hN : Odd (Fintype.card N)) (hu : ∀ i, Function.Injective (u i)) {a b : A} (hab : a ≠ b) :
    MajorityPrefers u a b ∨ MajorityPrefers u b a := by
  have hsum := Finset.card_filter_add_card_filter_not (s := Finset.univ) fun i => u i b < u i a
  have : ({i | ¬ u i b < u i a} : Finset N) = ({i | u i a < u i b} : Finset N) := by
    ext i
    simpa using ((hu i).ne hab).le_iff_lt
  rw [this, Finset.card_univ] at hsum
  obtain ⟨k, hk⟩ := hN
  rw [MajorityPrefers, MajorityPrefers]
  omega

/-! ### The smallest peaks -/

/-- `m` is the `k`-th smallest peak. Equal peaks are counted several times. -/
def IsKthPeak (k : ℕ) (p : N → A) (m : A) : Prop :=
  m ∈ Set.range p ∧ k ≤ ({i | p i ≤ m} : Finset N).card ∧ ({i | p i < m} : Finset N).card < k

/-- If there are at least `k` voters, then there is a `k`-th smallest peak. -/
theorem exists_isKthPeak {k : ℕ} (hk₀ : 0 < k) (hk : k ≤ Fintype.card N) (p : N → A) :
    ∃ m, IsKthPeak k p m := by
  have hne : (Finset.univ : Finset N).Nonempty := Finset.card_pos.1 (hk₀.trans_le hk)
  obtain ⟨l, -, hl⟩ := Finset.exists_max_image Finset.univ p hne
  obtain ⟨j, hj, hmin⟩ := Finset.exists_min_image
    ({j | k ≤ ({i | p i ≤ p j} : Finset N).card} : Finset N) p ⟨l, by
      rw [Finset.mem_filter, Finset.filter_true_of_mem fun i hi => hl i hi]
      exact ⟨Finset.mem_univ l, hk⟩⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj hmin
  refine ⟨p j, ⟨j, rfl⟩, hj, ?_⟩
  rcases ({i | p i < p j} : Finset N).eq_empty_or_nonempty with he | hne'
  · rwa [he, Finset.card_empty]
  obtain ⟨r, hr, hmax⟩ := Finset.exists_max_image _ p hne'
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr hmax
  have : ({i | p i < p j} : Finset N) = ({i | p i ≤ p r} : Finset N) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hmax i, fun h => h.trans_lt hr⟩
  rw [this]
  by_contra! hge
  exact (hmin r hge).not_gt hr

/-- The peak in the middle is a median. For an even number of voters, both peaks in the middle are
medians. -/
theorem IsKthPeak.isMedian {k : ℕ} {p : N → A} {m : A} (h : IsKthPeak k p m)
    (h₁ : Fintype.card N ≤ 2 * k) (h₂ : 2 * k ≤ Fintype.card N + 2) : IsMedian p m := by
  obtain ⟨-, hle, hlt⟩ := h
  have hsum := Finset.card_filter_add_card_filter_not (s := Finset.univ) fun i => p i < m
  simp only [not_lt, Finset.card_univ] at hsum
  exact ⟨by omega, by omega⟩

/-- There is always a median. -/
theorem exists_isMedian [Nonempty N] (p : N → A) : ∃ m, IsMedian p m := by
  have := Fintype.card_pos (α := N)
  obtain ⟨m, hm⟩ := exists_isKthPeak (k := (Fintype.card N + 1) / 2) (by omega) (by omega) p
  exact ⟨m, hm.isMedian (by omega) (by omega)⟩

/-! ### No reason to lie -/

/-- **No group can gain by lies.** The voters report their peaks, and the `k`-th smallest report is
chosen. Let the members of a group `S` report something else. Then at least one of them does not
gain.

Reference: Moulin, *Social Choice*, in *Handbook of Game Theory* 2 (1994), §2.2. -/
theorem IsKthPeak.exists_le_of_group [Preorder U] {k : ℕ} {u : N → A → U} {p q : N → A} {m m' : A}
    {S : Finset N} (hS : S.Nonempty) (hu : ∀ i ∈ S, IsSinglePeaked (u i) (p i))
    (hq : ∀ i, i ∉ S → q i = p i) (h : IsKthPeak k p m) (h' : IsKthPeak k q m') :
    ∃ i ∈ S, u i m' ≤ u i m := by
  rcases lt_trichotomy m' m with hlt | rfl | hlt
  · by_contra! hno
    refine absurd h.2.2 (not_lt.2 (h'.2.1.trans (Finset.card_le_card fun i hi => ?_)))
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    by_cases hiS : i ∈ S
    · by_contra! hge
      exact hno i hiS ((hu i hiS).le_of_mem (.inr ⟨hlt.le, hge⟩))
    · rw [← hq i hiS]
      exact hi.trans_lt hlt
  · obtain ⟨i, hi⟩ := hS
    exact ⟨i, hi, le_rfl⟩
  · by_contra! hno
    refine absurd h'.2.2 (not_lt.2 (h.2.1.trans (Finset.card_le_card fun i hi => ?_)))
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    by_cases hiS : i ∈ S
    · exact absurd ((hu i hiS).le_of_mem (.inl ⟨hi, hlt.le⟩)) (hno i hiS)
    · rw [hq i hiS]
      exact hi.trans_lt hlt

/-- The voters report their peaks, and the `k`-th smallest report is chosen. -/
noncomputable def kthPeakMechanism {k : ℕ} (hk₀ : 0 < k) (hk : k ≤ Fintype.card N) :
    Mechanism N A where
  message _ := A
  outcome p := (exists_isKthPeak hk₀ hk p).choose

/-- The outcome is the `k`-th smallest report. -/
theorem isKthPeak_outcome {k : ℕ} (hk₀ : 0 < k) (hk : k ≤ Fintype.card N) (p : N → A) :
    IsKthPeak k p ((kthPeakMechanism hk₀ hk).outcome p) :=
  (exists_isKthPeak hk₀ hk p).choose_spec

/-- **The truth is always a best reply.** If the `k`-th smallest report is chosen, then no voter can
do better than to report the true peak, no matter what the others report.

Reference: Moulin, *Social Choice*, in *Handbook of Game Theory* 2 (1994), §2.2. -/
theorem isBestResponse_kthPeakMechanism [DecidableEq N] [Preorder U] {k : ℕ} (hk₀ : 0 < k)
    (hk : k ≤ Fintype.card N) {u : N → A → U} {i : N} {a : A} (hu : IsSinglePeaked (u i) a)
    (q : N → A) : ((kthPeakMechanism hk₀ hk).game u).IsBestResponse q i a := by
  intro (b : A)
  obtain ⟨j, hj, h⟩ := (isKthPeak_outcome hk₀ hk (Function.update q i a)).exists_le_of_group
    (S := {i}) (u := u) (Finset.singleton_nonempty i)
    (fun j hj => by
      obtain rfl := Finset.mem_singleton.1 hj
      rwa [Function.update_self])
    (fun j hj => by
      have hj : j ≠ i := by simpa using hj
      rw [Function.update_of_ne hj, Function.update_of_ne hj])
    (isKthPeak_outcome hk₀ hk (Function.update q i b))
  obtain rfl := Finset.mem_singleton.1 hj
  exact h

/-- If the `k`-th smallest report is chosen, then the true reports are a Nash equilibrium. -/
theorem isNashEquilibrium_kthPeakMechanism [DecidableEq N] [Preorder U] {k : ℕ} (hk₀ : 0 < k)
    (hk : k ≤ Fintype.card N) {u : N → A → U} {p : N → A}
    (hu : ∀ i, IsSinglePeaked (u i) (p i)) :
    ((kthPeakMechanism hk₀ hk).game u).IsNashEquilibrium p :=
  StrategicGame.isNashEquilibrium_iff_isBestResponse.2 fun i =>
    isBestResponse_kthPeakMechanism hk₀ hk (hu i) p

/-! ### Two parties -/

/-- Two parties choose options. Each voter votes for the party with the better option, and does not
vote if both are equally good. The payoff of the second party is the number of its votes minus the
number of votes for the first party.

Reference: Gabszewicz & Thisse, *Location*, in *Handbook of Game Theory* 1 (1992), §4, where voters
are customers of two shops. -/
def partyGame [LinearOrder U] (u : N → A → U) : ZeroSumGame A A ℤ where
  cost a b := ({i | u i a < u i b} : Finset N).card - ({i | u i b < u i a} : Finset N).card

/-- **The median voter theorem.** Two parties are in an equilibrium if and only if both of them
choose a median.

Reference: Gabszewicz & Thisse, *Location*, in *Handbook of Game Theory* 1 (1992), Proposition 5,
for two shops and a continuous distribution of customers. -/
theorem isSaddlePoint_partyGame_iff [LinearOrder U] {u : N → A → U} {p : N → A}
    (hu : ∀ i, IsSinglePeaked (u i) (p i)) {a b : A} :
    (partyGame u).IsSaddlePoint a b ↔ IsMedian p a ∧ IsMedian p b := by
  rw [← isWeakCondorcetWinner_iff_isMedian hu, ← isWeakCondorcetWinner_iff_isMedian hu]
  simp only [ZeroSumGame.IsSaddlePoint, partyGame, IsWeakCondorcetWinner]
  constructor
  · intro h
    exact ⟨fun c => by have := h b c; omega, fun c => by have := h c a; omega⟩
  · rintro ⟨ha, hb⟩ a' b'
    have := ha b'
    have := hb a'
    omega

end

end GameTheoryLib
