module

public import GameTheoryLib.Coalitional.Amendments
public import GameTheoryLib.Coalitional.WeightedMajority
public import GameTheoryLib.NormalForm.SinglePeaked

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Does the order of the votes matter?

The winner of an agenda often depends on the agenda. Here we look at cases in which the order of the
votes does not matter. The voters look ahead.

**Votes on amendments.** The status quo comes last. Suppose that it does not defeat option `a`, and
that `a` defeats all other options which are not defeated by the status quo. Then `a` wins for each
order of the other options (`Agenda.winner_amendments_concat`).

**Votes issue by issue.** An outcome has a value for each issue. There is one vote for each issue:
keep the old value or take the new one (`Agenda.issueByIssue`). If no change of a single issue can
win against the same outcome without this change, then nothing changes, for each order of the issues
(`Agenda.winner_issueByIssue`). In particular, let the preferences of each voter be single-peaked on
each issue, with a peak that does not depend on the other issues. Then the medians of the peaks are
an outcome that no votes issue by issue can change (`winner_issueByIssue_of_isMedian`, a theorem of
Kramer).

**Projects.** Each voter has a project. Its benefits are only for this voter, but all voters share
the costs. With votes on amendments, the cheapest projects win which are just enough for a majority
(`Projects.winner_amendments`). With votes issue by issue, all projects are rejected
(`Projects.winner_issueByIssue`). A majority prefers the first result
(`Projects.defeats_cheapest`).

Reference: Banks, *Strategic aspects of political systems*, in: *Handbook of Game Theory* 3 (2002),
ch. 59, §§3–4, Propositions 5–7.
-/

namespace GameTheoryLib

public section

namespace Agenda

variable {A : Type*} {R : A → A → Prop}

/-- **Votes on amendments, with the status quo at the end.** The status quo `s` does not defeat `a`.
Each other option is defeated by `s` or by `a`. Then `a` wins for each order of the other options.

Reference: Banks, *Strategic aspects of political systems* (2002), §3, Condition C. -/
theorem winner_amendments_concat (hR : ∀ a b, R a b → ¬ R b a) {a s : A} (ha : ¬ R s a)
    (has : R a s) {x : A} {l : List A} (hl : ∀ b ∈ x :: l, b ≠ a → R s b ∨ R a b)
    (hmem : a ∈ x :: l) : (amendments x (l ++ [s])).winner R = a := by
  -- The winner is `s` or an option which `s` does not defeat.
  have key (x : A) (l : List A) (hl : ∀ b ∈ x :: l, b ≠ a → R s b ∨ R a b) :
      ((amendments x (l ++ [s])).winner R = a ∨ R a ((amendments x (l ++ [s])).winner R)) ∧
        (a ∈ x :: l → (amendments x (l ++ [s])).winner R = a) := by
    induction l generalizing x with
    | nil =>
      by_cases h : R s x
      · have e : (amendments x ([] ++ [s])).winner R = s := ite_eq_left h
        rw [e]
        exact ⟨.inr has, fun hxa => absurd h (List.mem_singleton.1 hxa ▸ ha)⟩
      · have e : (amendments x ([] ++ [s])).winner R = x := ite_eq_right h
        rw [e]
        refine ⟨?_, fun hxa => (List.mem_singleton.1 hxa).symm⟩
        by_cases hx : x = a
        · exact .inl hx
        · exact .inr ((hl x (by simp) hx).resolve_left h)
    | cons y l ih =>
      have hx := ih x fun b hb => hl b (by
        rcases List.mem_cons.1 hb with rfl | hb <;> simp [*])
      have hy := ih y fun b hb => hl b (List.mem_cons_of_mem _ hb)
      have hirr : ¬ R a a := fun h => hR _ _ h h
      simp only [List.cons_append, amendments, winner]
      refine ⟨?_, fun h => ?_⟩
      · split_ifs
        exacts [hy.1, hx.1]
      · by_cases hyl : a ∈ y :: l
        · rw [hy.2 hyl]
          rcases hx.1 with h' | h'
          · rw [h', ite_self]
          · rw [ite_eq_left h']
        · have hxa : a ∈ x :: l := by
            rcases List.mem_cons.1 h with h | h
            · exact List.mem_cons.2 (.inl h)
            · exact absurd h hyl
          rw [hx.2 hxa]
          refine ite_eq_right fun h' => ?_
          rcases hy.1 with h'' | h''
          · exact hirr (h'' ▸ h')
          · exact hR _ _ h'' h'
  exact (key x l hl).2 hmem

variable {K V : Type*} [DecidableEq K]

/-- The agenda for votes issue by issue. The list contains the issues in the order of the votes. In
the vote on issue `k`, the left part keeps the value of `x`, and the right part takes the value of
`y`.

Reference: Banks, *Strategic aspects of political systems* (2002), §§3–4. -/
@[expose]
def issueByIssue (y : K → V) : List K → (K → V) → Agenda (K → V)
  | [], x => leaf x
  | k :: l, x => node (issueByIssue y l x) (issueByIssue y l (Function.update x k (y k)))

/-- **Nothing changes.** Suppose that no single change can win against the same outcome without this
change. Then the old outcome wins, for each order of the issues.

Reference: Banks, *Strategic aspects of political systems* (2002), §3, Condition S. -/
theorem winner_issueByIssue {R : (K → V) → (K → V) → Prop} {x y : K → V}
    (h : ∀ z k, z k = x k → ¬ R (Function.update z k (y k)) z) {l : List K} (hl : l.Nodup) :
    (issueByIssue y l x).winner R = x := by
  have key (l : List K) (hl : l.Nodup) (z : K → V) (hz : ∀ k ∈ l, z k = x k) :
      (issueByIssue y l z).winner R = z := by
    induction l generalizing z with
    | nil => rfl
    | cons k l ih =>
      obtain ⟨hk, hl⟩ := List.nodup_cons.1 hl
      rw [issueByIssue, winner, ih hl z fun j hj => hz j (List.mem_cons_of_mem _ hj),
        ih hl (Function.update z k (y k)) fun j hj => by
          have hjk : j ≠ k := fun h => hk (h ▸ hj)
          rw [Function.update_of_ne hjk, hz j (List.mem_cons_of_mem _ hj)]]
      exact ite_eq_right (h z k (hz k List.mem_cons_self))
  exact key l hl x fun _ _ => rfl

end Agenda

section Majority

open CoalitionalGame

variable {N A U : Type*} {q : ℕ} {hq : 0 < q}

private theorem worth_majority_iff (S : Finset N) :
    (majorityGame q hq fun _ : N => 1).worth S = 1 ↔ q ≤ S.card := by
  simp [majorityGame]

/-- With equal votes, option `a` defeats option `b` if enough voters like it better. -/
theorem defeats_majorityGame_iff [Fintype N] [Preorder U] [DecidableLT U] {u : N → A → U}
    {a b : A} : (majorityGame q hq fun _ : N => 1).Defeats u a b ↔
      q ≤ ({i | u i b < u i a} : Finset N).card := by
  constructor
  · rintro ⟨S, hS, h⟩
    exact (worth_majority_iff S).1 hS |>.trans
      (Finset.card_le_card fun i hi => by simpa using h i hi)
  · exact fun h => ⟨_, (worth_majority_iff _).2 h, fun i hi => by simpa using hi⟩

variable {K V : Type*} [DecidableEq K] [LinearOrder V] [Fintype N]

/-- **The medians on all issues are stable.** More than half of the voters are needed for a change.
On each issue, the preferences of each voter are single-peaked, and the peak does not depend on the
other issues. Let `x` be a median of the peaks on each issue. Then votes issue by issue about
another outcome `y` do not change anything, for each order of the issues.

Reference: Banks, *Strategic aspects of political systems* (2002), Proposition 7, after Kramer
(1972). -/
theorem winner_issueByIssue_of_isMedian [LinearOrder U] (hq' : Fintype.card N < 2 * q)
    {u : N → (K → V) → U} {p : N → K → V}
    (hu : ∀ i z k, IsSinglePeaked (fun v => u i (Function.update z k v)) (p i k)) {x : K → V}
    (hx : ∀ k, IsMedian (fun i => p i k) (x k)) (y : K → V) {l : List K} (hl : l.Nodup) :
    (Agenda.issueByIssue y l x).winner ((majorityGame q hq fun _ : N => 1).Defeats u) = x := by
  refine Agenda.winner_issueByIssue (fun z k hz => ?_) hl
  rw [defeats_majorityGame_iff, not_le]
  have hself (i : N) : u i z = u i (Function.update z k (x k)) := by
    rw [← hz, Function.update_eq_self]
  -- All voters with a peak on the other side vote against the change.
  have hcount (s : Finset N) (hs : Fintype.card N ≤ 2 * s.card)
      (hno : ∀ i ∈ s, ¬ u i z < u i (Function.update z k (y k))) :
      ({i | u i z < u i (Function.update z k (y k))} : Finset N).card < q := by
    classical
    have hdisj : Disjoint ({i | u i z < u i (Function.update z k (y k))} : Finset N) s :=
      Finset.disjoint_left.2 fun i hi hi' => hno i hi' (by simpa using hi)
    have := Finset.card_le_univ (({i | u i z < u i (Function.update z k (y k))} : Finset N) ∪ s)
    rw [Finset.card_union_of_disjoint hdisj] at this
    omega
  rcases lt_trichotomy (x k) (y k) with hlt | heq | hlt
  · refine hcount _ (hx k).1 fun i hi => ?_
    rw [hself]
    exact ((hu i z k).lt_of_peak_le (by simpa using hi) hlt).not_gt
  · refine hcount Finset.univ (by rw [Finset.card_univ]; omega) fun i _ => ?_
    rw [hself, heq]
    exact lt_irrefl _
  · refine hcount _ (hx k).2 fun i hi => ?_
    rw [hself]
    exact ((hu i z k).lt_of_le_peak hlt (by simpa using hi)).not_gt

/-- **Kramer's theorem.** Under the same conditions, there is an outcome which votes issue by issue
cannot change.

Reference: Banks, *Strategic aspects of political systems* (2002), Proposition 7, after Kramer
(1972). -/
theorem exists_forall_winner_issueByIssue [Nonempty N] [LinearOrder U]
    (hq' : Fintype.card N < 2 * q) {u : N → (K → V) → U} {p : N → K → V}
    (hu : ∀ i z k, IsSinglePeaked (fun v => u i (Function.update z k v)) (p i k)) :
    ∃ x : K → V, ∀ (y : K → V) (l : List K), l.Nodup →
      (Agenda.issueByIssue y l x).winner ((majorityGame q hq fun _ : N => 1).Defeats u) = x := by
  choose x hx using fun k => exists_isMedian fun i => p i k
  exact ⟨x, fun y l hl => winner_issueByIssue_of_isMedian hq' hu hx y hl⟩

end Majority

/-! ### Projects with shared costs -/

/-- There are `2 * m + 1` voters, and each of them has a project. The projects are sorted by their
costs.

Reference: Banks, *Strategic aspects of political systems* (2002), §3, the problem `DP`, after
Ferejohn, Fiorina and McKelvey (1987). -/
structure Projects (m : ℕ) where
  /-- The benefit of each project for its voter. -/
  benefit : Fin (2 * m + 1) → ℝ
  /-- The cost of each project. -/
  cost : Fin (2 * m + 1) → ℝ
  cost_pos : ∀ i, 0 < cost i
  strictMono_cost : StrictMono cost

namespace Projects

open CoalitionalGame

variable {m : ℕ} (P : Projects m)

/-- The share of each voter in the costs of the projects in `x`. -/
@[expose] noncomputable def share (x : Fin (2 * m + 1) → Bool) : ℝ :=
  (∑ j, if x j then P.cost j else 0) / (2 * m + 1)

/-- The utility of a voter: the benefit of the own project, minus the share in all costs.

Reference: Banks, *Strategic aspects of political systems* (2002), §3. -/
@[expose] noncomputable def utility (i : Fin (2 * m + 1)) (x : Fin (2 * m + 1) → Bool) : ℝ :=
  (if x i then P.benefit i else 0) - P.share x

/-- The `m + 1` cheapest projects. -/
@[expose] def cheapest (m : ℕ) (i : Fin (2 * m + 1)) : Bool := decide (i.val ≤ m)

/-- No project. -/
@[expose] def nothing (m : ℕ) (_ : Fin (2 * m + 1)) : Bool := false

/-- An outcome defeats another one if more than half of the voters like it better. -/
@[expose] def Defeats : (Fin (2 * m + 1) → Bool) → (Fin (2 * m + 1) → Bool) → Prop :=
  (majorityGame (m + 1) m.succ_pos fun _ : Fin (2 * m + 1) => 1).Defeats P.utility

variable {P} {x y : Fin (2 * m + 1) → Bool}

private theorem defeats_iff : P.Defeats x y ↔
    m + 1 ≤ ({i | P.utility i y < P.utility i x} : Finset (Fin (2 * m + 1))).card :=
  defeats_majorityGame_iff

private theorem not_defeats_of_defeats (x y : Fin (2 * m + 1) → Bool) (h : P.Defeats x y) :
    ¬ P.Defeats y x := by
  rw [defeats_iff] at h ⊢
  intro h'
  have hdisj : Disjoint ({i | P.utility i y < P.utility i x} : Finset (Fin (2 * m + 1)))
      ({i | P.utility i x < P.utility i y} : Finset (Fin (2 * m + 1))) :=
    Finset.disjoint_filter.2 fun i _ h => h.not_gt
  have := Finset.card_le_univ (({i | P.utility i y < P.utility i x} : Finset (Fin (2 * m + 1))) ∪
    ({i | P.utility i x < P.utility i y} : Finset (Fin (2 * m + 1))))
  rw [Finset.card_union_of_disjoint hdisj, Fintype.card_fin] at this
  omega

private theorem share_pos {j : Fin (2 * m + 1)} (hj : x j = true) : 0 < P.share x := by
  refine div_pos (Finset.sum_pos' (fun i _ => ?_) ⟨j, Finset.mem_univ j, ?_⟩) (by positivity)
  · split_ifs
    exacts [(P.cost_pos i).le, le_rfl]
  · simpa [hj] using P.cost_pos j

private theorem utility_nothing (i : Fin (2 * m + 1)) : P.utility i (nothing m) = 0 := by
  simp [utility, share, nothing]

private theorem card_cheapest :
    ({i | cheapest m i = true} : Finset (Fin (2 * m + 1))).card = m + 1 := by
  have : ({i | cheapest m i = true} : Finset (Fin (2 * m + 1))) =
      Finset.Iic (⟨m, by omega⟩ : Fin (2 * m + 1)) := by
    ext i
    simp [cheapest, Fin.le_def]
  rw [this, Fin.card_Iic]

/-- With few projects, more than half of the voters only pay. -/
private theorem defeats_nothing (hx : x ≠ nothing m)
    (hcard : ({i | x i = true} : Finset (Fin (2 * m + 1))).card ≤ m) :
    P.Defeats (nothing m) x := by
  obtain ⟨j, hj⟩ : ∃ j, x j = true := by
    by_contra! h
    exact hx (funext fun i => by simpa [nothing] using h i)
  rw [defeats_iff]
  have hsum := Finset.card_filter_add_card_filter_not (s := Finset.univ) fun i => x i = true
  rw [Finset.card_univ, Fintype.card_fin] at hsum
  refine le_trans (by omega) (Finset.card_le_card (s := {i | ¬ x i = true}) fun i hi => ?_)
  have hi' : ¬ x i = true := by simpa using hi
  have := P.share_pos hj
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [utility_nothing, utility, ite_eq_right hi']
  linarith

/-- The cheapest projects cost less than other projects for a majority. -/
private theorem share_cheapest_lt (hx : x ≠ cheapest m)
    (hcard : m + 1 ≤ ({i | x i = true} : Finset (Fin (2 * m + 1))).card) :
    P.share (cheapest m) < P.share x := by
  set S : Finset (Fin (2 * m + 1)) := {i | cheapest m i = true} with hS
  set T : Finset (Fin (2 * m + 1)) := {i | x i = true} with hT
  have hST : S.card ≤ T.card := card_cheapest.trans_le hcard
  have hsdiff : (S \ T).card ≤ (T \ S).card := by
    have h₁ := Finset.card_sdiff_add_card_inter S T
    have h₂ := Finset.card_sdiff_add_card_inter T S
    rw [Finset.inter_comm] at h₂
    omega
  have hne : (T \ S).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have hTS : T ⊆ S := Finset.sdiff_eq_empty_iff_subset.1 h
    have heq := Finset.eq_of_subset_of_card_le hTS hST
    refine hx (funext fun i => Bool.eq_iff_iff.2 ?_)
    have := Finset.ext_iff.1 heq i
    simpa [hS, hT] using this
  let c := P.cost ⟨m, by omega⟩
  have hc : 0 < c := P.cost_pos _
  have h₁ : ∑ i ∈ S \ T, P.cost i ≤ (S \ T).card * c := by
    rw [← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun i hi => P.strictMono_cost.monotone ?_
    have := (Finset.mem_sdiff.1 hi).1
    simpa [hS, cheapest, Fin.le_def] using this
  have h₂ : (T \ S).card * c < ∑ i ∈ T \ S, P.cost i := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_lt_sum_of_nonempty hne fun i hi => P.strictMono_cost ?_
    have := (Finset.mem_sdiff.1 hi).2
    simpa [hS, cheapest, Fin.lt_def] using this
  have h₃ : ((S \ T).card : ℝ) * c ≤ (T \ S).card * c :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.2 hsdiff) hc.le
  have hsum : ∑ i ∈ S, P.cost i < ∑ i ∈ T, P.cost i := by
    rw [← Finset.sum_inter_add_sum_sdiff S T, ← Finset.sum_inter_add_sum_sdiff T S,
      Finset.inter_comm T S]
    linarith
  rw [share, share, ← Finset.sum_filter, ← Finset.sum_filter]
  exact div_lt_div_of_pos_right hsum (by positivity)

private theorem defeats_of_ne (hu : ∀ i, cheapest m i = true → 0 < P.utility i (cheapest m))
    (hx : x ≠ cheapest m)
    (hcard : m + 1 ≤ ({i | x i = true} : Finset (Fin (2 * m + 1))).card) :
    P.Defeats (cheapest m) x := by
  rw [defeats_iff, ← card_cheapest]
  refine Finset.card_le_card fun i hi => ?_
  have hi' : cheapest m i = true := by simpa using hi
  have hlt := share_cheapest_lt (P := P) hx hcard
  have h₀ := P.share_pos hi'
  have h₁ := hu i hi'
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  simp only [utility, hi', ite_true] at h₁ ⊢
  split_ifs <;> linarith

/-- A majority prefers the cheapest projects to no projects, if the voters with these projects gain.

Reference: Banks, *Strategic aspects of political systems* (2002), §3. -/
theorem defeats_cheapest (hu : ∀ i, cheapest m i = true → 0 < P.utility i (cheapest m)) :
    P.Defeats (cheapest m) (nothing m) := by
  rw [defeats_iff, ← card_cheapest]
  refine Finset.card_le_card fun i hi => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [utility_nothing]
  exact hu i (by simpa using hi)

/-- **Votes on amendments.** The last vote is against the status quo without any projects. Then the
cheapest projects for a majority win, for each order of the other options.

Reference: Banks, *Strategic aspects of political systems* (2002), Proposition 5. -/
theorem winner_amendments (hu : ∀ i, cheapest m i = true → 0 < P.utility i (cheapest m))
    {l : List (Fin (2 * m + 1) → Bool)} (hx : nothing m ∉ x :: l) (hl : cheapest m ∈ x :: l) :
    (Agenda.amendments x (l ++ [nothing m])).winner P.Defeats = cheapest m := by
  have h := P.defeats_cheapest hu
  refine Agenda.winner_amendments_concat not_defeats_of_defeats (not_defeats_of_defeats _ _ h) h
    (fun b hb hne => ?_) hl
  rcases Nat.lt_or_ge m ({i | b i = true} : Finset (Fin (2 * m + 1))).card with hcard | hcard
  · exact .inr (defeats_of_ne hu hne hcard)
  · exact .inl (defeats_nothing (fun h => hx (h ▸ hb)) hcard)

/-- **Votes project by project.** If there are at least three voters, then all projects are
rejected, for each order of the projects.

Reference: Banks, *Strategic aspects of political systems* (2002), Proposition 6. -/
theorem winner_issueByIssue (hm : 0 < m) {l : List (Fin (2 * m + 1))} (hl : l.Nodup) :
    (Agenda.issueByIssue (fun _ => true) l (nothing m)).winner P.Defeats = nothing m := by
  refine Agenda.winner_issueByIssue (fun z k hz => ?_) hl
  have hz' : z k = false := hz
  rw [defeats_iff, not_le]
  -- Only the voter with this project can gain.
  have hsub : ({i | P.utility i z < P.utility i (Function.update z k true)} :
      Finset (Fin (2 * m + 1))) ⊆ {k} := by
    intro i hi
    rw [Finset.mem_singleton]
    by_contra hik
    have hlt : P.utility i z < P.utility i (Function.update z k true) := by
      simpa using hi
    have hshare : P.share z ≤ P.share (Function.update z k true) := by
      refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun j _ => ?_) (by positivity)
      rcases eq_or_ne j k with rfl | hj
      · simpa [hz'] using (P.cost_pos j).le
      · simp [hj]
    simp only [utility, Function.update_of_ne hik] at hlt
    linarith
  have := Finset.card_le_card hsub
  rw [Finset.card_singleton] at this
  omega

end Projects

end

end GameTheoryLib
