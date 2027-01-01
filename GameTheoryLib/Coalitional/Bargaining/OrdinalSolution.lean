module

public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.MetricSpace.Bounded

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Order.Bornology
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.Sequences

/-!
# Three players can bargain with rankings only

A solution of a bargaining problem is *ordinal* if it only uses how each player orders the outcomes.
For two players, no ordinal solution gives both of them a gain. For three players, there is one.
This is a theorem of Shapley.

The idea is a construction with the boundary of the problem. For every point `p`, we look for a
point `q` such that each player can go back from `q` to `p` and the result is on the boundary. So
the points `(p 0, q 1, q 2)`, `(q 0, p 1, q 2)` and `(q 0, q 1, p 2)` are all efficient. We say that
`q` *balances* `p`. If `p` is inside of the problem, then `q` is outside. Then the point that
balances `q` is inside again, and it is better than `p` for everybody. We start with the
disagreement point and repeat this. The limit is the solution.

The construction only uses comparisons of payoffs, so the solution is ordinal. It also treats all
players in the same way.
-/

open Filter Function Set Topology

namespace GameTheoryLib

namespace OrdinalBargaining

public section

section Problem

variable {N : Type*}

/-- The possible agreements that cannot be improved for all players.

Reference: Thomson, *Cooperative Models of Bargaining* (1994), §2. -/
@[expose] def boundary (S : Set (N → ℝ)) : Set (N → ℝ) := {x ∈ S | ¬∃ z ∈ S, ∀ i, x i < z i}

/-- A bargaining problem with the possible agreements `S` and the disagreement point `d`. Every
player can give up payoffs. If a player does this, then a gain for everybody becomes possible. The
set does not have to be convex.

Reference: Thomson, *Cooperative Models of Bargaining* (1994), §§2 and 4.2. -/
structure IsProblem (S : Set (N → ℝ)) (d : N → ℝ) : Prop where
  isCompact : IsCompact S
  le : ∀ x ∈ S, d ≤ x
  exists_lt : ∃ x ∈ S, ∀ i, d i < x i
  mem_of_le : ∀ x ∈ S, ∀ y, d ≤ y → y ≤ x → y ∈ S
  exists_lt_of_ne : ∀ x ∈ S, ∀ y, d ≤ y → y ≤ x → y ≠ x → ∃ z ∈ S, ∀ i, y i < z i

variable {S : Set (N → ℝ)} {d : N → ℝ}

theorem boundary_subset : boundary S ⊆ S := fun _ h => h.1

/-- Two different agreements on the boundary cannot be compared. -/
theorem IsProblem.eq_of_le (h : IsProblem S d) {x y : N → ℝ} (hx : x ∈ boundary S) (hy : y ∈ S)
    (hxy : x ≤ y) : x = y := by
  by_contra hne
  exact hx.2 (h.exists_lt_of_ne y hy x (h.le x hx.1) hxy hne)

theorem IsProblem.disagreement_mem (h : IsProblem S d) : d ∈ S := by
  obtain ⟨x, hx, hlt⟩ := h.exists_lt
  exact h.mem_of_le x hx d le_rfl fun i => (hlt i).le

private theorem isClosed_notBelow [Finite N] : IsClosed {x : N → ℝ | ¬∃ z ∈ S, ∀ i, x i < z i} := by
  have : {x : N → ℝ | ¬∃ z ∈ S, ∀ i, x i < z i} = (⋃ z ∈ S, {x | ∀ i, x i < z i})ᶜ := by
    ext x
    simp
  rw [this, isClosed_compl_iff]
  refine isOpen_biUnion fun z _ => ?_
  have : {x : N → ℝ | ∀ i, x i < z i} = ⋂ i, {x | x i < z i} := by
    ext x
    simp
  rw [this]
  exact isOpen_iInter_of_finite fun i => isOpen_lt (continuous_apply i) continuous_const

theorem IsProblem.isClosed_boundary [Finite N] (h : IsProblem S d) : IsClosed (boundary S) :=
  h.isCompact.isClosed.inter isClosed_notBelow

private theorem notBelow_of_le {x y : N → ℝ} (hx : ¬∃ z ∈ S, ∀ i, x i < z i) (hxy : x ≤ y) :
    ¬∃ z ∈ S, ∀ i, y i < z i :=
  fun ⟨z, hz, h⟩ => hx ⟨z, hz, fun i => (hxy i).trans_lt (h i)⟩

/-- A path from a possible agreement to a point that is not inside crosses the boundary. -/
private theorem IsProblem.exists_mem_boundary [Finite N] (h : IsProblem S d) {γ : ℝ → N → ℝ}
    (hγ : Continuous γ) {l u : ℝ} (hlu : l ≤ u) (hd : ∀ t ∈ Icc l u, d ≤ γ t) (hl : γ l ∈ S)
    (hu : ¬∃ z ∈ S, ∀ i, γ u i < z i) : ∃ t ∈ Icc l u, γ t ∈ boundary S := by
  obtain ⟨t, ht, h₁, h₂⟩ := isPreconnected_closed_iff.1 (isPreconnected_Icc (a := l) (b := u))
    (γ ⁻¹' S) (γ ⁻¹' {x | ¬∃ z ∈ S, ∀ i, x i < z i}) (h.isCompact.isClosed.preimage hγ)
    (isClosed_notBelow.preimage hγ) (fun t ht => by
      by_cases hb : ∃ z ∈ S, ∀ i, γ t i < z i
      · obtain ⟨z, hz, hlt⟩ := hb
        exact .inl (h.mem_of_le z hz _ (hd t ht) fun i => (hlt i).le)
      · exact .inr hb) ⟨l, left_mem_Icc.2 hlu, hl⟩ ⟨u, right_mem_Icc.2 hlu, hu⟩
  exact ⟨t, ht, h₁, h₂⟩

/-- The point `q` *balances* `p`: if any player goes back from `q` to `p`, then the result is on the
boundary.

Reference: Thomson, *Cooperative Models of Bargaining* (1994), Theorem 6. -/
@[expose] def Balances [DecidableEq N] (S : Set (N → ℝ)) (p q : N → ℝ) : Prop :=
  ∀ i, update q i (p i) ∈ boundary S

open Classical in
/-- The point that balances `p`, if there is one. -/
@[expose] noncomputable def balance [DecidableEq N] (S : Set (N → ℝ)) (p : N → ℝ) : N → ℝ :=
  if h : ∃ q, Balances S p q then h.choose else p

/-- Balance a point two times. This leads from an inner point to a better one. -/
@[expose] noncomputable def improve [DecidableEq N] (S : Set (N → ℝ)) (p : N → ℝ) : N → ℝ :=
  balance S (balance S p)

/-- The **ordinal solution**. Start with the disagreement point, and improve it again and again.

Reference: Thomson, *Cooperative Models of Bargaining* (1994), Theorem 6. -/
@[expose] noncomputable def ordinalSolution [DecidableEq N] (S : Set (N → ℝ)) (d : N → ℝ) : N → ℝ :=
  fun i => ⨆ n : ℕ, (improve S)^[n] d i

end Problem

section Three

variable {S : Set (Fin 3 → ℝ)} {d p q x : Fin 3 → ℝ}

theorem balances_iff : Balances S p q ↔ ![p 0, q 1, q 2] ∈ boundary S ∧
    ![q 0, p 1, q 2] ∈ boundary S ∧ ![q 0, q 1, p 2] ∈ boundary S := by
  have h₀ : update q 0 (p 0) = ![p 0, q 1, q 2] := by
    funext i
    fin_cases i <;> simp
  have h₁ : update q 1 (p 1) = ![q 0, p 1, q 2] := by
    funext i
    fin_cases i <;> simp
  have h₂ : update q 2 (p 2) = ![q 0, q 1, p 2] := by
    funext i
    fin_cases i <;> simp
  rw [Balances, Fin.forall_fin_succ, Fin.forall_fin_two]
  change update q 0 (p 0) ∈ _ ∧ update q 1 (p 1) ∈ _ ∧ update q 2 (p 2) ∈ _ ↔ _
  rw [h₀, h₁, h₂]

private theorem vec_le {a b c a' b' c' : ℝ} (ha : a ≤ a') (hb : b ≤ b') (hc : c ≤ c') :
    (![a, b, c] : Fin 3 → ℝ) ≤ ![a', b', c'] := by
  intro i
  fin_cases i
  exacts [ha, hb, hc]

private theorem vec_eq {a b c a' b' c' : ℝ} (h : (![a, b, c] : Fin 3 → ℝ) = ![a', b', c']) :
    a = a' ∧ b = b' ∧ c = c' :=
  ⟨congrFun h 0, congrFun h 1, congrFun h 2⟩

private theorem IsProblem.lt_of_lt (h : IsProblem S d) {a b c a' b' c' : ℝ}
    (hx : ![a, b, c] ∈ boundary S) (hy : ![a', b', c'] ∈ boundary S) :
    (a = a' → b < b' → c' < c) ∧ (b = b' → a < a' → c' < c) ∧ (c = c' → a < a' → b' < b) := by
  refine ⟨fun h₁ h₂ => ?_, fun h₁ h₂ => ?_, fun h₁ h₂ => ?_⟩ <;> by_contra! h₃
  · exact h₂.ne (vec_eq (h.eq_of_le hx hy.1 (vec_le h₁.le h₂.le h₃))).2.1
  · exact h₂.ne (vec_eq (h.eq_of_le hx hy.1 (vec_le h₂.le h₁.le h₃))).1
  · exact h₂.ne (vec_eq (h.eq_of_le hx hy.1 (vec_le h₂.le h₃ h₁.le))).1

/-- At most one point balances `p`. -/
theorem Balances.unique (h : IsProblem S d) (hq : Balances S p q) (hx : Balances S p x) :
    q = x := by
  have key {q x : Fin 3 → ℝ} (hq : Balances S p q) (hx : Balances S p x) : ¬ q 0 < x 0 := by
    intro hlt
    obtain ⟨h₀, h₁, h₂⟩ := balances_iff.1 hq
    obtain ⟨k₀, k₁, k₂⟩ := balances_iff.1 hx
    have e₁ := (h.lt_of_lt h₂ k₂).2.2 rfl hlt
    have e₂ := (h.lt_of_lt h₁ k₁).2.1 rfl hlt
    exact lt_asymm e₂ ((h.lt_of_lt k₀ h₀).1 rfl e₁)
  have h₀ : q 0 = x 0 := le_antisymm (not_lt.1 (key hx hq)) (not_lt.1 (key hq hx))
  obtain ⟨-, h₁, h₂⟩ := balances_iff.1 hq
  obtain ⟨-, k₁, k₂⟩ := balances_iff.1 hx
  rw [h₀] at h₁ h₂
  funext i
  fin_cases i
  · exact h₀
  · rcases le_total (q 1) (x 1) with hle | hle
    · exact (vec_eq (h.eq_of_le h₂ k₂.1 (vec_le le_rfl hle le_rfl))).2.1
    · exact (vec_eq (h.eq_of_le k₂ h₂.1 (vec_le le_rfl hle le_rfl))).2.1.symm
  · rcases le_total (q 2) (x 2) with hle | hle
    · exact (vec_eq (h.eq_of_le h₁ k₁.1 (vec_le le_rfl le_rfl hle))).2.2
    · exact (vec_eq (h.eq_of_le k₁ h₁.1 (vec_le le_rfl le_rfl hle))).2.2.symm

theorem Balances.balance_eq (h : IsProblem S d) (hq : Balances S p q) : balance S p = q := by
  have hex : ∃ q, Balances S p q := ⟨q, hq⟩
  rw [balance, dite_eq_left hex]
  exact hex.choose_spec.unique h hq

/-- There is a point between `l` and `u` that balances `p` if the corners fit. -/
private theorem IsProblem.exists_balances (h : IsProblem S d) {l u : Fin 3 → ℝ} (hdp : d ≤ p)
    (hdl : d ≤ l) (hlu : l ≤ u) (h₁ : ![u 0, l 1, p 2] ∈ boundary S)
    (h₂ : ![l 0, u 1, p 2] ∈ boundary S) (h₃ : ![u 0, p 1, l 2] ∈ boundary S)
    (h₄ : ![l 0, p 1, u 2] ∈ boundary S) (h₅ : ![p 0, l 1, l 2] ∈ S)
    (h₆ : ¬∃ z ∈ S, ∀ i, ![p 0, u 1, u 2] i < z i) :
    ∃ q, Balances S p q ∧ l ≤ q ∧ q ≤ u := by
  have hd {a b c : ℝ} (ha : d 0 ≤ a) (hb : d 1 ≤ b) (hc : d 2 ≤ c) : d ≤ ![a, b, c] := by
    intro i
    fin_cases i
    exacts [ha, hb, hc]
  -- The first coordinate `t` determines the other two.
  have hB (t : ℝ) (ht : t ∈ Icc (l 0) (u 0)) :
      ∃ a ∈ Icc (l 1) (u 1), ![t, a, p 2] ∈ boundary S :=
    h.exists_mem_boundary (γ := fun a => ![t, a, p 2]) (by fun_prop) (hlu 1)
      (fun a ha => hd ((hdl 0).trans ht.1) ((hdl 1).trans ha.1) (hdp 2))
      (h.mem_of_le _ h₁.1 _ (hd ((hdl 0).trans ht.1) (hdl 1) (hdp 2)) (vec_le ht.2 le_rfl le_rfl))
      (notBelow_of_le h₂.2 (vec_le ht.1 le_rfl le_rfl))
  have hC (t : ℝ) (ht : t ∈ Icc (l 0) (u 0)) :
      ∃ b ∈ Icc (l 2) (u 2), ![t, p 1, b] ∈ boundary S :=
    h.exists_mem_boundary (γ := fun b => ![t, p 1, b]) (by fun_prop) (hlu 2)
      (fun b hb => hd ((hdl 0).trans ht.1) (hdp 1) ((hdl 2).trans hb.1))
      (h.mem_of_le _ h₃.1 _ (hd ((hdl 0).trans ht.1) (hdp 1) (hdl 2)) (vec_le ht.2 le_rfl le_rfl))
      (notBelow_of_le h₄.2 (vec_le ht.1 le_rfl le_rfl))
  let K : Set (ℝ × ℝ × ℝ) := (Icc (l 0) (u 0) ×ˢ Icc (l 1) (u 1) ×ˢ Icc (l 2) (u 2)) ∩
    ((fun z => ![z.1, z.2.1, p 2]) ⁻¹' boundary S ∩ (fun z => ![z.1, p 1, z.2.2]) ⁻¹' boundary S)
  have hK : IsCompact K := (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).inter_right
    ((h.isClosed_boundary.preimage (by fun_prop)).inter
      (h.isClosed_boundary.preimage (by fun_prop)))
  have hclosed {C : Set (Fin 3 → ℝ)} (hC : IsClosed C) :
      IsClosed (Prod.fst '' (K ∩ (fun z : ℝ × ℝ × ℝ => ![p 0, z.2.1, z.2.2]) ⁻¹' C)) :=
    ((hK.inter_right (hC.preimage (by fun_prop))).image continuous_fst).isClosed
  obtain ⟨t, ht, ⟨⟨t₁, a, b⟩, ⟨⟨hz, hz₁, hz₂⟩, hz₃⟩, rfl⟩,
      ⟨⟨t₂, a', b'⟩, ⟨⟨hw, hw₁, hw₂⟩, hw₃⟩, ht₂⟩⟩ :=
    isPreconnected_closed_iff.1 (isPreconnected_Icc (a := l 0) (b := u 0)) _ _
      (hclosed h.isCompact.isClosed) (hclosed (isClosed_notBelow (S := S))) (fun t ht => by
        obtain ⟨a, ha, ha'⟩ := hB t ht
        obtain ⟨b, hb, hb'⟩ := hC t ht
        by_cases hin : ∃ z ∈ S, ∀ i, ![p 0, a, b] i < z i
        · obtain ⟨z, hz, hlt⟩ := hin
          exact .inl ⟨(t, a, b), ⟨⟨⟨ht, ha, hb⟩, ha', hb'⟩, h.mem_of_le z hz _
            (hd (hdp 0) ((hdl 1).trans ha.1) ((hdl 2).trans hb.1)) fun i => (hlt i).le⟩, rfl⟩
        · exact .inr ⟨(t, a, b), ⟨⟨⟨ht, ha, hb⟩, ha', hb'⟩, hin⟩, rfl⟩)
      ⟨u 0, right_mem_Icc.2 (hlu 0), (u 0, l 1, l 2), ⟨⟨⟨right_mem_Icc.2 (hlu 0),
        left_mem_Icc.2 (hlu 1), left_mem_Icc.2 (hlu 2)⟩, h₁, h₃⟩, h₅⟩, rfl⟩
      ⟨l 0, left_mem_Icc.2 (hlu 0), (l 0, u 1, u 2), ⟨⟨⟨left_mem_Icc.2 (hlu 0),
        right_mem_Icc.2 (hlu 1), right_mem_Icc.2 (hlu 2)⟩, h₂, h₄⟩, h₆⟩, rfl⟩
  simp only [mem_preimage] at hz₁ hz₂ hz₃ hw₁ hw₂ hw₃ ht₂
  subst ht₂
  have ha : a = a' := by
    rcases le_total a a' with hle | hle
    · exact (vec_eq (h.eq_of_le hz₁ hw₁.1 (vec_le le_rfl hle le_rfl))).2.1
    · exact (vec_eq (h.eq_of_le hw₁ hz₁.1 (vec_le le_rfl hle le_rfl))).2.1.symm
  have hb : b = b' := by
    rcases le_total b b' with hle | hle
    · exact (vec_eq (h.eq_of_le hz₂ hw₂.1 (vec_le le_rfl le_rfl hle))).2.2
    · exact (vec_eq (h.eq_of_le hw₂ hz₂.1 (vec_le le_rfl le_rfl hle))).2.2.symm
  subst ha hb
  refine ⟨![t₂, a, b], balances_iff.2 ⟨⟨hz₃, hw₃⟩, hz₂, hz₁⟩, fun i => ?_, fun i => ?_⟩
  · fin_cases i
    exacts [hz.1.1, hz.2.1.1, hz.2.2.1]
  · fin_cases i
    exacts [hz.1.2, hz.2.1.2, hz.2.2.2]

/-- A point that is strictly inside of the problem. -/
private def Inside (S : Set (Fin 3 → ℝ)) (d p : Fin 3 → ℝ) : Prop :=
  d ≤ p ∧ ∃ z ∈ S, ∀ i, p i < z i

private theorem IsProblem.exists_balances_of_inside (h : IsProblem S d) (hp : Inside S d p) :
    ∃ q, Balances S p q ∧ p ≤ q := by
  obtain ⟨hdp, z, hz, hlt⟩ := hp
  have hpS : p ∈ S := h.mem_of_le z hz p hdp fun i => (hlt i).le
  have hex (i : Fin 3) : ∃ t, p i ≤ t ∧ update p i t ∈ boundary S := by
    obtain ⟨b, hb⟩ := h.isCompact.isBounded.bddAbove
    have hpb := hb hpS
    obtain ⟨t, ht, ht'⟩ := h.exists_mem_boundary (γ := fun t => update p i t) (by fun_prop)
      (l := p i) (u := b i) (hpb i) (fun t ht => hdp.trans (le_update_self_iff.2 ht.1))
      (by rwa [update_eq_self]) (fun ⟨w, hw, hlt⟩ => by
        have h₁ := hlt i
        rw [update_self] at h₁
        exact (h₁.trans_le (hb hw i)).false)
    exact ⟨t, ht.1, ht'⟩
  choose u hu hu' using hex
  have e₀ : ![u 0, p 1, p 2] ∈ boundary S := by
    convert hu' 0 using 1
    funext i
    fin_cases i <;> simp
  have e₁ : ![p 0, u 1, p 2] ∈ boundary S := by
    convert hu' 1 using 1
    funext i
    fin_cases i <;> simp
  have e₂ : ![p 0, p 1, u 2] ∈ boundary S := by
    convert hu' 2 using 1
    funext i
    fin_cases i <;> simp
  have e : ![p 0, p 1, p 2] = p := by
    funext i
    fin_cases i <;> rfl
  obtain ⟨q, hq, hpq, -⟩ := h.exists_balances hdp hdp hu e₀ e₁ e₀ e₂ (e ▸ hpS)
    (notBelow_of_le e₁.2 (vec_le le_rfl le_rfl (hu 2)))
  exact ⟨q, hq, hpq⟩

/-- The point that balances an inner point is not on the boundary. -/
private theorem Balances.notMem_boundary (h : IsProblem S d) (hp : Inside S d p)
    (hq : Balances S p q) (hpq : p ≤ q) : q ∉ S := by
  intro hqS
  have heq (i : Fin 3) : p i = q i := by
    have := h.eq_of_le (hq i) hqS (update_le_self_iff.2 (hpq i))
    simpa using congrFun this i
  have h₀ := hq 0
  rw [heq 0, update_eq_self, ← funext heq] at h₀
  exact h₀.2 hp.2

private theorem IsProblem.exists_balances_of_outside (h : IsProblem S d) (hp : Inside S d p)
    (hq : Balances S p q) (hpq : p ≤ q) :
    ∃ x, Balances S q x ∧ Inside S d x ∧ ∀ i, p i < x i := by
  obtain ⟨h₀, h₁, h₂⟩ := balances_iff.1 hq
  have hqS := hq.notMem_boundary h hp hpq
  have e : ![q 0, q 1, q 2] = q := by
    funext i
    fin_cases i <;> rfl
  obtain ⟨x, hx, hpx, hxq⟩ := h.exists_balances (hp.1.trans hpq) hp.1 hpq h₁ h₀ h₂ h₀
    (h.mem_of_le _ h₁.1 _ (fun i => by
      fin_cases i
      exacts [(hp.1.trans hpq) 0, hp.1 1, hp.1 2]) (vec_le le_rfl le_rfl (hpq 2)))
    (notBelow_of_le h₀.2 (vec_le (hpq 0) le_rfl le_rfl))
  refine ⟨x, hx, ⟨hp.1.trans hpx, ?_⟩, fun i => (hpx i).lt_of_ne fun hi => hqS ?_⟩
  · by_contra hout
    have heq (i : Fin 3) : x i = q i := by
      have hle : x ≤ update x i (q i) := le_update_self_iff.2 (hxq i)
      have hxS := h.mem_of_le _ (hx i).1 x (hp.1.trans hpx) hle
      have := h.eq_of_le ⟨hxS, hout⟩ (hx i).1 hle
      simpa using congrFun this i
    have h₃ := hx 0
    rw [← heq 0, update_eq_self, funext heq] at h₃
    exact hqS h₃.1
  · -- If player `i` does not gain, then `x` agrees with `q` for the others.
    have hother (k : Fin 3) (hk : k ≠ i) : x k = q k := by
      obtain ⟨j, hji, hjk⟩ : ∃ j : Fin 3, j ≠ i ∧ j ≠ k := by
        have : ∀ i k : Fin 3, ∃ j : Fin 3, j ≠ i ∧ j ≠ k := by decide
        exact this i k
      have hle : update x j (q j) ≤ update q i (p i) := by
        intro m
        by_cases hm : m = i
        · subst hm
          rw [update_self, update_of_ne hji.symm, ← hi]
        · rw [update_of_ne hm]
          by_cases hm' : m = j
          · subst hm'
            rw [update_self]
          · rw [update_of_ne hm']
            exact hxq m
      have := congrFun (h.eq_of_le (hx j) (hq i).1 hle) k
      rwa [update_of_ne hjk.symm, update_of_ne hk] at this
    have : update x i (q i) = q := by
      funext m
      by_cases hm : m = i
      · subst hm
        rw [update_self]
      · rw [update_of_ne hm, hother m hm]
    exact this ▸ (hx i).1

private theorem IsProblem.improve_spec (h : IsProblem S d) (hp : Inside S d p) :
    Inside S d (improve S p) ∧ (∀ i, p i < improve S p i) ∧
      Balances S p (balance S p) ∧ Balances S (balance S p) (improve S p) ∧
        p ≤ balance S p := by
  obtain ⟨q, hq, hpq⟩ := h.exists_balances_of_inside hp
  obtain ⟨x, hx, hin, hlt⟩ := h.exists_balances_of_outside hp hq hpq
  rw [improve, hq.balance_eq h, hx.balance_eq h]
  exact ⟨hin, hlt, hq, hx, hpq⟩

private theorem IsProblem.inside_disagreement (h : IsProblem S d) : Inside S d d :=
  ⟨le_rfl, h.exists_lt⟩

private theorem IsProblem.inside_iterate (h : IsProblem S d) (n : ℕ) :
    Inside S d ((improve S)^[n] d) := by
  induction n with
  | zero => exact h.inside_disagreement
  | succ n ih =>
    rw [iterate_succ_apply']
    exact (h.improve_spec ih).1

/-- Each step makes the agreement better for all players. -/
theorem IsProblem.strictMono_iterate (h : IsProblem S d) (i : Fin 3) :
    StrictMono fun n => (improve S)^[n] d i := by
  refine strictMono_nat_of_lt_succ fun n => ?_
  rw [iterate_succ_apply']
  exact (h.improve_spec (h.inside_iterate n)).2.1 i

private theorem IsProblem.iterate_mem (h : IsProblem S d) (n : ℕ) : (improve S)^[n] d ∈ S := by
  obtain ⟨hd, z, hz, hlt⟩ := h.inside_iterate n
  exact h.mem_of_le z hz _ hd fun i => (hlt i).le

private theorem IsProblem.bddAbove_iterate (h : IsProblem S d) (i : Fin 3) :
    BddAbove (range fun n => (improve S)^[n] d i) := by
  obtain ⟨b, hb⟩ := h.isCompact.isBounded.bddAbove
  exact ⟨b i, by
    rintro _ ⟨n, rfl⟩
    exact hb (h.iterate_mem n) i⟩

/-- The steps converge to the ordinal solution. -/
theorem IsProblem.tendsto_iterate (h : IsProblem S d) :
    Tendsto (fun n => (improve S)^[n] d) atTop (𝓝 (ordinalSolution S d)) :=
  tendsto_pi_nhds.2 fun i =>
    tendsto_atTop_ciSup (h.strictMono_iterate i).monotone (h.bddAbove_iterate i)

/-- Every player gains.

Reference: Thomson, *Cooperative Models of Bargaining* (1994), Theorem 6. -/
theorem IsProblem.lt_ordinalSolution (h : IsProblem S d) (i : Fin 3) :
    d i < ordinalSolution S d i :=
  (h.strictMono_iterate i Nat.zero_lt_one).trans_le (le_ciSup (h.bddAbove_iterate i) 1)

/-- **The ordinal solution is efficient.** It is on the boundary of the problem.

Reference: Thomson, *Cooperative Models of Bargaining* (1994), Theorem 6. -/
theorem IsProblem.ordinalSolution_mem_boundary (h : IsProblem S d) :
    ordinalSolution S d ∈ boundary S := by
  set e := ordinalSolution S d
  let p (n : ℕ) := (improve S)^[n] d
  let q (n : ℕ) := balance S (p n)
  have hp : Tendsto p atTop (𝓝 e) := h.tendsto_iterate
  have hspec (n : ℕ) := h.improve_spec (h.inside_iterate n)
  have hsucc (n : ℕ) : p (n + 1) = improve S (p n) := iterate_succ_apply' _ _ _
  -- The outer points stay in a compact set.
  obtain ⟨b, hb⟩ := h.isCompact.isBounded.bddAbove
  have hq (n : ℕ) : q n ∈ Icc d b := by
    refine ⟨(h.inside_iterate n).1.trans (hspec n).2.2.2.2, fun i => ?_⟩
    obtain ⟨j, hj⟩ : ∃ j : Fin 3, i ≠ j := (exists_ne i).imp fun _ h => h.symm
    have := hb ((hspec n).2.2.1 j).1 i
    rwa [update_of_ne hj] at this
  obtain ⟨o, -, φ, hφ, hlim⟩ := isCompact_Icc.tendsto_subseq hq
  have hpφ : Tendsto (p ∘ φ) atTop (𝓝 e) := hp.comp hφ.tendsto_atTop
  have hpφ' : Tendsto (fun n => p (φ n + 1)) atTop (𝓝 e) :=
    hp.comp ((tendsto_add_atTop_nat 1).comp hφ.tendsto_atTop)
  have hmem {f g : ℕ → Fin 3 → ℝ} {y z : Fin 3 → ℝ} (hf : Tendsto f atTop (𝓝 y))
      (hg : Tendsto g atTop (𝓝 z)) (hfg : ∀ n, Balances S (f n) (g n)) : Balances S y z :=
    fun i => h.isClosed_boundary.mem_of_tendsto
      (hg.update i ((tendsto_pi_nhds.1 hf) i)) (Eventually.of_forall fun n => hfg n i)
  have h₁ : Balances S e o := hmem hpφ hlim fun n => (hspec (φ n)).2.2.1
  have h₂ : Balances S o e := hmem hlim hpφ' fun n => by
    rw [hsucc]
    exact (hspec (φ n)).2.2.2.1
  have heo : e ≤ o := le_of_tendsto_of_tendsto' hpφ hlim fun n => (hspec (φ n)).2.2.2.2
  obtain ⟨-, h₃, h₄⟩ := balances_iff.1 h₁
  obtain ⟨k₀, -, -⟩ := balances_iff.1 h₂
  have h₅ := (vec_eq (h.eq_of_le k₀ h₄.1 (vec_le le_rfl (heo 1) le_rfl))).2.1
  have h₆ := (vec_eq (h.eq_of_le k₀ h₃.1 (vec_le le_rfl le_rfl (heo 2)))).2.2
  have h₇ : update e 1 (o 1) = e := by rw [← h₅, update_eq_self]
  exact h₇ ▸ h₂ 1

/-- No other agreement is at least as good for everybody. -/
theorem IsProblem.eq_ordinalSolution (h : IsProblem S d) {y : Fin 3 → ℝ} (hy : y ∈ S)
    (hle : ordinalSolution S d ≤ y) : y = ordinalSolution S d :=
  (h.eq_of_le h.ordinalSolution_mem_boundary hy hle).symm

end Three

section Transform

variable {N : Type*} {S : Set (N → ℝ)} {d : N → ℝ} {k : N → ℝ → ℝ}

private theorem mem_boundary_image (hk : ∀ i, StrictMono (k i)) {x : N → ℝ}
    (hx : x ∈ boundary S) :
    (fun i => k i (x i)) ∈ boundary ((fun x i => k i (x i)) '' S) := by
  refine ⟨mem_image_of_mem _ hx.1, ?_⟩
  rintro ⟨_, ⟨z, hz, rfl⟩, hlt⟩
  exact hx.2 ⟨z, hz, fun i => (hk i).lt_iff_lt.1 (hlt i)⟩

/-- If increasing continuous functions change the utilities, then the result is a bargaining problem
again. -/
theorem IsProblem.image (h : IsProblem S d) (hc : ∀ i, Continuous (k i))
    (hk : ∀ i, StrictMono (k i)) :
    IsProblem ((fun x i => k i (x i)) '' S) (fun i => k i (d i)) := by
  have hback (x : N → ℝ) (y : N → ℝ) (hdy : (fun i => k i (d i)) ≤ y)
      (hyx : y ≤ fun i => k i (x i)) (hdx : d ≤ x) :
      ∃ z, d ≤ z ∧ z ≤ x ∧ (fun i => k i (z i)) = y := by
    have hex (i : N) : ∃ t ∈ Icc (d i) (x i), k i t = y i :=
      intermediate_value_Icc (hdx i) (hc i).continuousOn ⟨hdy i, hyx i⟩
    choose z hz hz' using hex
    exact ⟨z, fun i => (hz i).1, fun i => (hz i).2, funext hz'⟩
  refine ⟨h.isCompact.image (by fun_prop), ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩ i
    exact (hk i).monotone (h.le x hx i)
  · obtain ⟨x, hx, hlt⟩ := h.exists_lt
    exact ⟨_, mem_image_of_mem _ hx, fun i => hk i (hlt i)⟩
  · rintro _ ⟨x, hx, rfl⟩ y hdy hyx
    obtain ⟨z, hdz, hzx, rfl⟩ := hback x y hdy hyx (h.le x hx)
    exact mem_image_of_mem _ (h.mem_of_le x hx z hdz hzx)
  · rintro _ ⟨x, hx, rfl⟩ y hdy hyx hne
    obtain ⟨z, hdz, hzx, rfl⟩ := hback x y hdy hyx (h.le x hx)
    obtain ⟨w, hw, hlt⟩ := h.exists_lt_of_ne x hx z hdz hzx fun he => hne (by rw [he])
    exact ⟨_, mem_image_of_mem _ hw, fun i => hk i (hlt i)⟩

/-- **The solution is ordinal.** Each player can change the utility function in a way that keeps the
order of the outcomes. Then the solution changes in the same way.

Reference: Thomson, *Cooperative Models of Bargaining* (1994), Theorem 6. -/
theorem IsProblem.ordinalSolution_image {S : Set (Fin 3 → ℝ)} {d : Fin 3 → ℝ}
    {k : Fin 3 → ℝ → ℝ} (h : IsProblem S d) (hc : ∀ i, Continuous (k i))
    (hk : ∀ i, StrictMono (k i)) :
    ordinalSolution ((fun x i => k i (x i)) '' S) (fun i => k i (d i)) =
      fun i => k i (ordinalSolution S d i) := by
  have hT := h.image hc hk
  have hbal {p q : Fin 3 → ℝ} (hq : Balances S p q) :
      Balances ((fun x i => k i (x i)) '' S) (fun i => k i (p i)) (fun i => k i (q i)) := by
    intro i
    convert mem_boundary_image hk (hq i) using 1
    funext j
    by_cases hj : j = i
    · subst hj
      rw [update_self, update_self]
    · rw [update_of_ne hj, update_of_ne hj]
  have hiter (n : ℕ) : (improve ((fun x i => k i (x i)) '' S))^[n] (fun i => k i (d i)) =
      fun i => k i ((improve S)^[n] d i) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      obtain ⟨-, -, h₁, h₂, -⟩ := h.improve_spec (h.inside_iterate n)
      rw [iterate_succ_apply', iterate_succ_apply', ih, improve, (hbal h₁).balance_eq hT,
        (hbal h₂).balance_eq hT]
  refine tendsto_nhds_unique hT.tendsto_iterate ?_
  simp only [hiter]
  exact tendsto_pi_nhds.2 fun i =>
    ((hc i).tendsto _).comp ((tendsto_pi_nhds.1 h.tendsto_iterate) i)

/-- **The solution treats all players in the same way.** If the players exchange their roles, then
they exchange their payoffs. -/
theorem IsProblem.ordinalSolution_comp {S : Set (Fin 3 → ℝ)} {d : Fin 3 → ℝ} (h : IsProblem S d)
    (π : Equiv.Perm (Fin 3)) :
    ordinalSolution ((fun x => x ∘ π) '' S) (d ∘ π) = ordinalSolution S d ∘ π := by
  have hinj : Injective fun x : Fin 3 → ℝ => x ∘ π := π.surjective.injective_comp_right
  have hcomp (y : Fin 3 → ℝ) : (y ∘ π.symm) ∘ π = y := by
    funext i
    simp
  have hle {x y : Fin 3 → ℝ} (hxy : x ∘ π ≤ y) : x ≤ y ∘ π.symm := fun i => by
    simpa using hxy (π.symm i)
  have hge {x y : Fin 3 → ℝ} (hxy : y ≤ x ∘ π) : y ∘ π.symm ≤ x := fun i => by
    simpa using hxy (π.symm i)
  have hT : IsProblem ((fun x => x ∘ π) '' S) (d ∘ π) := by
    refine ⟨h.isCompact.image (by fun_prop), ?_, ?_, ?_, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩ i
      exact h.le x hx (π i)
    · obtain ⟨x, hx, hlt⟩ := h.exists_lt
      exact ⟨_, mem_image_of_mem _ hx, fun i => hlt (π i)⟩
    · rintro _ ⟨x, hx, rfl⟩ y hdy hyx
      exact ⟨y ∘ π.symm, h.mem_of_le x hx _ (hle hdy) (hge hyx), hcomp y⟩
    · rintro _ ⟨x, hx, rfl⟩ y hdy hyx hne
      obtain ⟨w, hw, hlt⟩ := h.exists_lt_of_ne x hx _ (hle hdy) (hge hyx) fun he => hne (by
        rw [← hcomp y, he])
      exact ⟨_, mem_image_of_mem _ hw, fun i => by simpa using hlt (π i)⟩
  have hbd {x : Fin 3 → ℝ} (hx : x ∈ boundary S) : x ∘ π ∈ boundary ((fun x => x ∘ π) '' S) := by
    refine ⟨mem_image_of_mem _ hx.1, ?_⟩
    rintro ⟨_, ⟨z, hz, rfl⟩, hlt⟩
    exact hx.2 ⟨z, hz, fun i => by simpa using hlt (π.symm i)⟩
  have hbal {p q : Fin 3 → ℝ} (hq : Balances S p q) :
      Balances ((fun x => x ∘ π) '' S) (p ∘ π) (q ∘ π) := by
    intro i
    convert hbd (hq (π i)) using 1
    exact (update_comp_eq_of_injective q π.injective i (p (π i))).symm
  have hiter (n : ℕ) : (improve ((fun x => x ∘ π) '' S))^[n] (d ∘ π) =
      ((improve S)^[n] d) ∘ π := by
    induction n with
    | zero => rfl
    | succ n ih =>
      obtain ⟨-, -, h₁, h₂, -⟩ := h.improve_spec (h.inside_iterate n)
      rw [iterate_succ_apply', iterate_succ_apply', ih, improve, (hbal h₁).balance_eq hT,
        (hbal h₂).balance_eq hT]
  refine tendsto_nhds_unique hT.tendsto_iterate ?_
  simp only [hiter]
  exact tendsto_pi_nhds.2 fun i => (tendsto_pi_nhds.1 h.tendsto_iterate) (π i)

end Transform

end

end OrdinalBargaining

end GameTheoryLib
