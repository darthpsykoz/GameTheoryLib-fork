module

public import GameTheoryLib.NormalForm.TwoPlayer
public import GameTheoryLib.Population.Stability

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Conflicts between players in different roles

Two members of a large population meet. Each of them has a role, for example owner or intruder, and
knows it. A behavior gives a mixed choice for each role.

Suppose that two members in the same role never meet. Then a behavior is evolutionarily stable if
and only if each role has one choice that is better than all others. So no role mixes its choices.
This theorem is due to Selten.

If members only meet others in the same role, then each role is a population of its own. The use of
behaviors is important here. A mixture of complete plans is almost never stable, because other
mixtures lead to the same behavior.

Reference: Hammerstein & Selten, *Game Theory and Evolutionary Biology*, Handbook of Game Theory 2
(1994), ch. 28, §6.
-/

namespace GameTheoryLib

public section

open Convexity MathlibExtras

/-- Two members of a population meet in the roles `r` and `s` with probability `weight r s`. In
the role `r`, they choose from `C r`.

Reference: Hammerstein & Selten, *Game Theory and Evolutionary Biology* (1994), equation (39). -/
structure AsymmetricConflict (R : Type*) [Fintype R] (C : R → Type*) where
  /-- The probability that the first member is in the first role and the second member in the
  second role. -/
  weight : R → R → ℝ
  /-- Probabilities are not negative. -/
  weight_nonneg : ∀ r s, 0 ≤ weight r s
  /-- The order of the two members does not matter. -/
  weight_comm : ∀ r s, weight r s = weight s r
  /-- The probabilities have the sum one. -/
  sum_weight : ∑ r, ∑ s, weight r s = 1
  /-- The payoff in the role `r` against the role `s`, from the own choice and the choice of the
  other member. -/
  payoff : ∀ r s, C r → C s → ℝ

namespace AsymmetricConflict

variable {R : Type*} [Fintype R] {C : R → Type*} (M : AsymmetricConflict R C)

/-- What a member earns with the choice `c` in the role `r`, if all others have the behavior `b`.
The probability to be in this role is a factor. -/
@[expose] noncomputable def rolePayoff (b : ∀ r, StdSimplex ℝ (C r)) (r : R) (c : C r) : ℝ :=
  ∑ s, M.weight r s * (b s).iConvexComb (M.payoff r s c)

/-- What a member with the behavior `a` earns if all others have the behavior `b`.

Reference: Hammerstein & Selten, *Game Theory and Evolutionary Biology* (1994), equation (40). -/
@[expose] noncomputable def expectedPayoff (a b : ∀ r, StdSimplex ℝ (C r)) : ℝ :=
  ∑ r, (a r).iConvexComb (M.rolePayoff b r)

/-- A behavior is evolutionarily stable if it is a best reply to itself, and does better than each
other best reply `a` when all others have the behavior `a`.

Reference: Hammerstein & Selten, *Game Theory and Evolutionary Biology* (1994), equation (41). -/
@[expose] def IsEvolutionarilyStable (b : ∀ r, StdSimplex ℝ (C r)) : Prop :=
  (∀ a, M.expectedPayoff a b ≤ M.expectedPayoff b b) ∧ ∀ a, a ≠ b →
    M.expectedPayoff a b = M.expectedPayoff b b → M.expectedPayoff a a < M.expectedPayoff b a

/-- A behavior is strict if it is the only best reply to itself. -/
@[expose] def IsStrict (b : ∀ r, StdSimplex ℝ (C r)) : Prop :=
  ∀ a, a ≠ b → M.expectedPayoff a b < M.expectedPayoff b b

variable {M} {b : ∀ r, StdSimplex ℝ (C r)}

/-- If all indices in use have the same value, then the law of the value is a point mass. -/
private theorem map_eq_single {ι κ : Type*} {p : StdSimplex ℝ ι} {g : ι → κ} {k : κ}
    (h : ∀ i ∈ p.weights.support, g i = k) : p.map g = .single k :=
  (StdSimplex.weights_inj.1 (Finsupp.mapDomain_congr h)).trans (StdSimplex.map_const p k)

/-- A strict behavior is evolutionarily stable. -/
theorem IsStrict.isEvolutionarilyStable (h : M.IsStrict b) : M.IsEvolutionarilyStable b := by
  refine ⟨fun a => ?_, fun a ha heq => absurd heq (h a ha).ne⟩
  by_cases ha : a = b
  · rw [ha]
  · exact (h a ha).le

/-- A change in one role only changes the payoff of this role. -/
theorem expectedPayoff_update [DecidableEq R] (a b : ∀ r, StdSimplex ℝ (C r)) (r : R)
    (p : StdSimplex ℝ (C r)) :
    M.expectedPayoff (Function.update a r p) b = M.expectedPayoff a b +
      (p.iConvexComb (M.rolePayoff b r) - (a r).iConvexComb (M.rolePayoff b r)) := by
  rw [← sub_eq_iff_eq_add', expectedPayoff, expectedPayoff, ← Finset.sum_sub_distrib,
    Finset.sum_eq_single r (fun s _ hs => by rw [Function.update_of_ne hs, sub_self])
      (fun h => absurd (Finset.mem_univ r) h), Function.update_self]

/-- A behavior is strict if and only if each role has one choice that is better than all others. -/
theorem isStrict_iff : M.IsStrict b ↔ ∃ f : ∀ r, C r, (b = fun r => .single (f r)) ∧
    ∀ r c, c ≠ f r → M.rolePayoff b r c < M.rolePayoff b r (f r) := by
  classical
  constructor
  · intro h
    have hrole (r : R) (p : StdSimplex ℝ (C r)) (hp : p ≠ b r) :
        p.iConvexComb (M.rolePayoff b r) < (b r).iConvexComb (M.rolePayoff b r) := by
      have h₁ := h (Function.update b r p) fun heq => hp <| by
        rw [← congrFun heq r, Function.update_self]
      rw [expectedPayoff_update] at h₁
      linarith
    have hpure (r : R) : ∃ c, b r = .single c := by
      by_contra! hne
      obtain ⟨c, hc, hle⟩ := (b r).weights.support.exists_max_image (M.rolePayoff b r)
        (b r).support_weights_nonempty
      have h₁ := hrole r (.single c) (hne c).symm
      rw [iConvexComb_single] at h₁
      refine h₁.not_ge ?_
      exact (iConvexComb_mono fun a ha => hle a ha).trans_eq (iConvexComb_const (b r) _)
    choose f hf using hpure
    refine ⟨f, funext hf, fun r c hc => ?_⟩
    have h₁ := hrole r (.single c) fun heq => hc <| by
      rw [hf r] at heq
      exact StdSimplex.single_injective heq
    rwa [hf r, iConvexComb_single, iConvexComb_single] at h₁
  · rintro ⟨f, hb, hf⟩ a ha
    have hbr (r : R) : (b r).iConvexComb (M.rolePayoff b r) = M.rolePayoff b r (f r) := by
      rw [congrFun hb r, iConvexComb_single]
    have hle (r : R) (c : C r) : M.rolePayoff b r c ≤ M.rolePayoff b r (f r) := by
      by_cases hc : c = f r
      · rw [hc]
      · exact (hf r c hc).le
    obtain ⟨r, hr⟩ := Function.ne_iff.1 ha
    refine Finset.sum_lt_sum (fun s _ => ?_) ⟨r, Finset.mem_univ r, ?_⟩
    · rw [hbr]
      exact (iConvexComb_mono fun c _ => hle s c).trans_eq (iConvexComb_const (a s) _)
    · rw [hbr]
      refine lt_of_le_of_ne ((iConvexComb_mono fun c _ => hle r c).trans_eq
        (iConvexComb_const (a r) _)) fun heq => hr ?_
      -- All choices in use are best, so there is only one.
      have hmax := (iConvexComb_max_iff (a r) (M.rolePayoff b r)).1 fun p =>
        ((iConvexComb_mono fun c _ => hle r c).trans_eq (iConvexComb_const p _)).trans_eq heq.symm
      rw [congrFun hb r, ← StdSimplex.map_id (a r)]
      refine map_eq_single fun c hc => ?_
      by_contra hne
      exact (hf r c hne).not_ge (hmax c hc (f r))

/-- If all roles do as well as possible, then each other best reply is best in each role. -/
private theorem rolePayoff_eq (h : ∀ a, M.expectedPayoff a b ≤ M.expectedPayoff b b)
    {a : ∀ r, StdSimplex ℝ (C r)} (ha : M.expectedPayoff a b = M.expectedPayoff b b) (r : R) :
    (a r).iConvexComb (M.rolePayoff b r) = (b r).iConvexComb (M.rolePayoff b r) := by
  classical
  refine (Finset.sum_eq_sum_iff_of_le fun s _ => ?_).1 ha r (Finset.mem_univ r)
  have h₁ := h (Function.update b s (a s))
  rw [expectedPayoff_update] at h₁
  linarith

/-- Selten's theorem. If two members in the same role never meet, then only strict behaviors are
evolutionarily stable.

Reference: Hammerstein & Selten, *Game Theory and Evolutionary Biology* (1994), Result 17. -/
theorem isEvolutionarilyStable_iff_isStrict (hM : ∀ r, M.weight r r = 0) :
    M.IsEvolutionarilyStable b ↔ M.IsStrict b := by
  classical
  refine ⟨fun h a ha => (h.1 a).lt_of_ne fun heq => ?_, IsStrict.isEvolutionarilyStable⟩
  obtain ⟨r, hr⟩ := Function.ne_iff.1 ha
  -- Change the behavior in the role `r` only.
  have hrole := rolePayoff_eq h.1 heq r
  have hsame : M.rolePayoff (Function.update b r (a r)) r = M.rolePayoff b r := funext fun c =>
    Finset.sum_congr rfl fun s _ => by
      by_cases hs : s = r
      · subst hs
        rw [hM, zero_mul, zero_mul]
      · rw [Function.update_of_ne hs]
  have h₁ := h.2 (Function.update b r (a r))
    (fun heq => hr <| by rw [← congrFun heq r, Function.update_self])
    (by rw [expectedPayoff_update, hrole, sub_self, add_zero])
  rw [expectedPayoff_update, hsame, hrole, sub_self, add_zero] at h₁
  exact h₁.false

/-- If two members in the same role never meet, then a behavior is evolutionarily stable if and
only if each role has one choice that is better than all others. -/
theorem isEvolutionarilyStable_iff_exists (hM : ∀ r, M.weight r r = 0) :
    M.IsEvolutionarilyStable b ↔ ∃ f : ∀ r, C r, (b = fun r => .single (f r)) ∧
      ∀ r c, c ≠ f r → M.rolePayoff b r c < M.rolePayoff b r (f r) :=
  (isEvolutionarilyStable_iff_isStrict hM).trans isStrict_iff

/-! ## Members who only meet others in the same role -/

/-- If members only meet others in the same role, then the payoffs of the roles are added. -/
theorem expectedPayoff_of_weight_eq_zero (hM : ∀ r s, r ≠ s → M.weight r s = 0)
    (a b : ∀ r, StdSimplex ℝ (C r)) : M.expectedPayoff a b =
      ∑ r, M.weight r r * (PopulationGame.matching (M.payoff r r)).groupPayoff (a r) (b r) := by
  refine Finset.sum_congr rfl fun r _ => ?_
  have h (c : C r) : M.rolePayoff b r c =
      M.weight r r * (PopulationGame.matching (M.payoff r r)).payoff (b r) c :=
    Finset.sum_eq_single r (fun s _ hs => by rw [hM r s hs.symm, zero_mul])
      fun h => absurd (Finset.mem_univ r) h
  rw [funext h, iConvexComb_const_mul]
  rfl

/-- Let members only meet others in the same role, and let each role occur. A behavior is
evolutionarily stable if and only if its part for each role resists all mutants. -/
theorem isEvolutionarilyStable_iff_forall_resistsMutants
    (hM : ∀ r s, r ≠ s → M.weight r s = 0) (hpos : ∀ r, 0 < M.weight r r) :
    M.IsEvolutionarilyStable b ↔
      ∀ r, (PopulationGame.matching (M.payoff r r)).ResistsMutants (b r) := by
  classical
  have hupd (a : ∀ r, StdSimplex ℝ (C r)) (r : R) (p : StdSimplex ℝ (C r)) (d) :
      M.expectedPayoff (Function.update a r p) d = M.expectedPayoff a d + M.weight r r *
        ((PopulationGame.matching (M.payoff r r)).groupPayoff p (d r) -
          (PopulationGame.matching (M.payoff r r)).groupPayoff (a r) (d r)) := by
    rw [← sub_eq_iff_eq_add', expectedPayoff_of_weight_eq_zero hM,
      expectedPayoff_of_weight_eq_zero hM, ← Finset.sum_sub_distrib,
      Finset.sum_eq_single r (fun s _ hs => by rw [Function.update_of_ne hs, sub_self])
        (fun h => absurd (Finset.mem_univ r) h), Function.update_self, mul_sub]
  constructor
  · intro h r
    refine PopulationGame.resistsMutants_matching_iff.2 ⟨fun p => ?_, fun p hp heq => ?_⟩
    · have h₁ := h.1 (Function.update b r p)
      rw [hupd] at h₁
      exact sub_nonpos.1 (nonpos_of_mul_nonpos_right (by linarith) (hpos r))
    · have h₁ := h.2 (Function.update b r p)
        (fun heq => hp <| by rw [← congrFun heq r, Function.update_self])
        (by rw [hupd, heq, sub_self, mul_zero, add_zero])
      rw [hupd, Function.update_self] at h₁
      exact sub_neg.1 (neg_of_mul_neg_right (by linarith) (hpos r).le)
  · intro h
    have h₀ r := PopulationGame.resistsMutants_matching_iff.1 (h r)
    refine ⟨fun a => ?_, fun a ha heq => ?_⟩
    · rw [expectedPayoff_of_weight_eq_zero hM, expectedPayoff_of_weight_eq_zero hM]
      exact Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left ((h₀ r).1 (a r)) (hpos r).le
    · rw [expectedPayoff_of_weight_eq_zero hM, expectedPayoff_of_weight_eq_zero hM] at heq ⊢
      have heq' r := mul_left_cancel₀ (hpos r).ne' ((Finset.sum_eq_sum_iff_of_le fun s _ =>
        mul_le_mul_of_nonneg_left ((h₀ s).1 (a s)) (hpos s).le).1 heq r (Finset.mem_univ r))
      obtain ⟨r, hr⟩ := Function.ne_iff.1 ha
      refine Finset.sum_lt_sum (fun s _ => ?_) ⟨r, Finset.mem_univ r,
        mul_lt_mul_of_pos_left ((h₀ r).2 (a r) hr (heq' r)) (hpos r)⟩
      by_cases hs : a s = b s
      · rw [hs]
      · exact (mul_lt_mul_of_pos_left ((h₀ s).2 (a s) hs (heq' s)) (hpos s)).le

/-! ## Mixtures of complete plans -/

/-- What a member with the plan `f` earns if all others have the plan `g`. A plan gives a choice
for each role. -/
@[expose] noncomputable def planPayoff (M : AsymmetricConflict R C) (f g : ∀ r, C r) : ℝ :=
  M.expectedPayoff (fun r => .single (f r)) fun r => .single (g r)

/-- The behavior of a population in which the shares `p` have the plans. -/
@[expose] noncomputable def behavior (p : StdSimplex ℝ (∀ r, C r)) (r : R) : StdSimplex ℝ (C r) :=
  p.map fun f => f r

/-- The payoff of a mixture of plans only depends on the behavior. -/
theorem groupPayoff_matching_planPayoff (p q : StdSimplex ℝ (∀ r, C r)) :
    (PopulationGame.matching M.planPayoff).groupPayoff p q =
      M.expectedPayoff (behavior p) (behavior q) := by
  have h (f : ∀ r, C r) : M.planPayoff f =
      fun g => ∑ r, ∑ s, M.weight r s * M.payoff r s (f r) (g s) := funext fun g => by
    simp only [planPayoff, expectedPayoff, rolePayoff, iConvexComb_single]
  simp only [PopulationGame.groupPayoff, PopulationGame.matching, h, expectedPayoff,
    rolePayoff, behavior, iConvexComb_map, iConvexComb_finsetSum, iConvexComb_const_mul]

/-- Independent choices in each role have the given behavior. -/
theorem behavior_independentProduct [DecidableEq R] (b : ∀ r, StdSimplex ℝ (C r)) :
    behavior (independentProduct b) = b := by
  classical
  refine funext fun r => StdSimplex.weights_inj.1 (Finsupp.ext fun c => ?_)
  have h := iConvexComb_independentProduct_mul b r (fun d => (Finsupp.single d (1 : ℝ)) c)
    (fun _ => 1) fun _ _ => rfl
  rw [iConvexComb_const, mul_one] at h
  simp only [mul_one] at h
  rw [← iConvexComb_weights_single, ← iConvexComb_weights_single, behavior, iConvexComb_map]
  exact h

/-- If a mixture of plans resists all mutants, then no other mixture has the same behavior. -/
theorem eq_of_behavior_eq {p q : StdSimplex ℝ (∀ r, C r)}
    (h : (PopulationGame.matching M.planPayoff).ResistsMutants p) (hq : behavior q = behavior p) :
    q = p := by
  by_contra hne
  have h₁ := (PopulationGame.resistsMutants_matching_iff.1 h).2 q hne
    (by rw [groupPayoff_matching_planPayoff, groupPayoff_matching_planPayoff, hq])
  rw [groupPayoff_matching_planPayoff, groupPayoff_matching_planPayoff, hq] at h₁
  exact h₁.false

/-- If a mixture of plans resists all mutants, then its behavior is evolutionarily stable. -/
theorem isEvolutionarilyStable_behavior {p : StdSimplex ℝ (∀ r, C r)}
    (h : (PopulationGame.matching M.planPayoff).ResistsMutants p) :
    M.IsEvolutionarilyStable (behavior p) := by
  classical
  obtain ⟨h₁, h₂⟩ := PopulationGame.resistsMutants_matching_iff.1 h
  refine ⟨fun a => ?_, fun a ha heq => ?_⟩
  · simpa only [groupPayoff_matching_planPayoff, behavior_independentProduct] using
      h₁ (independentProduct a)
  · have hne : independentProduct a ≠ p := fun h₀ => ha <| by
      rw [← h₀, behavior_independentProduct]
    simpa only [groupPayoff_matching_planPayoff, behavior_independentProduct, heq, true_imp_iff]
      using h₂ (independentProduct a) hne

omit [Fintype R] in
/-- If two plans in use differ in two roles, then another mixture has the same behavior. In this
mixture, some members exchange their choices for one role. -/
private theorem exists_ne_behavior_eq {p : StdSimplex ℝ (∀ r, C r)} {f g : ∀ r, C r}
    (hf : f ∈ p.weights.support) (hg : g ∈ p.weights.support) {r s : R} (hrs : r ≠ s)
    (hr : f r ≠ g r) (hs : f s ≠ g s) : ∃ q, q ≠ p ∧ behavior q = behavior p := by
  classical
  set f' := Function.update f r (g r) with hf'
  set g' := Function.update g r (f r) with hg'
  have hfg : f ≠ g := fun h => hr (congrFun h r)
  have hff : f' ≠ f := fun h => hr (by rw [← congrFun h r, hf', Function.update_self])
  have hgf : g' ≠ f := fun h => hs (by rw [← congrFun h s, hg', Function.update_of_ne hrs.symm])
  have hpos (k) (hk : k ∈ p.weights.support) : 0 < p.weights k :=
    (p.weights_nonneg k).lt_of_ne' (Finsupp.mem_support_iff.1 hk)
  obtain ⟨ε, hε, hεf, hεg⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ p.weights f ∧ ε ≤ p.weights g :=
    ⟨min (p.weights f) (p.weights g), lt_min (hpos f hf) (hpos g hg), min_le_left _ _,
      min_le_right _ _⟩
  let w : (∀ r, C r) →₀ ℝ := p.weights + (Finsupp.single f' ε + Finsupp.single g' ε) -
    (Finsupp.single f ε + Finsupp.single g ε)
  have hw (k) : w k = p.weights k + ((if f' = k then ε else 0) + if g' = k then ε else 0) -
      ((if f = k then ε else 0) + if g = k then ε else 0) := by
    simp only [w, Finsupp.sub_apply, Finsupp.add_apply, Finsupp.single_apply]
  have hsum : w.sum (fun _ x => x) = 1 := by
    simp only [w]
    rw [Finsupp.sum_sub_index (fun _ _ _ => rfl), Finsupp.sum_add_index' (fun _ => rfl)
      (fun _ _ _ => rfl), Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
      Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), p.total]
    simp
  let q : StdSimplex ℝ (∀ r, C r) :=
    { weights := w
      nonneg := fun k => by
        change 0 ≤ w k
        rw [hw]
        have h₀ := p.weights_nonneg k
        have h₁ : (0 : ℝ) ≤ if f' = k then ε else 0 := by split_ifs <;> simp [hε.le]
        have h₂ : (0 : ℝ) ≤ if g' = k then ε else 0 := by split_ifs <;> simp [hε.le]
        by_cases hfk : f = k
        · subst hfk
          rw [ite_eq_left rfl, ite_eq_right (c := g = f) hfg.symm]
          linarith
        · rw [ite_eq_right (c := f = k) hfk]
          by_cases hgk : g = k
          · subst hgk
            rw [ite_eq_left (c := g = g) rfl]
            linarith
          · rw [ite_eq_right (c := g = k) hgk]
            linarith
      total := hsum }
  refine ⟨q, fun heq => ?_, funext fun t => StdSimplex.weights_inj.1 ?_⟩
  · have h₁ : w f = p.weights f := by rw [← heq]
    rw [hw, ite_eq_right hff, ite_eq_right hgf, ite_eq_left rfl, ite_eq_right hfg.symm] at h₁
    linarith
  · change Finsupp.mapDomain (fun k : ∀ r, C r => k t) w =
      Finsupp.mapDomain (fun k : ∀ r, C r => k t) p.weights
    change Finsupp.mapDomain.addMonoidHom (fun k : ∀ r, C r => k t) w =
      Finsupp.mapDomain.addMonoidHom (fun k : ∀ r, C r => k t) p.weights
    simp only [w, map_sub, map_add]
    simp only [Finsupp.mapDomain.addMonoidHom_apply, Finsupp.mapDomain_single]
    by_cases ht : t = r
    · subst ht
      rw [hf', hg', Function.update_self, Function.update_self, add_comm (Finsupp.single (g t) ε),
        add_sub_cancel_right]
    · rw [hf', hg', Function.update_of_ne ht, Function.update_of_ne ht, add_sub_cancel_right]

/-- If a mixture of plans resists all mutants, then at most one role mixes its choices. -/
theorem behavior_eq_single_or {p : StdSimplex ℝ (∀ r, C r)}
    (h : (PopulationGame.matching M.planPayoff).ResistsMutants p) {r s : R} (hrs : r ≠ s) :
    (∃ c, behavior p r = .single c) ∨ ∃ c, behavior p s = .single c := by
  classical
  -- Two plans in use agree in all roles but one.
  have hagree (f : ∀ r, C r) (hf : f ∈ p.weights.support) (g : ∀ r, C r)
      (hg : g ∈ p.weights.support) (r s : R) (hrs : r ≠ s) : f r = g r ∨ f s = g s := by
    by_contra! hne
    obtain ⟨q, hq, hbq⟩ := exists_ne_behavior_eq hf hg hrs hne.1 hne.2
    exact hq (eq_of_behavior_eq h hbq)
  have hpure (r : R) (f : ∀ r, C r) (hall : ∀ g ∈ p.weights.support, g r = f r) :
      behavior p r = .single (f r) :=
    map_eq_single hall
  obtain ⟨f, hf⟩ := p.support_weights_nonempty
  by_cases hr : ∀ g ∈ p.weights.support, g r = f r
  · exact .inl ⟨_, hpure r f hr⟩
  · push Not at hr
    obtain ⟨g, hg, hgr⟩ := hr
    refine .inr ⟨_, hpure s f fun k hk => ?_⟩
    have hgs := (hagree g hg f hf r s hrs).resolve_left hgr
    by_contra hks
    have hkr := (hagree k hk f hf r s hrs).resolve_right hks
    rcases hagree k hk g hg r s hrs with h₁ | h₁
    · exact hgr (h₁.symm.trans hkr)
    · exact hks (h₁.trans hgs)

/-! ## Contests between two sides -/

section Contests

universe u

variable {I : Type*} [Fintype I] [DecidableEq I] {A B : I → Type u}

/-- A pair of members plays the game `G i` with probability `w i`. Each of the two members is in
the first role with probability one half. So a role is a game and a side.

Reference: Hammerstein & Selten, *Game Theory and Evolutionary Biology* (1994), end of §6. -/
@[expose] noncomputable def ofGames (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
    (G : ∀ i, TwoPlayerGame (A i) (B i) ℝ) : AsymmetricConflict (I ⊕ I) (Sum.elim A B) where
  weight
    | .inl i, .inr j => if i = j then w i / 2 else 0
    | .inr i, .inl j => if i = j then w i / 2 else 0
    | _, _ => 0
  weight_nonneg
    | .inl i, .inr j => by dsimp only; split_ifs <;> linarith [hw i]
    | .inr i, .inl j => by dsimp only; split_ifs <;> linarith [hw i]
    | .inl _, .inl _ => le_rfl
    | .inr _, .inr _ => le_rfl
  weight_comm
    | .inl i, .inr j => by dsimp only; split_ifs with h₁ h₂ h₂ <;> simp_all
    | .inr i, .inl j => by dsimp only; split_ifs with h₁ h₂ h₂ <;> simp_all
    | .inl _, .inl _ => rfl
    | .inr _, .inr _ => rfl
  sum_weight := by
    simp only [Fintype.sum_sum_type, Finset.sum_const_zero, zero_add, add_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, ← Finset.sum_div, hsum]
    norm_num
  payoff
    | .inl i, .inr j => fun a b => if h : i = j then (G i).payoff₁ a (h ▸ b) else 0
    | .inr i, .inl j => fun b a => if h : i = j then (G i).payoff₂ (h ▸ a) b else 0
    | .inl _, .inl _ => fun _ _ => 0
    | .inr _, .inr _ => fun _ _ => 0

/-- Let each game occur with a positive probability. A behavior is evolutionarily stable if and
only if it consists of a strict Nash equilibrium of each game.

Reference: Hammerstein & Selten, *Game Theory and Evolutionary Biology* (1994), end of §6. -/
theorem isEvolutionarilyStable_ofGames_iff {w : I → ℝ} (hw : ∀ i, 0 < w i) (hsum : ∑ i, w i = 1)
    {G : ∀ i, TwoPlayerGame (A i) (B i) ℝ} {b : ∀ r, StdSimplex ℝ (Sum.elim A B r)} :
    (ofGames w (fun i => (hw i).le) hsum G).IsEvolutionarilyStable b ↔
      ∃ (f : ∀ i, A i) (g : ∀ i, B i), (b = fun | .inl i => .single (f i) | .inr i => .single (g i))
        ∧ ∀ i, (G i).toStrategicGame.IsStrictNashEquilibrium
          fun | .row => f i | .col => g i := by
  rw [isEvolutionarilyStable_iff_exists fun r => by cases r <;> rfl]
  have hrow (h : ∀ r, Sum.elim A B r) (i : I) (a : A i) :
      (ofGames w (fun i => (hw i).le) hsum G).rolePayoff (fun r => .single (h r)) (.inl i) a =
        w i / 2 * (G i).payoff₁ a (h (.inr i)) := by
    simp only [rolePayoff, Fintype.sum_sum_type, iConvexComb_single]
    simp [ofGames]
  have hcol (h : ∀ r, Sum.elim A B r) (i : I) (a : B i) :
      (ofGames w (fun i => (hw i).le) hsum G).rolePayoff (fun r => .single (h r)) (.inr i) a =
        w i / 2 * (G i).payoff₂ (h (.inl i)) a := by
    simp only [rolePayoff, Fintype.sum_sum_type, iConvexComb_single]
    simp [ofGames]
  constructor
  · rintro ⟨h, rfl, hh⟩
    refine ⟨fun i => h (.inl i), fun i => h (.inr i), funext fun r => by cases r <;> rfl,
      fun i => ?_⟩
    rintro (_ | _) a ha
    · exact lt_of_mul_lt_mul_left (((hrow h i a).symm.trans_lt (hh (.inl i) a ha)).trans_eq
        (hrow h i _)) (half_pos (hw i)).le
    · exact lt_of_mul_lt_mul_left (((hcol h i a).symm.trans_lt (hh (.inr i) a ha)).trans_eq
        (hcol h i _)) (half_pos (hw i)).le
  · rintro ⟨f, g, rfl, h⟩
    let k : ∀ r, Sum.elim A B r := fun | .inl i => f i | .inr i => g i
    have hk : (fun | .inl i => .single (f i) | .inr i => .single (g i) :
        ∀ r, StdSimplex ℝ (Sum.elim A B r)) = fun r => .single (k r) :=
      funext fun r => by cases r <;> rfl
    refine ⟨k, hk, ?_⟩
    rw [hk]
    rintro (i | i) c hc
    · exact (hrow k i c).trans_lt ((mul_lt_mul_of_pos_left (h i .row c hc)
        (half_pos (hw i))).trans_eq (hrow k i (f i)).symm)
    · exact (hcol k i c).trans_lt ((mul_lt_mul_of_pos_left (h i .col c hc)
        (half_pos (hw i))).trans_eq (hcol k i (g i)).symm)

end Contests

end AsymmetricConflict

end

end GameTheoryLib
