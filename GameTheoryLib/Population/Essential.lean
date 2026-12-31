module

public import GameTheoryLib.Population.Carrier

import GameTheoryLib.Population.Equilibrium
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Compact

/-!
# Stable states survive small changes of the payoffs

Take random matching with finitely many actions. A state that resists all mutants is *regular* if it
uses all best replies to itself. If the payoffs change a little, then the new game also has a state
of this kind, and it is close to the old one
(`ResistsMutants.eventually_exists_resistsMutants`). It is the only Nash equilibrium close to the
old state (`ResistsMutants.exists_forall_eq`).

This can fail for states that are not regular, see
`GameTheoryLib.Examples.Population.IrregularState`.

Reference: Hammerstein & Selten, *Game Theory and Evolutionary Biology*, Handbook of Game Theory 2
(1994), ch. 28, §3.4, Result 4. There is no proof in the text.
-/

namespace GameTheoryLib.PopulationGame

public section

open Convexity Filter MathlibExtras Set
open scoped Topology

variable {A : Type*} {u v : A → A → ℝ} {p x : StdSimplex ℝ A}

/-- In random matching, a state is *regular* if it uses all actions that are best replies to it.

Reference: Hammerstein & Selten, *Game Theory and Evolutionary Biology* (1994), §3.4. -/
@[expose] def IsRegular (u : A → A → ℝ) (x : StdSimplex ℝ A) : Prop :=
  ∀ a, (matching u).payoff x a = (matching u).groupPayoff x x → x.weights a ≠ 0

variable [Finite A]

/-- The payoff of an action depends continuously on the matrix and on the state together. -/
theorem continuous_payoff_matching_pair (a : A) :
    Continuous fun z : (A → A → ℝ) × StdSimplex ℝ A => (matching z.1).payoff z.2 a := by
  have := Fintype.ofFinite A
  simp only [matching, iConvexComb_eq_univ_sum]
  exact continuous_finsetSum _ fun b _ =>
    ((StdSimplex.continuous_weights_apply ℝ b).comp continuous_snd).mul
      ((continuous_apply b).comp ((continuous_apply a).comp continuous_fst))

private theorem continuous_groupPayoff_pair :
    Continuous fun z : (A → A → ℝ) × StdSimplex ℝ A => (matching z.1).groupPayoff z.2 z.2 := by
  have := Fintype.ofFinite A
  simp only [groupPayoff_eq_sum]
  exact continuous_finsetSum _ fun b _ =>
    ((StdSimplex.continuous_weights_apply ℝ b).comp continuous_snd).mul
      (continuous_payoff_matching_pair b)

/-- **Limits of equilibria are equilibria**, also if the payoffs change. -/
theorem isClosed_setOf_isNashEquilibrium_matching :
    IsClosed {z : (A → A → ℝ) × StdSimplex ℝ A | (matching z.1).IsNashEquilibrium z.2} := by
  simp only [isNashEquilibrium_iff_forall_payoff_le, ofPred_forall]
  exact isClosed_iInter fun a =>
    isClosed_le (continuous_payoff_matching_pair a) continuous_groupPayoff_pair

/-- Close to a regular equilibrium and for almost the same payoffs, only the actions in use can be
best replies, and all of them are in use. -/
private theorem eventually_support (hp : (matching u).IsNashEquilibrium p)
    (hreg : IsRegular u p) :
    ∀ᶠ z in 𝓝 (u, p), ∀ a, (p.weights a ≠ 0 → z.2.weights a ≠ 0) ∧
      (p.weights a = 0 → (matching z.1).payoff z.2 a < (matching z.1).groupPayoff z.2 z.2) := by
  refine eventually_all.2 fun a => ?_
  by_cases ha : p.weights a = 0
  · have h₁ : (matching u).payoff p a < (matching u).groupPayoff p p :=
      (isNashEquilibrium_iff_forall_payoff_le.1 hp a).lt_of_ne fun h => hreg a h ha
    filter_upwards [((continuous_payoff_matching_pair a).tendsto (u, p)).eventually_lt
      (continuous_groupPayoff_pair.tendsto (u, p)) h₁] with z hz
    exact ⟨fun h => absurd ha h, fun _ => hz⟩
  · have h₁ : Tendsto (fun z : (A → A → ℝ) × StdSimplex ℝ A => z.2.weights a) (𝓝 (u, p))
        (𝓝 (p.weights a)) :=
      ((StdSimplex.continuous_weights_apply ℝ a).comp continuous_snd).tendsto (u, p)
    filter_upwards [h₁.eventually_ne ha] with z hz
    exact ⟨fun _ => hz, fun h => absurd h ha⟩

omit [Finite A] in
/-- Small changes of the payoffs do not change the sign in Haigh's test. -/
private theorem eventually_sum_mul_lt_zero [Fintype A] (hp : (matching u).ResistsMutants p) :
    ∀ᶠ v in 𝓝 u, ∀ z : A → ℝ, (∀ a, p.weights a = 0 → z a = 0) → ∑ a, z a = 0 → z ≠ 0 →
      ∑ a, ∑ b, z a * v a b * z b < 0 := by
  -- It is enough to look at moves of length one, and these are a compact set.
  let K : Set (A → ℝ) := Metric.sphere 0 1 ∩ {z | (∀ a, p.weights a = 0 → z a = 0) ∧ ∑ a, z a = 0}
  have hK : IsCompact K := by
    refine (isCompact_sphere _ _).inter_right ?_
    simp only [ofPred_and, ofPred_forall]
    exact (isClosed_iInter fun a => isClosed_iInter fun _ =>
      isClosed_eq (continuous_apply a) continuous_const).inter
        (isClosed_eq (continuous_finsetSum _ fun a _ => continuous_apply a) continuous_const)
  have hcont : Continuous fun q : (A → A → ℝ) × (A → ℝ) =>
      ∑ a, ∑ b, q.2 a * q.1 a b * q.2 b :=
    continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ =>
      (((continuous_apply a).comp continuous_snd).mul
        ((continuous_apply b).comp ((continuous_apply a).comp continuous_fst))).mul
          ((continuous_apply b).comp continuous_snd)
  have h₁ : ∀ᶠ v in 𝓝 u, ∀ z ∈ K, ∑ a, ∑ b, z a * v a b * z b < 0 := by
    refine hK.eventually_forall_of_forall_eventually fun z hz => ?_
    refine hcont.continuousAt.eventually_lt continuousAt_const ?_
    refine hp.sum_mul_lt_zero hz.2.1 hz.2.2 ?_
    rintro rfl
    simpa using hz.1
  filter_upwards [h₁] with v hv z hz hsum hne
  have hn : 0 < ‖z‖ := norm_pos_iff.2 hne
  have h₂ := hv (‖z‖⁻¹ • z) ⟨by simp [norm_smul, hn.ne'], fun a ha => by simp [hz a ha], by
    simp [← Finset.mul_sum, hsum]⟩
  have h₃ : ∑ a, ∑ b, (‖z‖⁻¹ • z) a * v a b * (‖z‖⁻¹ • z) b =
      ‖z‖⁻¹ ^ 2 * ∑ a, ∑ b, z a * v a b * z b := by
    simp only [Finset.mul_sum, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  rw [h₃] at h₂
  exact neg_of_mul_neg_right h₂ (sq_nonneg _)

/-- **Only one equilibrium is close.** Let `p` be regular and resist all mutants. Then there is a
neighborhood of `p` that contains at most one Nash equilibrium of each game with almost the same
payoffs. -/
theorem ResistsMutants.exists_forall_eq (hp : (matching u).ResistsMutants p)
    (hreg : IsRegular u p) :
    ∃ V ∈ 𝓝 p, ∀ᶠ v in 𝓝 u, ∀ x ∈ V, ∀ y ∈ V, (matching v).IsNashEquilibrium x →
      (matching v).IsNashEquilibrium y → y = x := by
  have := Fintype.ofFinite A
  have h := eventually_support (resistsMutants_matching_iff.1 hp).1 hreg
  rw [nhds_prod_eq, eventually_prod_iff] at h
  obtain ⟨P, hP, Q, hQ, h⟩ := h
  refine ⟨{x | Q x}, hQ, ?_⟩
  filter_upwards [hP, eventually_sum_mul_lt_zero hp] with v hv hneg x hx y hy hNx hNy
  have hzero {x : StdSimplex ℝ A} (hx : Q x) (hN : (matching v).IsNashEquilibrium x) (a : A)
      (ha : p.weights a = 0) : x.weights a = 0 := by
    by_contra h₀
    exact ((h hv hx a).2 ha).ne (hN.payoff_eq (Finsupp.mem_support_iff.2 h₀))
  have hres : (matching v).ResistsMutants x :=
    hNx.resistsMutants_of_sum_mul_lt_zero fun z hz => hneg z fun a ha =>
      hz a ((h hv hx a).2 ha).ne
  refine hres.eq_of_isNashEquilibrium hNy fun a ha =>
    hNx.payoff_eq (Finsupp.mem_support_iff.2 ((h hv hx a).1 fun h₀ => ?_))
  exact Finsupp.mem_support_iff.1 ha (hzero hy hNy a h₀)

open Classical in
/-- All actions that `p` does not use get the bad payoff `-M`. -/
private noncomputable def penalty (p : StdSimplex ℝ A) (M : ℝ) (v : A → A → ℝ) (a b : A) : ℝ :=
  if p.weights a = 0 then -M else v a b

omit [Finite A] in
private theorem payoff_penalty_of_ne {M : ℝ} {a : A} (ha : p.weights a ≠ 0) :
    (matching (penalty p M v)).payoff x a = (matching v).payoff x a := by
  have h : penalty p M v a = v a := funext fun b => ite_eq_right ha
  simp only [matching, h]

/-- With the bad payoffs, an equilibrium only uses actions of `p`. -/
private theorem weights_eq_zero_of_penalty {M : ℝ} (hM : ∀ a b, -M < v a b)
    (hx : (matching (penalty p M v)).IsNashEquilibrium x) {a : A} (ha : p.weights a = 0) :
    x.weights a = 0 := by
  have := Fintype.ofFinite A
  by_contra h₀
  obtain ⟨b, hb⟩ := Finsupp.support_nonempty_iff.2 p.weights_ne_zero
  have h₁ := isNashEquilibrium_iff_forall_payoff_le.1 hx b
  rw [← hx.payoff_eq (Finsupp.mem_support_iff.2 h₀),
    payoff_penalty_of_ne (Finsupp.mem_support_iff.1 hb)] at h₁
  have h₂ : (matching (penalty p M v)).payoff x a = -M := by
    have h : penalty p M v a = fun _ => -M := funext fun b => ite_eq_left ha
    simp only [matching, h, iConvexComb_const]
  rw [h₂] at h₁
  refine h₁.not_gt ?_
  have h₃ : ∑ c, x.weights c * -M < ∑ c, x.weights c * v b c :=
    Finset.sum_lt_sum (fun c _ => mul_le_mul_of_nonneg_left (hM b c).le (x.weights_nonneg c))
      ⟨a, Finset.mem_univ a, mul_lt_mul_of_pos_left (hM b a) ((x.weights_nonneg a).lt_of_ne' h₀)⟩
  rw [← Finset.sum_mul, x.total_of_fintype, one_mul] at h₃
  have h₄ : (matching v).payoff x b = ∑ c, x.weights c * v b c := by
    simp only [matching, iConvexComb_eq_univ_sum]
  rwa [h₄]

omit [Finite A] in
private theorem groupPayoff_penalty {M : ℝ} {y : StdSimplex ℝ A}
    (hy : ∀ a, p.weights a = 0 → y.weights a = 0) :
    (matching (penalty p M v)).groupPayoff y x = (matching v).groupPayoff y x :=
  iConvexComb_congr fun _ ha => payoff_penalty_of_ne fun h => ha (hy _ h)

/-- **Regular stable states survive small changes of the payoffs.** Let `p` be regular and resist
all mutants. Then each game with almost the same payoffs has a regular state close to `p` that
resists all mutants.

Reference: Hammerstein & Selten, *Game Theory and Evolutionary Biology* (1994), Result 4. In random
matching with finitely many actions, a state is evolutionarily stable if and only if it resists all
mutants (`isEvolutionarilyStable_matching_iff`). -/
theorem ResistsMutants.eventually_exists_resistsMutants (hp : (matching u).ResistsMutants p)
    (hreg : IsRegular u p) {U : Set (StdSimplex ℝ A)} (hU : U ∈ 𝓝 p) :
    ∀ᶠ v in 𝓝 u, ∃ x ∈ U, (matching v).ResistsMutants x ∧ IsRegular v x := by
  have := Fintype.ofFinite A
  have hN := (resistsMutants_matching_iff.1 hp).1
  -- Give a bad payoff to all actions that `p` does not use. Then an equilibrium only uses actions
  -- of `p`, and for the matrix `u`, the only equilibrium is `p`.
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ a b, -M < u a b := by
    obtain ⟨M, hM⟩ := (Set.finite_range fun s : A × A => |u s.1 s.2|).bddAbove
    exact ⟨M + 1, fun a b => by linarith [neg_abs_le (u a b), hM ⟨(a, b), rfl⟩]⟩
  have hMv : ∀ᶠ v in 𝓝 u, ∀ a b, -M < v a b := eventually_all.2 fun a => eventually_all.2 fun b =>
    (((continuous_apply b).comp (continuous_apply a)).tendsto u).eventually_const_lt (hM a b)
  have honly {x : StdSimplex ℝ A} (hx : (matching (penalty p M u)).IsNashEquilibrium x) :
      x = p := by
    by_contra hne
    have hzero (a : A) (ha : p.weights a = 0) := weights_eq_zero_of_penalty hM hx ha
    have hbest : (matching u).groupPayoff x p = (matching u).groupPayoff p p :=
      (iConvexComb_congr fun a ha => hN.payoff_eq (Finsupp.mem_support_iff.2 fun h =>
        ha (hzero a h))).trans (iConvexComb_const x _)
    have h₁ := (resistsMutants_matching_iff.1 hp).2 x hne hbest
    have h₂ := hx p
    rw [groupPayoff_penalty fun _ h => h, groupPayoff_penalty hzero] at h₂
    exact h₁.not_ge h₂
  have hpen : Continuous fun v : A → A → ℝ => penalty p M v :=
    continuous_pi fun a => continuous_pi fun b => by
      by_cases ha : p.weights a = 0
      · simp only [penalty, ite_eq_left ha]
        exact continuous_const
      · simp only [penalty, ite_eq_right ha]
        exact (continuous_apply b).comp (continuous_apply a)
  -- So for almost the same payoffs, these equilibria are close to `p`.
  have h := eventually_support hN hreg
  rw [nhds_prod_eq, eventually_prod_iff] at h
  obtain ⟨P, hP, Q, hQ, h⟩ := h
  have hclose : ∀ᶠ v in 𝓝 u, ∀ x ∈ (interior (U ∩ {x | Q x}))ᶜ,
      ¬(matching (penalty p M v)).IsNashEquilibrium x := by
    refine isOpen_interior.isClosed_compl.isCompact.eventually_forall_of_forall_eventually
      fun x hx => ?_
    have hopen := (isClosed_setOf_isNashEquilibrium_matching (A := A)).isOpen_compl.preimage
      ((hpen.comp continuous_fst).prodMk continuous_snd)
    refine hopen.mem_nhds (x := (u, x)) fun h₁ => hx ?_
    have h₂ : x = p := honly h₁
    rw [h₂]
    exact mem_interior_iff_mem_nhds.2 (inter_mem hU hQ)
  filter_upwards [hP, hMv, hclose, eventually_sum_mul_lt_zero hp] with v hv hMv hclose hneg
  have : Nonempty A := p.nonempty
  obtain ⟨x, hx⟩ := (matching (penalty p M v)).exists_isNashEquilibrium
    (continuous_payoff_matching _)
  have hxU := interior_subset (not_notMem.1 fun h => hclose x h hx)
  have hzero (a : A) (ha : p.weights a = 0) := weights_eq_zero_of_penalty hMv hx ha
  have hsupp := h hv hxU.2
  have hNx : (matching v).IsNashEquilibrium x := by
    refine isNashEquilibrium_iff_forall_payoff_le.2 fun a => ?_
    by_cases ha : p.weights a = 0
    · exact ((hsupp a).2 ha).le
    · have h₁ := isNashEquilibrium_iff_forall_payoff_le.1 hx a
      rwa [payoff_penalty_of_ne ha, groupPayoff_penalty hzero] at h₁
  exact ⟨x, hxU.1, hNx.resistsMutants_of_sum_mul_lt_zero fun z hz => hneg z fun a ha =>
    hz a ((hsupp a).2 ha).ne, fun a ha => (hsupp a).1 fun h₀ => ((hsupp a).2 h₀).ne ha⟩

end

end GameTheoryLib.PopulationGame
