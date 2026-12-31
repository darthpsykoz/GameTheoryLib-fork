module

public import GameTheoryLib.NormalForm.Constrained
public import Mathlib.Topology.ContinuousOn
public import Mathlib.Topology.Instances.Real.Lemmas

import Mathlib.Tactic.Linarith

/-!
# Games in which payoffs can jump

Payoffs do not need to be continuous. For example, two sellers may share the customers equally only
if they are at the same place. A game is better-reply secure if the following holds at each profile
that is not an equilibrium: whatever the payoffs are in the limit, some player has an action that
gives more than the own limit payoff, also if the others change their actions a little.

* If the payoffs are continuous, then the game is better-reply secure
  (`isBetterReplySecure_of_continuousOn`).
* The same holds if the *sum* of the payoffs is continuous and each player can secure almost the
  own payoff (`IsPayoffSecure.isBetterReplySecure`).
-/

namespace GameTheoryLib.ConstrainedGame

public section

open Filter Function Set Topology

variable {N : Type*} [DecidableEq N] {E : N → Type*} [∀ i, TopologicalSpace (E i)]
  (G : ConstrainedGame N E ℝ)

/-- With the action `a`, player `i` gets at least `α` for all feasible profiles near `x`. -/
@[expose]
def Secures (x : ∀ i, E i) (i : N) (a : E i) (α : ℝ) : Prop :=
  ∀ᶠ y in 𝓝[univ.pi G.actions] x, α ≤ G.ownPayoff y i a

/-- Let `x` be a feasible profile that is not a Nash equilibrium, and let `v` be a limit of payoff
vectors for profiles that go to `x`. Then some player `i` can secure more than `v i` at `x`.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011),
Definition 47. -/
@[expose]
def IsBetterReplySecure : Prop :=
  ∀ x ∈ univ.pi G.actions, (∃ i, ∃ a ∈ G.actions i, G.payoff x i < G.ownPayoff x i a) →
    ∀ v, (x, v) ∈ closure ((fun y => (y, G.payoff y)) '' univ.pi G.actions) →
      ∃ i, ∃ a ∈ G.actions i, ∃ α, v i < α ∧ G.Secures x i a α

/-- At each profile, each player can secure the own payoff up to a small error. -/
@[expose]
def IsPayoffSecure : Prop :=
  ∀ x ∈ univ.pi G.actions, ∀ i, ∀ ε > 0, ∃ a ∈ G.actions i, G.Secures x i a (G.payoff x i - ε)

variable {G}

omit [∀ i, TopologicalSpace (E i)] in
/-- A feasible profile stays feasible after a feasible deviation. -/
theorem update_mem_pi {x : ∀ i, E i} (hx : x ∈ univ.pi G.actions) {i : N} {a : E i}
    (ha : a ∈ G.actions i) : update x i a ∈ univ.pi G.actions := by
  intro j _
  rcases eq_or_ne j i with rfl | hj
  · simpa using ha
  · simpa [hj] using hx j (mem_univ j)

private theorem tendsto_update {x : ∀ i, E i} {i : N} {a : E i} (ha : a ∈ G.actions i) :
    Tendsto (fun y => update y i a) (𝓝[univ.pi G.actions] x)
      (𝓝[univ.pi G.actions] (update x i a)) :=
  tendsto_nhdsWithin_iff.2 ⟨((continuous_id.update i continuous_const).tendsto x).mono_left
    nhdsWithin_le_nhds, eventually_mem_nhdsWithin.mono fun _ hy => update_mem_pi hy ha⟩

omit [DecidableEq N] in
/-- A limit of payoff vectors belongs to a filter of feasible profiles that go to `x`. -/
theorem exists_filter_of_mem_closure {x : ∀ i, E i} {v : N → ℝ}
    (hv : (x, v) ∈ closure ((fun y => (y, G.payoff y)) '' univ.pi G.actions)) :
    ∃ l : Filter (∀ i, E i), l.NeBot ∧ l ≤ 𝓝[univ.pi G.actions] x ∧
      Tendsto G.payoff l (𝓝 v) := by
  obtain ⟨u, hu, hux⟩ := mem_closure_iff_ultrafilter.1 hv
  rw [← Ultrafilter.mem_coe] at hu
  refine ⟨map Prod.fst (u : Filter ((∀ i, E i) × (N → ℝ))), inferInstance, ?_, ?_⟩
  · refine tendsto_nhdsWithin_iff.2 ⟨(continuous_fst.tendsto _).mono_left hux, ?_⟩
    filter_upwards [hu]
    rintro _ ⟨y, hy, rfl⟩
    exact hy
  · refine tendsto_map'_iff.2 (((continuous_snd.tendsto (x, v)).mono_left hux).congr' ?_)
    filter_upwards [hu]
    rintro _ ⟨y, hy, rfl⟩
    rfl

/-- Games with continuous payoffs are better-reply secure. -/
theorem isBetterReplySecure_of_continuousOn
    (hG : ∀ i, ContinuousOn (fun x => G.payoff x i) (univ.pi G.actions)) :
    G.IsBetterReplySecure := by
  rintro x hx ⟨i, a, ha, hlt⟩ v hv
  have hvx : v i = G.payoff x i := by
    obtain ⟨l, _, h₁, h₂⟩ := exists_filter_of_mem_closure hv
    exact tendsto_nhds_unique (((continuous_apply i).tendsto v).comp h₂) ((hG i x hx).mono_left h₁)
  obtain ⟨α, h₁, h₂⟩ := exists_between hlt
  refine ⟨i, a, ha, α, hvx.trans_lt h₁, ?_⟩
  exact (((hG i _ (update_mem_pi hx ha)).tendsto.comp (tendsto_update ha)).eventually
    (eventually_gt_nhds h₂)).mono fun y hy => hy.le

/-- Let the sum of all payoffs be continuous, and let each player be able to secure almost the own
payoff. Then the game is better-reply secure: if the payoffs jump, then somebody gets less in the
limit and can do better. -/
theorem IsPayoffSecure.isBetterReplySecure [Fintype N] (hG : G.IsPayoffSecure)
    (hsum : ContinuousOn (fun x => ∑ i, G.payoff x i) (univ.pi G.actions)) :
    G.IsBetterReplySecure := by
  rintro x hx ⟨i, a, ha, hlt⟩ v hv
  have hvx : ∑ i, v i = ∑ i, G.payoff x i := by
    obtain ⟨l, _, h₁, h₂⟩ := exists_filter_of_mem_closure hv
    exact tendsto_nhds_unique (((continuous_finsetSum _ fun i _ => continuous_apply i).tendsto
      v).comp h₂) ((hsum x hx).mono_left h₁)
  by_cases h : ∃ j, v j < G.payoff x j
  · obtain ⟨j, hj⟩ := h
    obtain ⟨b, hb, hs⟩ := hG x hx j ((G.payoff x j - v j) / 2) (by linarith)
    exact ⟨j, b, hb, _, by linarith, hs⟩
  · push Not at h
    have hvi : v i = G.payoff x i :=
      ((Finset.sum_eq_sum_iff_of_le fun j _ => h j).1 hvx.symm i (Finset.mem_univ i)).symm
    obtain ⟨b, hb, hs⟩ := hG _ (update_mem_pi hx ha) i ((G.ownPayoff x i a - G.payoff x i) / 2)
      (by linarith)
    refine ⟨i, b, hb, G.payoff (update x i a) i - (G.ownPayoff x i a - G.payoff x i) / 2, ?_,
      ((tendsto_update ha).eventually hs).mono fun y hy => ?_⟩
    · rw [hvi]
      change _ < G.ownPayoff x i a - _
      linarith
    · simpa only [ownPayoff, update_idem] using hy

end

end GameTheoryLib.ConstrainedGame
