module

public import GameTheoryLib.ExtensiveForm.PlanChanges
public import GameTheoryLib.NormalForm.Proper

import GameTheoryLib.ExtensiveForm.AgentForm
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Sequences

/-!
# Quasi-perfect equilibria

All players make small mistakes. In a quasi-perfect equilibrium, each player acts optimally at each
information set against the mistakes of the other players. But the player does not expect own
mistakes later in the game.

Each proper equilibrium of the normal form gives a quasi-perfect equilibrium of the extensive game,
if all players have perfect recall (`exists_isQuasiPerfect_of_isProperEquilibrium`). So a concept
that only looks at the normal form also controls the behavior after unexpected moves. In particular,
there is always a quasi-perfect equilibrium (`exists_isQuasiPerfect`).

A quasi-perfect equilibrium has beliefs that make it a sequential equilibrium
(`IsQuasiPerfect.exists_isSequentialEquilibrium`). It is also a perfect equilibrium of the normal
form (`IsQuasiPerfect.isPerfectEquilibrium`).

Reference: Hillas & Kohlberg, *Foundations of Strategic Equilibrium*, in: *Handbook of Game Theory*
3 (2002), ch. 42, §10.4, after van Damme (1984).
-/

namespace GameTheoryLib.ExtensiveGame

@[expose] public section

open Convexity Filter MathlibExtras
open scoped Topology

universe u v w

variable {N : Type u} [DecidableEq N] {G : ExtensiveGame N}

/-- The strategy `σ` of player `i` is optimal at the information set `h` against `b`, if the player
follows it from now on. The nodes of `h` have the probabilities for `b`. -/
def IsOptimalAt (b : G.BehavioralProfile) (i : N) (h : G.info.label i)
    (σ : G.BehavioralStrategy i) : Prop :=
  ∀ γ : G.BehavioralStrategy i,
    (G.tree.visitSum b i h fun t => t.behavioralPayoff (Function.update b i γ) i) ≤
      G.tree.visitSum b i h fun t => t.behavioralPayoff (Function.update b i σ) i

/-- A **quasi-perfect equilibrium** `b` is a limit of profiles `β k` with two properties. All
actions are used. And at each information set, the strategy of the player in `b` is optimal from now
on, if the other players use `β k`.

Reference: Hillas & Kohlberg, *Foundations of Strategic Equilibrium* (2002), §10.4. -/
def IsQuasiPerfect (b : G.BehavioralProfile) : Prop :=
  ∃ β : ℕ → G.BehavioralProfile, (∀ k i h a, 0 < (β k i h).weights a) ∧
    Tendsto β atTop (𝓝 b) ∧ ∀ k i h, IsOptimalAt (β k) i h (b i)

section OneShot

variable {b : G.BehavioralProfile} {i : N} {σ : G.BehavioralStrategy i}

/-- The value of the action `a` at `g` if the player follows `σ` later. -/
private noncomputable def actionValue (b : G.BehavioralProfile) (i : N) (σ : G.BehavioralStrategy i)
    (g : G.info.label i) (a : G.info.action i g) : ℝ :=
  open Classical in G.tree.visitSum b i g fun t => t.oneShotPayoff
    (Function.update b i (Function.update σ g (.single a))) (Function.update b i σ) i

/-- If the player moves once with `γ` and then follows `σ`, then the value is an average. -/
private theorem visitSum_oneShotPayoff (hi : G.PerfectRecall i) (γ : G.BehavioralStrategy i)
    (g : G.info.label i) :
    (G.tree.visitSum b i g fun t =>
      t.oneShotPayoff (Function.update b i γ) (Function.update b i σ) i) =
      (γ g).iConvexComb (actionValue b i σ g) := by
  classical
  unfold actionValue
  rw [← GameTree.visitSum_iConvexComb]
  refine GameTree.visitSum_congr_node fun x => ?_
  obtain ⟨next, hx, -⟩ := GameTree.exists_subtree_eq hi.noAbsentMindedness x
  rw [hx]
  simp only [GameTree.oneShotPayoff, Function.update_self, iConvexComb_single]

/-- The value of `σ` is the average value of its actions. -/
private theorem visitSum_behavioralPayoff (hi : G.PerfectRecall i) (g : G.info.label i) :
    (G.tree.visitSum b i g fun t => t.behavioralPayoff (Function.update b i σ) i) =
      (σ g).iConvexComb (actionValue b i σ g) := by
  rw [← visitSum_oneShotPayoff hi]
  simp only [GameTree.oneShotPayoff_self]

/-- A change of one action does not change the play after it. -/
private theorem visitSum_update_single [DecidableEq (G.info.label i)] (hi : G.PerfectRecall i)
    (g : G.info.label i) (a : G.info.action i g) :
    (G.tree.visitSum b i g fun t => t.behavioralPayoff
      (Function.update b i (Function.update σ g (.single a))) i) = actionValue b i σ g a := by
  have h := visitSum_oneShotPayoff (b := b) (σ := σ) hi (Function.update σ g (.single a)) g
  rw [Function.update_self, iConvexComb_single] at h
  rw [← h]
  refine GameTree.visitSum_congr_node fun x => ?_
  obtain ⟨next, hx, hocc⟩ := GameTree.exists_subtree_eq hi.noAbsentMindedness x
  rw [hx]
  simp only [GameTree.oneShotPayoff, GameTree.behavioralPayoff, Function.update_self]
  refine congrArg (StdSimplex.iConvexComb _) (funext fun c => GameTree.behavioralPayoff_congr ?_ i)
  intro j k hk
  by_cases hj : j = i
  · subst hj
    have hkg : k ≠ g := fun hkg => hocc c (hkg ▸ hk)
    rw [Function.update_self, Function.update_self, Function.update_of_ne hkg]
  · rw [Function.update_of_ne hj, Function.update_of_ne hj]

/-- If no single move helps later, then the best changes only concern the first move. -/
private theorem visitSum_le_of_later (hb : ∀ i h a, 0 < (b i h).weights a)
    (hchance : G.tree.HasFullChance) (hi : G.PerfectRecall i) {g : G.info.label i}
    (hlater : ∀ k ∈ G.tree.followers g, k ≠ g → ∀ γ : G.BehavioralStrategy i,
      (γ k).iConvexComb (actionValue b i σ k) ≤ (σ k).iConvexComb (actionValue b i σ k))
    (γ : G.BehavioralStrategy i) :
    (G.tree.visitSum b i g fun t => t.behavioralPayoff (Function.update b i γ) i) ≤
      (γ g).iConvexComb (actionValue b i σ g) := by
  classical
  let := Fintype.ofFinite (G.info.label i)
  have hone (k) : 0 < G.tree.visitSum b i k fun _ => 1 :=
    GameTree.visitSum_one_pos hb hchance (G.occurs i k)
  let F (r : GameTree G.info) : ℝ :=
    r.oneShotPayoff (Function.update b i γ) (Function.update b i σ) i -
      r.behavioralPayoff (Function.update b i σ) i
  rw [← visitSum_oneShotPayoff hi, ← sub_nonpos, ← GameTree.visitSum_sub]
  have hnode : (G.tree.visitSum b i g fun r => r.behavioralPayoff (Function.update b i γ) i -
      r.oneShotPayoff (Function.update b i γ) (Function.update b i σ) i) =
      G.tree.visitSum b i g fun r => ∑ k ∈ Finset.univ.erase g,
        r.visitSum (Function.update b i γ) i k F := by
    refine GameTree.visitSum_congr_node fun x => ?_
    have hno := hi.noAbsentMindedness.subtree x
    obtain ⟨next, hx, -⟩ := GameTree.exists_subtree_eq hi.noAbsentMindedness x
    rw [hx] at hno ⊢
    have h := GameTree.behavioralPayoff_update_sub (Function.update b i σ) γ (.decision i g next)
    rw [Function.update_idem, ← Finset.add_sum_erase _ _ (Finset.mem_univ g),
      GameTree.visitSum_decision_self hno] at h
    linarith
  rw [hnode, GameTree.visitSum_finsetSum]
  refine Finset.sum_nonpos fun k hk => ?_
  have hkg := Finset.ne_of_mem_erase hk
  by_cases hkf : k ∈ G.tree.followers g
  · obtain ⟨c, hc⟩ := hi.exists_visitSum_visitSum_update (hb i) γ g k
    have hc₀ : 0 ≤ c := by
      have h := hc fun _ => 1
      refine nonneg_of_mul_nonneg_left (h ▸ ?_) (hone k)
      exact GameTree.visitSum_nonneg (fun t => GameTree.visitSum_nonneg (fun _ => zero_le_one) t) _
    rw [hc]
    refine mul_nonpos_of_nonneg_of_nonpos hc₀ ?_
    rw [GameTree.visitSum_sub, visitSum_oneShotPayoff hi, visitSum_behavioralPayoff hi]
    exact sub_nonpos.2 (hlater k hkf hkg γ)
  · refine (GameTree.visitSum_congr_node (F' := fun _ => 0 * 0) fun x => ?_).trans_le ?_
    · rw [zero_mul]
      exact GameTree.visitSum_of_not_occurs fun hx =>
        hkf (GameTree.mem_followers_of_occurs_subtree x hx)
    · rw [GameTree.visitSum_const_mul, zero_mul]

/-- If each action that `σ` uses is the first action of a best plan from there on, then `σ` is
optimal at each information set. The proof goes backward. -/
private theorem isOptimalAt_of_support (hb : ∀ i h a, 0 < (b i h).weights a)
    (hchance : G.tree.HasFullChance) (hi : G.PerfectRecall i)
    (hσ : ∀ g a, 0 < (σ g).weights a → ∃ s : G.Strategy i, s g = a ∧ ∀ t : G.Strategy i,
      (G.tree.visitSum b i g fun r => r.behavioralPayoff
        (Function.update b i (G.info.toBehavioral t)) i) ≤
      G.tree.visitSum b i g fun r => r.behavioralPayoff
        (Function.update b i (G.info.toBehavioral s)) i) (g : G.info.label i) :
    IsOptimalAt b i g σ := by
  classical
  obtain ⟨d, hd⟩ := hi.exists_depth (G.occurs i)
  obtain ⟨M, hM⟩ := (Set.finite_range d).bddAbove
  have hM' (k) : d k ≤ M := hM ⟨k, rfl⟩
  have key : ∀ n, ∀ g, M - d g = n → ∀ γ : G.BehavioralStrategy i,
      (γ g).iConvexComb (actionValue b i σ g) ≤ (σ g).iConvexComb (actionValue b i σ g) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      rintro g rfl γ
      have hlater := visitSum_le_of_later (σ := σ) (g := g) hb hchance hi fun k hk hkg =>
        ih (M - d k) (by have := hd g k hk hkg; have := hM' k; omega) k rfl
      refine (iConvexComb_max_iff _ _).2 (fun a ha a' => ?_) (γ g)
      obtain ⟨s, rfl, hs⟩ := hσ g a
        ((StdSimplex.weights_nonneg _).lt_of_ne' (Finsupp.mem_support_iff.1 ha))
      obtain ⟨t, ht⟩ := GameTree.exists_visitSum_le_toBehavioral hi.noAbsentMindedness b
        (Function.update σ g (.single a')) g
      rw [visitSum_update_single hi] at ht
      refine (ht.trans (hs t)).trans ((hlater _).trans_eq ?_)
      exact iConvexComb_single _ _
  intro γ
  rw [visitSum_behavioralPayoff (σ := σ) hi]
  exact (visitSum_le_of_later (σ := σ) hb hchance hi (fun k _ _ => key _ k rfl) γ).trans
    (key _ g rfl γ)

end OneShot

/-! ### Proper equilibria are quasi-perfect -/

section Proper

variable [Fintype N] {ε : ℝ} {ν : G.MixedProfile}

/-- The behavioral profile with the same probabilities as the mixed profile. -/
private noncomputable abbrev behavioral (ν : G.MixedProfile) : G.BehavioralProfile :=
  fun i => G.tree.conditionalBehavioral (ν i)

private theorem expectedPayoff_deviate_single (hrecall : ∀ i, G.PerfectRecall i) (i : N)
    (s : G.Strategy i) :
    G.toNormalForm.expectedPayoff (StrategicGame.deviate (G := G.toNormalForm.mixedExtension)
      ν i (.single s)) i =
      G.tree.behavioralPayoff (Function.update (behavioral ν) i (G.info.toBehavioral s)) i := by
  have h : G.behavioralOutcome (Function.update (behavioral ν) i (G.info.toBehavioral s)) =
      G.mixedOutcome (Function.update ν i (.single s)) := by
    refine G.behavioralOutcome_eq_mixedOutcome fun j => ?_
    by_cases hj : j = i
    · subst hj
      intro z
      rw [Function.update_self, Function.update_self]
      exact iConvexComb_single _ _
    · rw [Function.update_of_ne hj, Function.update_of_ne hj]
      exact (hrecall j).realizationEquivalent_conditionalBehavioral (ν j)
  rw [GameTree.behavioralPayoff_eq]
  refine (G.mixedExtension_payoff (Function.update ν i (.single s)) i).trans ?_
  rw [← h]

omit [DecidableEq N] [Fintype N] in
private theorem weights_le_eventWeight {i : N} {R : Set (G.Strategy i)} {s : G.Strategy i}
    (hs : s ∈ R) : (ν i).weights s ≤ eventWeight (ν i) R := by
  classical
  refine ((mul_one _).symm.trans (iConvexComb_ite (ν i) s 1).symm).trans_le
    (iConvexComb_mono fun t _ => ?_)
  by_cases ht : t = s
  · simp [ht, hs]
  · simp only [ht, ite_false]
    by_cases hR : t ∈ R <;> simp [hR]

omit [Fintype N] in
private theorem behavioral_pos (hrecall : ∀ i, G.PerfectRecall i)
    (hν : ∀ i s, 0 < (ν i).weights s) (i : N)
    (h : G.info.label i) (a : G.info.action i h) : 0 < (behavioral ν i h).weights a := by
  obtain ⟨s, hs, ha⟩ := GameTree.exists_mem_reaching (hrecall i).noAbsentMindedness (G.occurs i h) a
  have h₁ := G.tree.eventWeight_mul_conditionalBehavioral (ν i) h a
  have h₂ : 0 < eventWeight (ν i) (G.tree.reaching i h ∩ {s | s h = a}) :=
    (hν i s).trans_le (weights_le_eventWeight ⟨hs, ha⟩)
  rw [← h₁] at h₂
  exact pos_of_mul_pos_right h₂ ((hν i s).le.trans (weights_le_eventWeight hs))

/-- **One step to quasi-perfect equilibria.** Let `ν` be an `ε`-proper profile of the normal form.
If `σ` only uses actions with a probability that is not too small in `ν`, then it is optimal at each
information set. -/
private theorem isOptimalAt_of_isEpsilonProper (hrecall : ∀ i, G.PerfectRecall i)
    (hchance : G.tree.HasFullChance) (hν : G.toNormalForm.IsEpsilonProper ε ν) {i : N}
    {σ : G.BehavioralStrategy i} (hσ : ∀ h a, 0 < (σ h).weights a →
      Nat.card (G.Strategy i) * ε < (behavioral ν i h).weights a) (h : G.info.label i) :
    IsOptimalAt (behavioral ν) i h σ := by
  classical
  let := Fintype.ofFinite (G.Strategy i)
  have hpos : ∀ i s, 0 < (ν i).weights s := hν.1
  have hb := behavioral_pos hrecall hpos
  have hi := hrecall i
  refine isOptimalAt_of_support hb hchance hi (fun g a ha => ?_) h
  let b := behavioral ν
  let W (s : G.Strategy i) : ℝ := G.tree.visitSum b i g fun r =>
    r.behavioralPayoff (Function.update b i (G.info.toBehavioral s)) i
  by_contra! hno
  let R := G.tree.reaching i g
  have hR : 0 < eventWeight (ν i) R := by
    obtain ⟨s, hs, -⟩ := GameTree.exists_mem_reaching hi.noAbsentMindedness (G.occurs i g) a
    exact (hpos i s).trans_le (weights_le_eventWeight hs)
  -- A plan that is not optimal from `g` on is unlikely.
  have hsmall (s : G.Strategy i) (hs : s ∈ R) (hsa : s g = a) :
      (ν i).weights s ≤ ε * eventWeight (ν i) R := by
    obtain ⟨t, ht⟩ := hno s hsa
    let s' : G.Strategy i := fun k => if k ∈ G.tree.followers g then t k else s k
    have hoff : ∀ k ∉ G.tree.followers g,
        G.info.toBehavioral s' k = G.info.toBehavioral s k := fun k hk => by
      simp only [InformationSets.toBehavioral, s', hk, ite_false]
    have hbelow := hi.onlyBelow_followers g
    have hW : W s' = W t := by
      refine GameTree.visitSum_congr_node fun x => GameTree.behavioralPayoff_congr ?_ i
      intro j k hk
      by_cases hj : j = i
      · subst hj
        rw [Function.update_self, Function.update_self]
        simp only [InformationSets.toBehavioral, s',
          GameTree.mem_followers_of_occurs_subtree x hk, ite_true]
      · rw [Function.update_of_ne hj, Function.update_of_ne hj]
    have hs₁ := (GameTree.mem_reaching_iff hb hchance).1 hs
    have hs' : s' ∈ R := by
      refine (GameTree.mem_reaching_iff hb hchance).2 ?_
      rwa [GameTree.visitSum_eq_of_onlyBelow _ hoff hbelow hi.noAbsentMindedness]
    obtain ⟨c, hc⟩ := hi.exists_visitSum_update (hb i) (G.info.toBehavioral s) g
    have hc₀ : 0 < c := by
      rw [hc] at hs₁
      exact pos_of_mul_pos_left hs₁ (GameTree.visitSum_nonneg (fun _ => zero_le_one) _)
    have hgain := GameTree.behavioralPayoff_sub_of_onlyBelow b hoff hbelow hi.noAbsentMindedness
    rw [hc, GameTree.visitSum_sub] at hgain
    have hlt : G.toNormalForm.expectedPayoff
        (StrategicGame.deviate (G := G.toNormalForm.mixedExtension) ν i (.single s)) i <
        G.toNormalForm.expectedPayoff
          (StrategicGame.deviate (G := G.toNormalForm.mixedExtension) ν i (.single s')) i := by
      rw [expectedPayoff_deviate_single hrecall, expectedPayoff_deviate_single hrecall,
        ← sub_pos, hgain]
      refine mul_pos hc₀ (sub_pos.2 ?_)
      change W s < W s'
      rw [hW]
      exact ht
    have hε : 0 ≤ ε := by
      have h₁ := (hpos i s).trans_le (hν.2 i s s' hlt)
      exact (pos_of_mul_pos_left h₁ (hpos i s').le).le
    exact (hν.2 i s s' hlt).trans (mul_le_mul_of_nonneg_left (weights_le_eventWeight hs') hε)
  have hsum : eventWeight (ν i) (R ∩ {s | s g = a}) ≤
      Nat.card (G.Strategy i) * (ε * eventWeight (ν i) R) := by
    rw [eventWeight, iConvexComb_indicator]
    refine (Finset.sum_le_card_nsmul _ _ (ε * eventWeight (ν i) R) fun s hs => ?_).trans ?_
    · rw [mul_one]
      exact hsmall s (Finset.mem_filter.1 hs).2.1 (Finset.mem_filter.1 hs).2.2
    · rw [nsmul_eq_mul]
      have hε : 0 ≤ ε * eventWeight (ν i) R := by
        obtain ⟨s, hs, hsa⟩ := GameTree.exists_mem_reaching hi.noAbsentMindedness (G.occurs i g) a
        exact (hpos i s).le.trans (hsmall s hs hsa)
      refine mul_le_mul_of_nonneg_right (Nat.cast_le.2 ?_) hε
      rw [Nat.card_eq_fintype_card]
      exact Finset.card_le_univ _
  rw [← G.tree.eventWeight_mul_conditionalBehavioral] at hsum
  have := hσ g a ha
  have := mul_lt_mul_of_pos_left this hR
  change eventWeight (ν i) R * (behavioral ν i g).weights a ≤ _ at hsum
  linarith

/-- **Proper equilibria are quasi-perfect.** Each proper equilibrium of the normal form has an
equivalent behavioral profile that is a quasi-perfect equilibrium of the extensive game. All players
need perfect recall, and each branch of a chance move needs a positive probability.

Reference: Hillas & Kohlberg, *Foundations of Strategic Equilibrium* (2002), Theorem 6. -/
theorem exists_isQuasiPerfect_of_isProperEquilibrium (hrecall : ∀ i, G.PerfectRecall i)
    (hchance : G.tree.HasFullChance) {μ : G.MixedProfile}
    (hμ : G.toNormalForm.IsProperEquilibrium μ) :
    ∃ b : G.BehavioralProfile, IsQuasiPerfect b ∧ ∀ i, G.RealizationEquivalent i (μ i) (b i) := by
  classical
  obtain ⟨ε, ν, -, hε₀, hν, hlim⟩ := hμ
  have (i : N) (h : G.info.label i) : FirstCountableTopology (MixedStrategy (G.info.action i h)) :=
    (StdSimplex.isEmbedding_toFun_comp_weights ℝ _).firstCountableTopology
  obtain ⟨b, φ, hφ, hb⟩ := CompactSpace.tendsto_subseq fun k => behavioral (ν k)
  have hcoord (i : N) (h : G.info.label i) (a : G.info.action i h) :
      Tendsto (fun k => (behavioral (ν (φ k)) i h).weights a) atTop (𝓝 ((b i h).weights a)) := by
    have hc : Continuous fun b : G.BehavioralProfile => b i h :=
      (continuous_apply h).comp (continuous_apply i)
    exact (((StdSimplex.continuous_weights_apply ℝ a).comp hc).tendsto b).comp hb
  have hev : ∀ᶠ k in atTop, ∀ i h a, 0 < (b i h).weights a →
      Nat.card (G.Strategy i) * ε (φ k) < (behavioral (ν (φ k)) i h).weights a := by
    refine eventually_all.2 fun i => eventually_all.2 fun h => eventually_all.2 fun a => ?_
    by_cases ha : 0 < (b i h).weights a
    · have h₀ : Tendsto (fun k => (Nat.card (G.Strategy i) : ℝ) * ε (φ k)) atTop (𝓝 0) := by
        simpa using (hε₀.comp hφ.tendsto_atTop).const_mul (Nat.card (G.Strategy i) : ℝ)
      exact (h₀.eventually_lt (hcoord i h a) ha).mono fun k hk _ => hk
    · exact Eventually.of_forall fun k h => (ha h).elim
  obtain ⟨K, hK⟩ := eventually_atTop.1 hev
  refine ⟨b, ⟨fun k => behavioral (ν (φ (k + K))), fun k =>
    behavioral_pos hrecall (hν _).1, hb.comp (tendsto_add_atTop_nat K), fun k i h =>
    isOptimalAt_of_isEpsilonProper hrecall hchance (hν _) (hK (k + K) (Nat.le_add_left K k) i) h⟩,
    fun i z => ?_⟩
  -- The probabilities of the terminal histories are continuous.
  let := Fintype.ofFinite (G.Strategy i)
  have h₁ : Tendsto (fun k => G.tree.realization i (behavioral (ν (φ k)) i) z) atTop
      (𝓝 (G.tree.realization i (b i) z)) :=
    (((GameTree.continuous_realization G.tree z).comp (continuous_apply i)).tendsto b).comp hb
  have h₂ : Tendsto (fun k => ∑ s : G.Strategy i, (ν (φ k) i).weights s *
      G.tree.realization i (G.info.toBehavioral s) z) atTop
      (𝓝 (∑ s : G.Strategy i, (μ i).weights s * G.tree.realization i (G.info.toBehavioral s) z)) :=
    tendsto_finsetSum _ fun s _ => ((hlim i s).comp hφ.tendsto_atTop).mul_const _
  rw [iConvexComb_eq_univ_sum]
  refine tendsto_nhds_unique h₂ (h₁.congr fun k => ?_)
  exact ((hrecall i).realizationEquivalent_conditionalBehavioral (ν (φ k) i) z).symm.trans
    (iConvexComb_eq_univ_sum _ _)

end Proper

/-- **Every finite game with perfect recall has a quasi-perfect equilibrium.** Each branch of a
chance move has to have a positive probability.

Reference: Hillas & Kohlberg, *Foundations of Strategic Equilibrium* (2002), §10.4. -/
theorem exists_isQuasiPerfect [Finite N] (hrecall : ∀ i, G.PerfectRecall i)
    (hchance : G.tree.HasFullChance) : ∃ b : G.BehavioralProfile, IsQuasiPerfect b := by
  let := Fintype.ofFinite N
  have (i : N) : Finite (G.toNormalForm.strategy i) := inferInstanceAs (Finite (G.Strategy i))
  have (i : N) : Nonempty (G.toNormalForm.strategy i) :=
    inferInstanceAs (Nonempty (G.Strategy i))
  obtain ⟨μ, hμ⟩ := G.toNormalForm.exists_isProperEquilibrium
  obtain ⟨b, hb, -⟩ := exists_isQuasiPerfect_of_isProperEquilibrium hrecall hchance hμ
  exact ⟨b, hb⟩

/-! ### Consequences -/

variable {b : G.BehavioralProfile}

/-- **Quasi-perfect equilibria are sequential.** There are beliefs that make a quasi-perfect
equilibrium a sequential equilibrium.

Reference: Hillas & Kohlberg, *Foundations of Strategic Equilibrium* (2002), §10.4. -/
theorem IsQuasiPerfect.exists_isSequentialEquilibrium [Finite N] (h : IsQuasiPerfect b)
    (hchance : G.tree.HasFullChance) : ∃ μ, IsSequentialEquilibrium b μ := by
  obtain ⟨β, hpos, hβ, hopt⟩ := h
  choose ν hν using fun k => exists_isBayesian (hpos k) hchance
  have (i : N) (h : G.info.label i) : FirstCountableTopology (StdSimplex ℝ (G.tree.Node i h)) :=
    (StdSimplex.isEmbedding_toFun_comp_weights ℝ _).firstCountableTopology
  obtain ⟨μ, φ, hφ, hμ⟩ := CompactSpace.tendsto_subseq ν
  have hlim := hβ.comp hφ.tendsto_atTop
  refine ⟨μ, ⟨_, _, fun n => hpos (φ n), fun n => hν (φ n), hlim, hμ⟩, fun i g γ => ?_⟩
  have htend (σ : G.BehavioralStrategy i) := tendsto_average hμ (i := i) (h := g)
    (F := fun n t => t.behavioralPayoff (Function.update (β (φ n)) i σ) i)
    (F₀ := fun t => t.behavioralPayoff (Function.update b i σ) i) fun t =>
      (((t.continuous_behavioralPayoff i).comp
        (continuous_id.update i continuous_const)).tendsto b).comp hlim
  have h₀ := htend (b i)
  rw [Function.update_eq_self] at h₀
  refine le_of_tendsto_of_tendsto' (htend γ) h₀ fun n => ?_
  have hreach := GameTree.visitSum_one_pos (hpos (φ n)) hchance (G.occurs i g)
  refine le_of_mul_le_mul_left ?_ hreach
  exact (((hν (φ n)).mul_average i g _).trans_le (hopt (φ n) i g γ)).trans_eq
    ((hν (φ n)).mul_average i g _).symm

/-- **Quasi-perfect equilibria are perfect in the normal form.** If each player draws a complete
plan from a quasi-perfect equilibrium before play, then this is a perfect equilibrium of the normal
form. In particular, nobody uses a weakly dominated plan.

Reference: Hillas & Kohlberg, *Foundations of Strategic Equilibrium* (2002), §10.4. -/
theorem IsQuasiPerfect.isPerfectEquilibrium [Fintype N] (h : IsQuasiPerfect b)
    (hrecall : ∀ i, G.PerfectRecall i) (hchance : G.tree.HasFullChance) :
    G.toNormalForm.IsPerfectEquilibrium fun i => G.info.mixedOfBehavioral (b i) := by
  classical
  obtain ⟨β, hpos, hβ, hopt⟩ := h
  have (i : N) : Finite (G.toNormalForm.strategy i) := inferInstanceAs (Finite (G.Strategy i))
  refine StrategicGame.isPerfectEquilibrium_iff.2
    ⟨fun k i => G.info.mixedOfBehavioral (β k i), fun k i (s : G.Strategy i) => ?_,
      fun i (s : G.Strategy i) => ?_, fun k i p => ?_⟩
  · let := Fintype.ofFinite (G.info.label i)
    change 0 < (G.info.mixedOfBehavioral (β k i)).weights s
    rw [G.info.mixedOfBehavioral_weights]
    exact Finset.prod_pos fun h _ => hpos k i h (s h)
  · let := Fintype.ofFinite (G.info.label i)
    change Tendsto (fun k => (G.info.mixedOfBehavioral (β k i)).weights s) atTop
      (𝓝 ((G.info.mixedOfBehavioral (b i)).weights s))
    simp only [G.info.mixedOfBehavioral_weights]
    refine tendsto_finsetProd _ fun h _ => ?_
    have hc : Continuous fun b : G.BehavioralProfile => b i h :=
      (continuous_apply h).comp (continuous_apply i)
    exact (((StdSimplex.continuous_weights_apply ℝ (s h)).comp hc).tendsto b).comp hβ
  · -- Compare the payoffs in the extensive game.
    have hpay (q : MixedStrategy (G.Strategy i)) (γ : G.BehavioralStrategy i)
        (hq : G.RealizationEquivalent i q γ) : G.toNormalForm.mixedExtension.payoff
          (Function.update (fun i => G.info.mixedOfBehavioral (β k i)) i q) i =
            G.tree.behavioralPayoff (Function.update (β k) i γ) i := by
      rw [GameTree.behavioralPayoff_eq]
      have h : G.behavioralOutcome (Function.update (β k) i γ) = G.mixedOutcome
          (Function.update (fun i => G.info.mixedOfBehavioral (β k i)) i q) := by
        refine G.behavioralOutcome_eq_mixedOutcome fun j => ?_
        by_cases hj : j = i
        · subst hj
          rwa [Function.update_self, Function.update_self]
        · rw [Function.update_of_ne hj, Function.update_of_ne hj]
          exact GameTree.realizationEquivalent_mixedOfBehavioral
            (hrecall j).noAbsentMindedness _
      exact (G.mixedExtension_payoff _ i).trans (congrArg (fun p : StdSimplex ℝ G.Leaf =>
        p.iConvexComb fun z => G.tree.payoff z i) h.symm)
    have hi := hrecall i
    refine (hpay p _ (hi.realizationEquivalent_conditionalBehavioral p)).trans_le
      (le_of_le_of_eq ?_ (hpay _ _ (GameTree.realizationEquivalent_mixedOfBehavioral
        hi.noAbsentMindedness (b i))).symm)
    -- No single move helps against `β k`, so no other strategy helps.
    let := Fintype.ofFinite (G.info.label i)
    have hdiff := GameTree.behavioralPayoff_update_sub (Function.update (β k) i (b i))
      (G.tree.conditionalBehavioral p) G.tree
    rw [Function.update_idem] at hdiff
    rw [← sub_nonpos, hdiff]
    refine Finset.sum_nonpos fun g _ => ?_
    obtain ⟨c, hc⟩ := hi.exists_visitSum_update (hpos k i) (G.tree.conditionalBehavioral p) g
    have hc₀ : 0 ≤ c := by
      have h := hc fun _ => 1
      refine nonneg_of_mul_nonneg_left (h ▸ GameTree.visitSum_nonneg (fun _ => zero_le_one) _)
        (GameTree.visitSum_one_pos (hpos k) hchance (G.occurs i g))
    rw [hc]
    refine mul_nonpos_of_nonneg_of_nonpos hc₀ ?_
    rw [GameTree.visitSum_sub, visitSum_oneShotPayoff hi, sub_nonpos]
    refine (iConvexComb_mono fun a _ => ?_).trans_eq (iConvexComb_const _ _)
    rw [← visitSum_update_single hi]
    exact hopt k i g _

end

end GameTheoryLib.ExtensiveGame
