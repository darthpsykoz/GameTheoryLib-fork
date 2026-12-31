module

public import GameTheoryLib.NormalForm.ContinuousGames

import GameTheoryLib.MathlibExtras.ProbabilityMeasureFixedPoint
import GameTheoryLib.MathlibExtras.ProductMeasure
import GameTheoryLib.MathlibExtras.WeakLowerBound
import GameTheoryLib.NormalForm.DiscontinuousExistence
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Mixed equilibria without continuous payoffs

A game has finitely many players, compact metrizable spaces of actions, and bounded payoffs that do
not need to be continuous. The mixed strategies are probability measures.

* If the game with mixed strategies is better-reply secure, then there is a mixed equilibrium
  (`exists_isNashEquilibrium_measureExtension_of_isMixedBetterReplySecure`).
* To check this, let the sum of the payoffs be continuous. It is enough that a player who wants to
  play `a` has a mixed strategy that is almost as good and does not suffer if the others move a
  little. A small set of exceptions is allowed
  (`HasSafeReplies.exists_isNashEquilibrium_measureExtension`).
-/

namespace GameTheoryLib.StrategicGame

public section

open Filter Function MathlibExtras MeasureTheory Set Topology

variable {N : Type*} [Fintype N] {G : StrategicGame N ℝ}
  [∀ i, MeasurableSpace (G.strategy i)] [∀ i, TopologicalSpace (G.strategy i)]

section Defs

variable [DecidableEq N] [∀ i, OpensMeasurableSpace (G.strategy i)]

variable (G) in
/-- The game with mixed strategies is better-reply secure. Let the mixed profile `μ` be no Nash
equilibrium, and let `v` be a limit of payoff vectors for mixed profiles that go to `μ`. Then some
player `i` has a mixed strategy that gives more than `v i`, for all mixed profiles near `μ`.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011),
Definition 47, for mixed strategies. -/
@[expose]
def IsMixedBetterReplySecure : Prop :=
  ∀ μ : ∀ i, ProbabilityMeasure (G.strategy i), ¬ G.measureExtension.IsNashEquilibrium μ →
    ∀ v, (μ, v) ∈ closure (range fun ρ : ∀ i, ProbabilityMeasure (G.strategy i) =>
        ((ρ, G.measureExtension.payoff ρ) :
          (∀ i, ProbabilityMeasure (G.strategy i)) × (N → ℝ))) →
      ∃ i, ∃ ν : ProbabilityMeasure (G.strategy i), ∃ α, v i < α ∧
        ∀ᶠ ρ : ∀ i, ProbabilityMeasure (G.strategy i) in 𝓝 μ,
          α ≤ G.measureExtension.payoff (update ρ i ν) i

end Defs

variable [∀ i, CompactSpace (G.strategy i)] [∀ i, TopologicalSpace.MetrizableSpace (G.strategy i)]
  [∀ i, BorelSpace (G.strategy i)]

/-! ### Mixed strategies as points of a vector space -/

/-- Describe each mixed strategy by its integrals. -/
private noncomputable def embed (μ : ∀ i, ProbabilityMeasure (G.strategy i)) (i : N) :
    C(G.strategy i, ℝ) → ℝ :=
  integrals (μ i)

omit [Fintype N] in
private theorem isInducing_embed : IsInducing (embed (G := G)) :=
  .piMap fun _ => isClosedEmbedding_integrals.isInducing

omit [Fintype N] [∀ i, CompactSpace (G.strategy i)] in
private theorem injective_embed : Injective (embed (G := G)) :=
  .piMap fun _ => injective_integrals

variable [∀ i, Nonempty (G.strategy i)]

omit [Fintype N] [∀ i, CompactSpace (G.strategy i)]
  [∀ i, TopologicalSpace.MetrizableSpace (G.strategy i)] [∀ i, BorelSpace (G.strategy i)]
  [∀ i, TopologicalSpace (G.strategy i)] in
private theorem nonempty_mixed (i : N) : Nonempty (ProbabilityMeasure (G.strategy i)) :=
  ⟨⟨.dirac (Classical.arbitrary _), inferInstance⟩⟩

variable (G) in
/-- The game with mixed strategies as a game with action sets in vector spaces. -/
private noncomputable def linear : ConstrainedGame N (fun i => C(G.strategy i, ℝ) → ℝ) ℝ where
  actions _ := range integrals
  payoff x := G.measureExtension.payoff fun i =>
    @invFun (ProbabilityMeasure (G.strategy i)) _ (nonempty_mixed i) integrals (x i)

omit [∀ i, CompactSpace (G.strategy i)] in
private theorem linear_payoff (μ : ∀ i, ProbabilityMeasure (G.strategy i)) :
    (linear G).payoff (embed μ) = G.measureExtension.payoff μ := by
  refine congrArg G.measureExtension.payoff (funext fun i => ?_)
  have := nonempty_mixed (G := G) i
  exact leftInverse_invFun injective_integrals (μ i)

omit [∀ i, CompactSpace (G.strategy i)]
  [∀ i, TopologicalSpace.MetrizableSpace (G.strategy i)] [∀ i, BorelSpace (G.strategy i)] in
private theorem pi_actions : univ.pi (linear G).actions = range (embed (G := G)) :=
  (range_piMap _).symm

private theorem nhdsWithin_embed (μ : ∀ i, ProbabilityMeasure (G.strategy i)) :
    𝓝[univ.pi (linear G).actions] (embed μ) = map embed (𝓝 μ) := by
  rw [pi_actions, isInducing_embed.map_nhds_eq]

variable [DecidableEq N]

omit [Fintype N] [∀ i, CompactSpace (G.strategy i)]
  [∀ i, TopologicalSpace.MetrizableSpace (G.strategy i)] [∀ i, BorelSpace (G.strategy i)]
  [∀ i, Nonempty (G.strategy i)] in
private theorem update_embed (μ : ∀ i, ProbabilityMeasure (G.strategy i)) (i : N)
    (ν : ProbabilityMeasure (G.strategy i)) :
    update (embed μ) i (integrals ν) = embed (update μ i ν) := by
  funext j
  exact (apply_update (fun j (ρ : ProbabilityMeasure (G.strategy j)) => integrals ρ) μ i ν j).symm

omit [∀ i, CompactSpace (G.strategy i)] in
private theorem linear_ownPayoff (μ : ∀ i, ProbabilityMeasure (G.strategy i)) (i : N)
    (ν : ProbabilityMeasure (G.strategy i)) :
    (linear G).ownPayoff (embed μ) i (integrals ν) =
      G.measureExtension.payoff (update μ i ν) i := by
  rw [ConstrainedGame.ownPayoff, update_embed, linear_payoff]
  rfl

omit [∀ i, TopologicalSpace (G.strategy i)] [∀ i, CompactSpace (G.strategy i)]
  [∀ i, TopologicalSpace.MetrizableSpace (G.strategy i)] [∀ i, BorelSpace (G.strategy i)]
  [∀ i, Nonempty (G.strategy i)] [DecidableEq N] in
private theorem integrable_payoff (hm : ∀ i, Measurable fun a => G.payoff a i) {M : ℝ}
    (hb : ∀ a i, |G.payoff a i| ≤ M) (ρ : ∀ i, ProbabilityMeasure (G.strategy i)) (i : N) :
    Integrable (fun a => G.payoff a i) (ProbabilityMeasure.pi ρ : Measure (∀ i, G.strategy i)) :=
  .of_bound (hm i).aestronglyMeasurable M (.of_forall fun a => hb a i)

/-- The expected payoff is linear in the own mixed strategy. -/
private theorem concaveOn_linear (hm : ∀ i, Measurable fun a => G.payoff a i) {M : ℝ}
    (hb : ∀ a i, |G.payoff a i| ≤ M) (μ : ∀ i, ProbabilityMeasure (G.strategy i)) (i : N) :
    ConcaveOn ℝ ((linear G).actions i) ((linear G).ownPayoff (embed μ) i) := by
  refine ⟨convex_range_integrals, ?_⟩
  rintro _ ⟨ν₁, rfl⟩ _ ⟨ν₂, rfl⟩ a b ha hb' hab
  have hprob : IsProbabilityMeasure (ENNReal.ofReal a • (ν₁ : Measure (G.strategy i)) +
      ENNReal.ofReal b • (ν₂ : Measure (G.strategy i))) := by
    refine ⟨?_⟩
    simp [← ENNReal.ofReal_add ha hb', hab]
  let ρ : ProbabilityMeasure (G.strategy i) := ⟨_, hprob⟩
  have hint (ν : ProbabilityMeasure (G.strategy i)) := integrable_payoff hm hb (update μ i ν) i
  let φ (c : G.strategy i) : ℝ :=
    ∫ y, G.payoff (deviate y i c) i ∂(ProbabilityMeasure.pi μ : Measure (∀ i, G.strategy i))
  have hφ (ν : ProbabilityMeasure (G.strategy i)) : G.measureExtension.payoff (update μ i ν) i =
      ∫ c, φ c ∂(ν : Measure (G.strategy i)) := measureExtension_payoff_deviate (hint ν)
  have hφm : Measurable φ :=
    (((hm i).comp (measurable_update_prod i)).stronglyMeasurable.integral_prod_right').measurable
  have hφb (c : G.strategy i) : |φ c| ≤ M := by
    simpa [φ] using norm_integral_le_of_norm_le_const
      (μ := (ProbabilityMeasure.pi μ : Measure (∀ i, G.strategy i))) (C := M)
      (f := fun y => G.payoff (deviate y i c) i) (.of_forall fun y => hb (deviate y i c) i)
  have hφi (ν : ProbabilityMeasure (G.strategy i)) (c : ℝ) :
      Integrable φ (ENNReal.ofReal c • (ν : Measure (G.strategy i))) :=
    (Integrable.of_bound hφm.aestronglyMeasurable M (.of_forall hφb)).smul_measure
      ENNReal.ofReal_ne_top
  rw [← integrals_mixture (ρ := ρ) ha hb' rfl, linear_ownPayoff, linear_ownPayoff,
    linear_ownPayoff, hφ, hφ, hφ]
  change _ ≤ ∫ c, φ c ∂(ENNReal.ofReal a • (ν₁ : Measure (G.strategy i)) +
      ENNReal.ofReal b • (ν₂ : Measure (G.strategy i)))
  rw [integral_add_measure (hφi ν₁ a) (hφi ν₂ b), integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb']

private theorem exists_of_linear (hm : ∀ i, Measurable fun a => G.payoff a i) {M : ℝ}
    (hb : ∀ a i, |G.payoff a i| ≤ M) (hG : (linear G).IsBetterReplySecure) :
    ∃ μ, G.measureExtension.IsNashEquilibrium μ := by
  obtain ⟨σ, hσ⟩ := ConstrainedGame.exists_isNashEquilibrium_of_isBetterReplySecure
    (G := linear G) (fun i => (nonempty_mixed (G := G) i).elim fun ν => ⟨_, ν, rfl⟩)
    (fun i => isCompact_range continuous_integrals)
    ⟨M, by
      rw [pi_actions]
      rintro _ ⟨μ, rfl⟩ i
      rw [linear_payoff]
      simpa [measureExtension] using norm_integral_le_of_norm_le_const
        (μ := (ProbabilityMeasure.pi μ : Measure (∀ i, G.strategy i))) (C := M)
        (f := fun y => G.payoff y i) (.of_forall fun y => hb y i)⟩
    (by
      rw [pi_actions]
      rintro _ ⟨μ, rfl⟩ i
      exact (concaveOn_linear hm hb μ i).quasiconcaveOn) hG
  choose μ hμ using fun i => (σ i).2
  obtain rfl : σ = fun i => ⟨integrals (μ i), μ i, rfl⟩ :=
    funext fun i => Subtype.ext (hμ i).symm
  refine ⟨μ, fun i ν => ?_⟩
  have h := hσ i ⟨integrals ν, ν, rfl⟩
  have hdev : (fun j => (deviate (G := (linear G).toStrategicGame)
      (fun i => ⟨integrals (μ i), μ i, rfl⟩) i ⟨integrals ν, ν, rfl⟩ j).val) =
        update (embed μ) i (integrals ν) := by
    ext1 j
    exact apply_update (fun j (y : (linear G).actions j) => y.val) _ i _ j
  change (linear G).payoff (fun j => (deviate (G := (linear G).toStrategicGame)
      (fun i => ⟨integrals (μ i), μ i, rfl⟩) i ⟨integrals ν, ν, rfl⟩ j).val) i ≤
    (linear G).payoff (embed μ) i at h
  rw [hdev] at h
  exact ((linear_ownPayoff μ i ν).symm.trans_le h).trans_eq (congrFun (linear_payoff μ) i)

/-- **Mixed equilibria without continuous payoffs.** Let there be finitely many players with
nonempty compact metrizable spaces of actions, and let the payoffs be measurable and bounded. If the
game with mixed strategies is better-reply secure, then there is a Nash equilibrium in mixed
strategies.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), Theorem 66,
which does not mention that the payoffs are measurable and bounded. -/
theorem exists_isNashEquilibrium_measureExtension_of_isMixedBetterReplySecure
    (hm : ∀ i, Measurable fun a => G.payoff a i) {M : ℝ} (hb : ∀ a i, |G.payoff a i| ≤ M)
    (hG : G.IsMixedBetterReplySecure) : ∃ μ, G.measureExtension.IsNashEquilibrium μ := by
  refine exists_of_linear hm hb ?_
  rw [ConstrainedGame.IsBetterReplySecure, pi_actions]
  rintro _ ⟨μ, rfl⟩ ⟨i, _, ⟨ν, rfl⟩, hlt⟩ v hv
  rw [linear_ownPayoff, linear_payoff] at hlt
  have hv' : (μ, v) ∈ closure (range fun ρ : ∀ i, ProbabilityMeasure (G.strategy i) =>
      ((ρ, G.measureExtension.payoff ρ) :
        (∀ i, ProbabilityMeasure (G.strategy i)) × (N → ℝ))) := by
    have hind : IsInducing (Prod.map (embed (G := G)) (id : (N → ℝ) → N → ℝ)) :=
      isInducing_embed.prodMap .id
    rw [hind.closure_eq_preimage_closure_image, mem_preimage, ← range_comp]
    rw [← range_comp] at hv
    convert! hv using 4
    exact funext fun ρ => Prod.ext rfl (linear_payoff ρ).symm
  obtain ⟨j, ρ, α, hα, h⟩ := hG μ (fun h => not_lt.2 (h i ν) hlt) v hv'
  refine ⟨j, integrals ρ, ⟨ρ, rfl⟩, α, hα, ?_⟩
  rw [ConstrainedGame.Secures, nhdsWithin_embed, eventually_map]
  simpa only [linear_ownPayoff] using h

variable (G) in
/-- Each player `i` has safe replies. Let the others use the mixed strategies `μ`. For each action
`a` and each `ε > 0`, some mixed strategy `ν` gives at least the payoff of `a` minus `ε`, also after
all small changes of the actions of the others. The probability of the exceptions is at most `ε`. -/
@[expose]
def HasSafeReplies : Prop :=
  ∀ (μ : ∀ i, ProbabilityMeasure (G.strategy i)) (i : N) (a : G.strategy i), ∀ ε > 0,
    ∃ ν : ProbabilityMeasure (G.strategy i),
      (ProbabilityMeasure.pi μ : Measure (∀ i, G.strategy i)).real {x : ∀ i, G.strategy i |
        ¬ ∀ᶠ y in 𝓝 x, G.payoff (deviate x i a) i - ε ≤
          ∫ b, G.payoff (deviate y i b) i ∂(ν : Measure (G.strategy i))} ≤ ε

/-- Let the sum of all payoffs be continuous, and let each player have safe replies. Let the payoffs
be measurable and bounded. Then there is a Nash equilibrium in mixed strategies. -/
theorem HasSafeReplies.exists_isNashEquilibrium_measureExtension (hG : G.HasSafeReplies)
    (hm : ∀ i, Measurable fun a => G.payoff a i) {M : ℝ} (hb : ∀ a i, |G.payoff a i| ≤ M)
    (hsum : Continuous fun x : ∀ i, G.strategy i => ∑ i, G.payoff x i) :
    ∃ μ, G.measureExtension.IsNashEquilibrium μ := by
  refine exists_of_linear hm hb (ConstrainedGame.IsPayoffSecure.isBetterReplySecure ?_ ?_)
  · rw [ConstrainedGame.IsPayoffSecure, pi_actions]
    rintro _ ⟨μ, rfl⟩ i ε hε
    have hM : 0 ≤ M := by
      obtain ⟨x⟩ : Nonempty (∀ i, G.strategy i) := inferInstance
      exact (abs_nonneg _).trans (hb x i)
    -- Some pure action is at least as good as the own mixed strategy.
    let φ (c : G.strategy i) : ℝ :=
      ∫ y, G.payoff (deviate y i c) i ∂(ProbabilityMeasure.pi μ : Measure (∀ i, G.strategy i))
    have hint (ρ : ∀ i, ProbabilityMeasure (G.strategy i)) := integrable_payoff hm hb ρ i
    have hμ : G.measureExtension.payoff μ i = ∫ c, φ c ∂(μ i : Measure (G.strategy i)) := by
      have := measureExtension_payoff_deviate (G := G) (hint (update μ i (μ i)))
      rwa [show deviate (G := G.measureExtension) μ i (μ i) = μ from update_eq_self i μ] at this
    have hφm : Measurable φ :=
      (((hm i).comp
        (measurable_update_prod i)).stronglyMeasurable.integral_prod_right').measurable
    have hφb (c : G.strategy i) : |φ c| ≤ M := by
      simpa [φ] using norm_integral_le_of_norm_le_const
        (μ := (ProbabilityMeasure.pi μ : Measure (∀ i, G.strategy i))) (C := M)
        (f := fun y => G.payoff (deviate y i c) i) (.of_forall fun y => hb (deviate y i c) i)
    obtain ⟨a, ha⟩ := exists_integral_le (μ := (μ i : Measure (G.strategy i)))
      (Integrable.of_bound hφm.aestronglyMeasurable M (.of_forall hφb))
    -- Take a safe reply for this action.
    set δ := min (ε / 4) (ε / (8 * (M + ε))) with hδ
    have hδ₀ : 0 < δ := by positivity
    have hδ₁ : δ ≤ ε / 4 := min_le_left _ _
    have hδ₂ : 2 * (M + ε) * δ ≤ ε / 4 := by
      have : δ ≤ ε / (8 * (M + ε)) := min_le_right _ _
      rw [le_div_iff₀ (by positivity)] at this
      linarith
    obtain ⟨ν, hν⟩ := hG μ i a δ hδ₀
    refine ⟨integrals ν, ⟨ν, rfl⟩, ?_⟩
    rw [ConstrainedGame.Secures, nhdsWithin_embed, eventually_map]
    simp only [linear_ownPayoff, linear_payoff]
    have hdev (c : G.strategy i) : Measurable fun x : ∀ i, G.strategy i => deviate x i c :=
      (measurable_update_prod i).comp (measurable_const.prodMk measurable_id)
    let g (y : ∀ i, G.strategy i) : ℝ :=
      ∫ b, G.payoff (deviate y i b) i ∂(ν : Measure (G.strategy i))
    have hgm : Measurable g :=
      (((hm i).comp
        (measurable_update_prod i)).stronglyMeasurable.integral_prod_left').measurable
    have hgb (y : ∀ i, G.strategy i) : |g y| ≤ M := by
      simpa [g] using norm_integral_le_of_norm_le_const (μ := (ν : Measure (G.strategy i))) (C := M)
        (f := fun b => G.payoff (deviate y i b) i) (.of_forall fun b => hb (deviate y i b) i)
    have key := (ProbabilityMeasure.continuous_pi (α := G.strategy)).continuousAt.eventually
      (eventually_le_integral_of_measure_le (M := M + ε)
        (((hm i).comp (hdev a)).sub_const δ) hgm (fun x => by
          have := abs_le.1 (hb (deviate x i a) i)
          rw [abs_le]
          constructor <;> simp only [comp_apply] <;> linarith)
        (fun x => (hgb x).trans (by linarith)) (ProbabilityMeasure.pi μ) hν (half_pos hε))
    filter_upwards [key] with ρ hρ
    have h₁ : G.measureExtension.payoff (update ρ i ν) i =
        ∫ y, g y ∂(ProbabilityMeasure.pi ρ : Measure (∀ i, G.strategy i)) := by
      refine (measureExtension_payoff_deviate (G := G) (hint (update ρ i ν))).trans ?_
      refine integral_integral_swap (.of_bound ((hm i).comp
        (measurable_update_prod i)).aestronglyMeasurable M (.of_forall fun p => ?_))
      exact hb _ i
    have h₂ : ∫ x, (((fun a => G.payoff a i) ∘ fun x => deviate x i a) x - δ)
        ∂(ProbabilityMeasure.pi μ : Measure (∀ i, G.strategy i)) = φ a - δ := by
      rw [integral_sub (.of_bound ((hm i).comp (hdev a)).aestronglyMeasurable M
        (.of_forall fun x => hb _ i)) (integrable_const _)]
      simp [φ]
    rw [h₁]
    rw [h₂] at hρ
    linarith [hμ.trans_le ha]
  · rw [pi_actions]
    rintro _ ⟨μ, rfl⟩
    rw [ContinuousWithinAt, ← pi_actions, nhdsWithin_embed, tendsto_map'_iff]
    have hcont : Continuous fun ρ : ∀ i, ProbabilityMeasure (G.strategy i) =>
        ∑ i, G.measureExtension.payoff ρ i := by
      have h (ρ : ∀ i, ProbabilityMeasure (G.strategy i)) :
          ∑ i, G.measureExtension.payoff ρ i = ∫ x, ∑ i, G.payoff x i
            ∂(ProbabilityMeasure.pi ρ : Measure (∀ i, G.strategy i)) :=
        (integral_finsetSum _ fun i _ => integrable_payoff hm hb ρ i).symm
      simp only [h]
      exact (continuous_integral_continuousMap.comp
        (Continuous.prodMk_right ⟨_, hsum⟩)).comp ProbabilityMeasure.continuous_pi
    refine (hcont.tendsto μ).congr' (.of_forall fun ρ => ?_) |>.trans (le_of_eq ?_)
    · simp only [comp_apply, linear_payoff]
    · simp only [linear_payoff]

end

end GameTheoryLib.StrategicGame
