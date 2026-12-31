module

public import GameTheoryLib.MathlibExtras.AbsorbingChain
public import GameTheoryLib.NormalForm.Potential.BestResponse

/-!
# Weakly acyclic games

In a weakly acyclic game, some path of improvements leads from every profile to a pure Nash
equilibrium. In each step, one player switches to a better action. Other paths can still go round in
circles. All games with a potential are weakly acyclic.

If the steps are random and each improvement has a positive probability, then the play ends in a
Nash equilibrium with probability one, from every start. This holds for no other finite games. If
players only switch to best replies, then the path to the equilibrium also has to consist of best
replies. This is a stronger condition, see `GameTheoryLib.Examples.NormalForm.SecondBest`.
-/

open Filter MeasureTheory

namespace GameTheoryLib.StrategicGame

public section

open MathlibExtras

variable {N U V : Type*} [DecidableEq N] {G : StrategicGame N U}

/-- A game is **weakly acyclic** if a path of improvements by single players leads from every
profile to a pure Nash equilibrium.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011),
Definition 141. -/
@[expose]
def IsWeaklyAcyclic [Preorder U] (G : StrategicGame N U) : Prop :=
  ∀ σ, ∃ τ, G.IsNashEquilibrium τ ∧ Relation.ReflTransGen G.Improves σ τ

/-- A game is **weakly acyclic under best replies** if a path leads from every profile to a pure
Nash equilibrium, on which single players switch to best replies. -/
@[expose]
def IsWeaklyAcyclicUnderBestReplies [Preorder U] (G : StrategicGame N U) : Prop :=
  ∀ σ, ∃ τ, G.IsNashEquilibrium τ ∧ Relation.ReflTransGen G.BestResponds σ τ

variable [LinearOrder U]

/-- A player who switches to a best reply improves. -/
theorem BestResponds.improves {σ τ : G.Profile} (h : G.BestResponds σ τ) : G.Improves σ τ := by
  obtain ⟨i, a, rfl, ha, hσ⟩ := h
  refine ⟨i, a, rfl, lt_of_not_ge fun hle => hσ fun b => (ha b).trans ?_⟩
  rwa [deviate_eq_self]

theorem IsWeaklyAcyclicUnderBestReplies.isWeaklyAcyclic (h : G.IsWeaklyAcyclicUnderBestReplies) :
    G.IsWeaklyAcyclic := fun σ =>
  let ⟨τ, hτ, hστ⟩ := h σ
  ⟨τ, hτ, Relation.ReflTransGen.mono (fun _ _ h => BestResponds.improves h) _ _ hστ⟩

/-- A weakly acyclic game has a pure Nash equilibrium.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), §5.2.2. -/
theorem IsWeaklyAcyclic.exists_isNashEquilibrium [Nonempty G.Profile] (h : G.IsWeaklyAcyclic) :
    ∃ σ, G.IsNashEquilibrium σ :=
  let ⟨τ, hτ, _⟩ := h (Classical.arbitrary _)
  ⟨τ, hτ⟩

/-- If every player has finitely many actions, then the Nash equilibria are the profiles at which
nobody can switch to a better reply that is a best reply. -/
theorem isNashEquilibrium_iff_no_bestResponse [∀ i, Finite (G.strategy i)] {σ : G.Profile} :
    G.IsNashEquilibrium σ ↔ ∀ τ, ¬ G.BestResponds σ τ := by
  refine ⟨fun h τ hτ => isNashEquilibrium_iff_no_improvement.1 h ⟨τ, hτ.improves⟩, fun h => ?_⟩
  rw [isNashEquilibrium_iff_isBestResponse]
  intro i
  by_contra hi
  have : Nonempty (G.strategy i) := ⟨σ i⟩
  obtain ⟨a, ha⟩ := Finite.exists_max fun a => G.payoff (deviate σ i a) i
  exact h _ ⟨i, a, rfl, ha, hi⟩

/-- If paths of best replies always stop, then the game is weakly acyclic under best replies. -/
theorem IsWeaklyAcyclicUnderBestReplies.of_no_infinite_path [∀ i, Finite (G.strategy i)]
    (h : ¬ ∃ p : ℕ → G.Profile, ∀ n, G.BestResponds (p n) (p (n + 1))) :
    G.IsWeaklyAcyclicUnderBestReplies := by
  intro σ
  by_contra! hσ
  -- Otherwise each profile on a path from `σ` has a next one.
  let A := {τ // Relation.ReflTransGen G.BestResponds σ τ}
  have hnext (τ : A) : ∃ τ' : A, G.BestResponds τ τ' := by
    have := mt isNashEquilibrium_iff_no_bestResponse.2 fun h => hσ τ h τ.2
    push Not at this
    obtain ⟨τ', hτ'⟩ := this
    exact ⟨⟨τ', τ.2.tail hτ'⟩, hτ'⟩
  choose next hn using hnext
  refine h ⟨fun n => (next^[n] ⟨σ, .refl⟩).1, fun n => ?_⟩
  have := hn (next^[n] ⟨σ, .refl⟩)
  rwa [← Function.iterate_succ_apply' next n] at this

/-- A finite game with a generalized ordinal potential is weakly acyclic, also under best replies.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), §5.2.2, for
potential games. -/
theorem IsGeneralizedOrdinalPotential.isWeaklyAcyclicUnderBestReplies [Preorder V]
    [Finite G.Profile] [∀ i, Finite (G.strategy i)] {Φ : G.Profile → V}
    (hΦ : G.IsGeneralizedOrdinalPotential Φ) : G.IsWeaklyAcyclicUnderBestReplies :=
  .of_no_infinite_path fun ⟨p, hp⟩ =>
    hΦ.no_infinite_improvement_path ⟨p, fun n => (hp n).improves⟩

/-- A finite game with a best-response potential is weakly acyclic under best replies. -/
theorem IsBestResponsePotential.isWeaklyAcyclicUnderBestReplies [LinearOrder V]
    [Finite G.Profile] [∀ i, Finite (G.strategy i)] {Φ : G.Profile → V}
    (hΦ : G.IsBestResponsePotential Φ) : G.IsWeaklyAcyclicUnderBestReplies :=
  .of_no_infinite_path hΦ.no_infinite_best_response_path

section Random

variable [MeasurableSpace G.Profile] [MeasurableSingletonClass G.Profile] [Finite G.Profile]
  {P : G.Profile → Convexity.StdSimplex ℝ G.Profile}

/-- **Random improvements end in a Nash equilibrium.** In each step, somebody improves or nothing
happens, and each improvement has a positive probability. The play ends in a pure Nash equilibrium
with probability one from every start if and only if the game is weakly acyclic. -/
theorem isWeaklyAcyclic_iff_ae_eventually (hP : IsRandomWalkAlong G.Improves P) :
    G.IsWeaklyAcyclic ↔ ∀ σ, ∀ᵐ x ∂chainLaw P σ, ∃ τ, G.IsNashEquilibrium τ ∧
      ∀ᶠ n in atTop, chainState σ n x = τ := by
  have h (τ : G.Profile) : G.IsNashEquilibrium τ ↔ ∀ ρ, ¬ G.Improves τ ρ := by
    rw [isNashEquilibrium_iff_no_improvement, not_exists]
  simp only [IsWeaklyAcyclic, h]
  exact (forall_ae_eventually_sink_iff hP).symm

/-- **Random best replies end in a Nash equilibrium.** In each step, somebody switches to a best
reply or nothing happens, and each such switch has a positive probability. The play ends in a pure
Nash equilibrium with probability one from every start if and only if the game is weakly acyclic
under best replies.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), Theorem 142.
There, the game only has to be weakly acyclic, which is not enough, see
`plans/LT11-errata.md`. -/
theorem isWeaklyAcyclicUnderBestReplies_iff_ae_eventually [∀ i, Finite (G.strategy i)]
    (hP : IsRandomWalkAlong G.BestResponds P) :
    G.IsWeaklyAcyclicUnderBestReplies ↔ ∀ σ, ∀ᵐ x ∂chainLaw P σ, ∃ τ, G.IsNashEquilibrium τ ∧
      ∀ᶠ n in atTop, chainState σ n x = τ := by
  simp only [IsWeaklyAcyclicUnderBestReplies, isNashEquilibrium_iff_no_bestResponse]
  exact (forall_ae_eventually_sink_iff hP).symm

end Random

end

end GameTheoryLib.StrategicGame
