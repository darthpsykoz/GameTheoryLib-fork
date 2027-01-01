import GameTheoryLib.ExtensiveForm
import GameTheoryLib.Examples.ExtensiveForm

open GameTheoryLib GameTheoryLib.MathlibExtras GameTheoryLib.Examples

-- Keep sections sorted alphabetically by topic.

section Centipede

open GameTheoryLib.Examples

example : Centipede.game.toNormalForm.IsNashEquilibrium (Centipede.profile .stop .stop .pass) :=
  Centipede.stop_stop_pass_nash

example : ¬Centipede.game.IsSubgamePerfect (Centipede.profile .stop .stop .pass) :=
  Centipede.stop_stop_pass_not_isSubgamePerfect

example : Centipede.game.tree.backwardInduction = Centipede.profile .stop .stop .stop :=
  (Centipede.isSubgamePerfect_iff _).mp Centipede.perfectInformation.isSubgamePerfect

example (i : TwoPlayer) :
    Centipede.game.toNormalForm.payoff (Centipede.profile .stop .stop .stop) i <
    Centipede.game.toNormalForm.payoff (Centipede.profile .pass .pass .pass) i :=
  Centipede.all_pass_strictly_better i

end Centipede

section EndlessPlay

open GameTheoryLib.Examples.EndlessPlay

-- Without the assumption that every play ends, both sides can lack a forced win.
example : ¬ game.CanWin .white (.white, false) ∧ ¬ game.CanWin .black (.white, false) :=
  ⟨not_canWin _ _, not_canWin _ _⟩

end EndlessPlay

section Entry

open GameTheoryLib.Examples.EntryDeterrence

example (s : EntryDeterrence.game.Profile) :
    ∃ e r, EntryDeterrence.profile e r = s :=
  ⟨_, _, profile_eta s⟩

-- The two off-path replies give exactly the same history but different incentives to enter.
example : EntryDeterrence.game.outcome (EntryDeterrence.profile .out .fight) =
    EntryDeterrence.game.outcome (EntryDeterrence.profile .out .accommodate) :=
  outcome_out _ _

example : ¬ EntryDeterrence.game.toNormalForm.IsNashEquilibrium
    (EntryDeterrence.profile .out .accommodate) := by
  rw [EntryDeterrence.isNashEquilibrium_iff]
  simp

example : EntryDeterrence.game.toNormalForm.IsNashEquilibrium
    (EntryDeterrence.profile .enter .accommodate) :=
  (EntryDeterrence.isNashEquilibrium_iff _ _).mpr (.inl ⟨rfl, rfl⟩)

example : EntryDeterrence.game.IsNashEquilibrium (EntryDeterrence.profile .out .fight) :=
  (EntryDeterrence.game.isNashEquilibrium_iff _).mpr
    ((EntryDeterrence.isNashEquilibrium_iff _ _).mpr (.inr ⟨rfl, rfl⟩))

example : ¬ EntryDeterrence.game.toNormalForm.IsNashEquilibrium
    (EntryDeterrence.profile .enter .fight) := by
  rw [EntryDeterrence.isNashEquilibrium_iff]
  simp

example : EntryDeterrence.game.toNormalForm.payoff (EntryDeterrence.profile .out .fight) .col =
    EntryDeterrence.game.toNormalForm.payoff (EntryDeterrence.profile .out .accommodate) .col := by
  rw [normalForm_payoff, normalForm_payoff]
  rfl

example : afterEntry.expectedPayoff (EntryDeterrence.profile .out .fight) .col <
    afterEntry.expectedPayoff (EntryDeterrence.profile .out .accommodate) .col :=
  accommodate_strictly_better

example : EntryDeterrence.entryPath.IsProperSubgame :=
  EntryDeterrence.perfectInformation.isSubgame EntryDeterrence.entryPath

example : ¬EntryDeterrence.game.IsSubgamePerfect (EntryDeterrence.profile .out .fight) :=
  EntryDeterrence.not_isSubgamePerfect_out_fight

example : EntryDeterrence.game.IsSubgamePerfect (EntryDeterrence.profile .enter .accommodate) :=
  (EntryDeterrence.isSubgamePerfect_iff _).mpr rfl

example (i : TwoPlayer) : EntryDeterrence.game.PerfectRecall i :=
  EntryDeterrence.perfectInformation.perfectRecall i

end Entry

section Forgetful

open GameTheoryLib.Examples.ImperfectRecall

-- Forgetting the first choice breaks perfect recall without any repeated visit.
example : ¬ ImperfectRecall.game.PerfectRecall () ∧ ImperfectRecall.game.NoAbsentMindedness () :=
  ⟨not_perfectRecall, noAbsentMindedness⟩

-- Product laws still reproduce every behavioral strategy.
example (β : ImperfectRecall.game.BehavioralProfile) :
    ImperfectRecall.game.mixedOutcome (fun i => ImperfectRecall.info.mixedOfBehavioral (β i)) =
      ImperfectRecall.game.behavioralOutcome β :=
  ImperfectRecall.game.mixedOutcome_mixedOfBehavioral (fun _ => noAbsentMindedness) β

-- The correlated lottery never mismatches, which no local randomization achieves
-- together with both matching histories.
example : (ImperfectRecall.game.mixedOutcome fun _ => matching).weights (leaf false true) = 0 ∧
    (ImperfectRecall.game.mixedOutcome fun _ => matching).weights (leaf true true) = 1 / 2 := by
  rw [ImperfectRecall.mixedOutcome_weights, ImperfectRecall.mixedOutcome_weights]
  simp

example (β : ImperfectRecall.game.BehavioralProfile) :
    ImperfectRecall.game.behavioralOutcome β ≠ ImperfectRecall.game.mixedOutcome fun _ => matching :=
  behavioralOutcome_ne_mixedOutcome β

example : ¬ ∃ β, ImperfectRecall.game.RealizationEquivalent () matching β :=
  not_exists_realizationEquivalent

end Forgetful

section HiddenScale

open ExtensiveGame

-- The threat is subgame perfect, but no beliefs justify it.
example : HiddenEntry.game.IsSubgamePerfect HiddenEntry.deterrence ∧
    ∀ (b : HiddenEntry.game.BehavioralProfile) (μ : HiddenEntry.game.BeliefSystem),
      IsSequentialEquilibrium b μ → HiddenEntry.threat b = 0 :=
  ⟨HiddenEntry.isSubgamePerfect_deterrence, fun _ _ h => HiddenEntry.threat_eq_zero h⟩

end HiddenScale

section UnpressedButtons

open ExtensiveGame

-- Not pressing is part of a sequential equilibrium, but not of a perfect one.
example : (∃ μ : TwoButtons.game.BeliefSystem, IsSequentialEquilibrium
      (fun i => TwoButtons.game.info.toBehavioral (TwoButtons.both false i)) μ) ∧
    ∀ σ : TwoButtons.game.agentForm.mixedExtension.Profile, TwoButtons.game.ofAgentForm σ =
      (fun i => TwoButtons.game.info.toBehavioral (TwoButtons.both false i)) →
        ¬TwoButtons.game.agentForm.IsPerfectEquilibrium σ :=
  ⟨TwoButtons.exists_isSequentialEquilibrium_both false,
    fun _ => TwoButtons.not_isPerfectEquilibrium⟩

end UnpressedButtons

section UnwelcomeInformation

open ExtensiveGame UnwelcomeInformation

-- In every equilibrium, the seeker gets less after the new information.
example {μ : game.MixedProfile} {μ' : informed.game.MixedProfile}
    (h : game.IsMixedNashEquilibrium μ) (h' : informed.game.IsMixedNashEquilibrium μ') :
    informed.game.toNormalForm.expectedPayoff μ' .row < game.toNormalForm.expectedPayoff μ .row := by
  rw [expectedPayoff_eq_five h, expectedPayoff_informed_eq_one h']
  norm_num

-- But the seeker can still guarantee at least as much as before.
example : game.toNormalForm.mixedMaxmin .row ≤ informed.game.toNormalForm.mixedMaxmin .row :=
  onlyFor_informed.mixedMaxmin_le

end UnwelcomeInformation

section TwoMothers

open GameTheoryLib.Examples.TwoMothers

-- If the child is worth 3 to the mother and 1 to the other woman, then the price 2 works.
example : ∃ p : (solomonRules 2 1).Plan,
    (solomonRules 2 1).IsSubgamePerfect (moneyValue 3 1 1) p ∧
      (solomonRules 2 1).outcome p = (1, 0) :=
  SequentialRules.isResult_iff.1 ((implements_solomonRules (h := 3) (l := 1) (p := 2) (e := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) 1 _).1 rfl)

end TwoMothers

section ChannelVeto

open GameTheoryLib.Examples.ChannelVeto

-- User 3 values channel 0 least. No strong equilibrium leads to it, also if user 3 is the last one.
example (p : (vetoRules [2, 0, 1, 3] (Finset.univ : Finset (Fin 5)) (by decide)).Plan)
    (hp : SequentialRules.IsStrongEquilibrium value _ p) : SequentialRules.outcome _ p ≠ 0 :=
  fun h => absurd ((exists_isStrongEquilibrium_iff (by decide) _ 0).1 ⟨p, hp, h⟩) (by decide)

end ChannelVeto

section MountainPath

open GameTheoryLib.Examples.MountainPath GameTheoryLib.ExtensiveGame

-- Walking is part of a sequential equilibrium, because it is quasi-perfect.
example : ∃ μ, IsSequentialEquilibrium walk μ :=
  isQuasiPerfect_walk.exists_isSequentialEquilibrium fun a => by
    cases (a : Bool)
    · trivial
    · exact fun _ => trivial

end MountainPath

section PowerHierarchy

open GameTheoryLib.Examples.PowerControl
open scoped NNReal

-- Two users have an equilibrium with an order, and all equilibria lead to the powers 2 and 3.
example : ∃ p : Fin 2 → ℝ≥0, (p 0 : ℝ) = 2 ∧ (p 1 : ℝ) = 3 := by
  obtain ⟨σ, hσ, hE⟩ := exists_isOrderedEquilibrium (h := fun _ => 1) (s := 1) (R := fun _ => 1)
    isPlan_two (fun _ => one_pos) one_pos fun _ => one_pos
  obtain ⟨p, hp, -⟩ := hσ.existsUnique_play
  exact ⟨p, two_users hσ hE hp⟩

end PowerHierarchy

section TakeAway

open GameTheoryLib.Examples.TakeAway

-- With 21 stones, the side that starts wins. With 20 stones, it loses.
example : game.CanWin .white (21, .white) := (canWin_iff 21 .white).mpr (by decide)
example : game.CanWin .black (20, .white) := (canWin_other_iff 20 .white).mpr (by decide)

end TakeAway
