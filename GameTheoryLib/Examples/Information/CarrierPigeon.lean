module

public import GameTheoryLib.Information.Communication.Mediator
public import Mathlib.Data.Fin.VecNotation

import GameTheoryLib.MathlibExtras.StdSimplex
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finsupp.Fintype
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A carrier pigeon

The state is `0` or `1`, with the same probability. The sender knows the state and has a carrier
pigeon. The receiver chooses one of three actions. The receiver likes the action `0` in the state
`0`, the action `2` in the state `1`, and the safe action `1` if the state is not clear.

* If all messages arrive, then they do not help: in each equilibrium, the receiver always chooses
  the safe action (`eq_single_of_isCheapTalkEquilibrium`).
* If the pigeon only arrives with a probability of at most `1 / 2`, then there is an equilibrium in
  which it helps both players (`isNoisyTalkEquilibrium_pigeon`): the sender uses it in the state
  `0`, and the receiver chooses the action `0` if it arrives.
* A mediator can be even better. The sender gets at most `8 / 5` in the state `0`, for any way to
  communicate, and some plan reaches this (`isMediated_senderPlan`, `senderPayoff_le`). The receiver
  gets at most `5 / 2`, and some plan reaches this (`isMediated_receiverPlan`, `receiverPayoff_le`).

Noise helps because a missing pigeon is not a clear message. So the sender in the state `1` is not
afraid to send no pigeon.

Reference: Myerson, *Communication, Correlated Equilibria and Incentive Compatibility*, in:
*Handbook of Game Theory* 2 (1994), ch. 24, §3, after Farrell (1993) and Forges (1985).
-/

namespace GameTheoryLib.Examples.CarrierPigeon

public section

open Convexity MathlibExtras PersuasionGame

/-- The payoffs for each state and each action. -/
@[expose] def game : PersuasionGame (Fin 2) (Fin 3) where
  senderPayoff := ![![2, 0, -1], ![1, 2, 0]]
  receiverPayoff := ![![3, 2, 0], ![0, 2, 3]]

/-- Both states have the same probability. -/
@[expose] noncomputable def prior : StdSimplex ℝ (Fin 2) :=
  .duple 0 1 (s := 1 / 2) (t := 1 / 2) (by norm_num) (by norm_num) (by norm_num)

private theorem iConvexComb_prior (f : Fin 2 → ℝ) :
    prior.iConvexComb f = (f 0 + f 1) / 2 := by
  rw [iConvexComb_eq_univ_sum, Fin.sum_univ_two]
  simp [prior]
  ring

private theorem weights_prior (ω : Fin 2) : prior.weights ω ≠ 0 := by
  fin_cases ω <;> simp [prior]

private theorem iConvexComb_three (p : StdSimplex ℝ (Fin 3)) (f : Fin 3 → ℝ) :
    p.iConvexComb f = p.weights 0 * f 0 + p.weights 1 * f 1 + p.weights 2 * f 2 := by
  rw [iConvexComb_eq_univ_sum, Fin.sum_univ_three]

private theorem total_three (p : StdSimplex ℝ (Fin 3)) :
    p.weights 0 + p.weights 1 + p.weights 2 = 1 := by
  have := p.total
  rwa [Finsupp.sum_fintype _ _ fun _ => rfl, Fin.sum_univ_three] at this

/-! ### Without noise -/

private theorem eq_single {p : StdSimplex ℝ (Fin 3)} (h₀ : p.weights 0 = 0)
    (h₂ : p.weights 2 = 0) : p = .single 1 := by
  have h := total_three p
  refine StdSimplex.weights_inj.1 (Finsupp.ext fun a => ?_)
  fin_cases a
  · simpa using h₀
  · simp
    linarith
  · simpa using h₂

private theorem not_forall_two_mul_le {M : Type*} (p q : StdSimplex ℝ M)
    (h : ∀ m, 2 * p.weights m ≤ q.weights m) : False := by
  have h₁ : (1 : ℝ) = ∑ m ∈ p.weights.support, p.weights m := p.total.symm
  have h₂ : ∑ m ∈ p.weights.support, q.weights m ≤ 1 := by
    refine le_trans ?_ q.total.le
    classical
    rw [Finsupp.sum_of_support_subset _ (Finset.subset_union_right (s₁ := p.weights.support)) _
      fun _ _ => rfl]
    exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
      fun m _ _ => q.weights_nonneg m
  have h₃ := Finset.sum_le_sum fun m (_ : m ∈ p.weights.support) => h m
  rw [← Finset.mul_sum, ← h₁] at h₃
  linarith

/-- **Perfect messages do not help.** If all messages arrive without noise, then the receiver always
chooses the safe action in equilibrium, for any set of messages.

Reference: Myerson, *Communication, Correlated Equilibria and Incentive Compatibility*
(1994), §3. -/
theorem eq_single_of_isCheapTalkEquilibrium {M : Type*} {σ : Experiment (Fin 2) M}
    {ρ : Experiment M (Fin 3)} (h : game.IsCheapTalkEquilibrium prior σ ρ) (ω : Fin 2) :
    σ.postprocess ρ ω = .single 1 := by
  have h := isNoisyTalkEquilibrium_single_iff.2 h
  have hid : σ.postprocess StdSimplex.single = σ :=
    funext fun ω => StdSimplex.iConvexComb_single _
  have hid' : Experiment.postprocess StdSimplex.single ρ = ρ :=
    funext fun m => iConvexComb_single _ _
  -- What the sender and the receiver know about the best messages and actions.
  have hs (ω : Fin 2) (m : M) (hm : (σ ω).weights m ≠ 0) (m' : M) :=
    h.sender_le (weights_prior ω) hm m'
  have hr (m : M) (a : Fin 3) (ha : (ρ m).weights a ≠ 0) (b : Fin 3) := h.receiver_le ha b
  simp only [hid, hid', iConvexComb_three, iConvexComb_prior] at hs hr
  have hs₀ (m : M) (hm : (σ 0).weights m ≠ 0) (m' : M) :
      2 * (ρ m').weights 0 - (ρ m').weights 2 ≤ 2 * (ρ m).weights 0 - (ρ m).weights 2 := by
    have := hs 0 m hm m'
    simp [game] at this
    linarith
  have hs₁ (m : M) (hm : (σ 1).weights m ≠ 0) (m' : M) :
      (ρ m').weights 0 + 2 * (ρ m').weights 1 ≤ (ρ m).weights 0 + 2 * (ρ m).weights 1 := by
    have := hs 1 m hm m'
    simp [game] at this
    linarith
  have hx (m : M) (ha : (ρ m).weights 0 ≠ 0) : 2 * (σ 1).weights m ≤ (σ 0).weights m := by
    have := hr m 0 ha 1
    simp [game] at this
    linarith
  have hz (m : M) (ha : (ρ m).weights 2 ≠ 0) : 2 * (σ 0).weights m ≤ (σ 1).weights m := by
    have := hr m 2 ha 1
    simp [game] at this
    linarith
  have hy (m : M) (ha : (ρ m).weights 1 ≠ 0) :
      (σ 0).weights m ≤ 2 * (σ 1).weights m ∧ (σ 1).weights m ≤ 2 * (σ 0).weights m := by
    have h₁ := hr m 1 ha 0
    have h₂ := hr m 1 ha 2
    simp [game] at h₁ h₂
    constructor <;> linarith
  have hn (ω : Fin 2) (m : M) := (σ ω).weights_nonneg m
  have hρ (m : M) (a : Fin 3) := (ρ m).weights_nonneg a
  have ht (m : M) := total_three (ρ m)
  obtain ⟨k, hk⟩ := (σ 0).support_weights_nonempty
  rw [Finsupp.mem_support_iff] at hk
  have hk' := (hn 0 k).lt_of_ne' hk
  -- The sender does not mislead the receiver to choose `0` after the message `k`.
  have hk₀ : (ρ k).weights 0 = 0 := by
    by_contra h₀
    have h₀' := (hρ k 0).lt_of_ne' h₀
    have h₂ : (ρ k).weights 2 = 0 := by
      by_contra h₂
      linarith [hx k h₀, hz k h₂]
    refine not_forall_two_mul_le (σ 1) (σ 0) fun m => ?_
    by_cases hm : (σ 0).weights m = 0
    · by_contra hβ
      have hβ' : 0 < (σ 1).weights m := by linarith
      have h₃ : (ρ m).weights 0 = 0 := by
        by_contra h₃
        exact hβ (hx m h₃)
      have h₄ : (ρ m).weights 1 = 0 := by
        by_contra h₄
        linarith [(hy m h₄).2]
      linarith [hs₁ m hβ'.ne' k, ht k, hρ k 1]
    · refine hx m fun h₃ => ?_
      linarith [hs₀ m hm k, hρ m 2]
  have hk₂ : (ρ k).weights 2 = 0 := by
    by_contra h₂
    have h₂' := (hρ k 2).lt_of_ne' h₂
    refine not_forall_two_mul_le (σ 0) (σ 1) fun m => ?_
    by_cases hm : (σ 0).weights m = 0
    · linarith [hn 1 m]
    · refine hz m fun h₃ => ?_
      linarith [hs₀ k hk m, hs₀ m hm k, hρ m 0]
  have hsafe (m : M) (hm : (σ ω).weights m ≠ 0) : ρ m = .single 1 := by
    have h₁ := ht k
    have h₂ := ht m
    fin_cases ω
    · have h₃ := hs₀ k hk m
      have h₄ := hs₀ m hm k
      have hm' := (hn 0 m).lt_of_ne' hm
      have h₅ : (ρ m).weights 0 = 0 := by
        by_contra h₅
        have h₆ := (hρ m 0).lt_of_ne' h₅
        have h₇ : (ρ m).weights 2 ≠ 0 := by
          intro h₇
          linarith
        linarith [hx m h₅, hz m h₇]
      exact eq_single h₅ (by linarith)
    · have h₃ := hs₁ m hm k
      exact eq_single (by linarith [hρ m 0, hρ m 2]) (by linarith [hρ m 0, hρ m 2])
  rw [Experiment.postprocess]
  refine (iConvexComb_congr fun m hm => hsafe m hm).trans ?_
  exact iConvexComb_const _ _

/-! ### With noise -/

/-- If the sender uses the pigeon, then it arrives with probability `q`. -/
@[expose] noncomputable def pigeon (q : ℝ) (hq : 0 ≤ q) (hq' : q ≤ 1) : Experiment Bool Bool :=
  fun m => if m then .duple true false (s := q) (t := 1 - q) hq (by linarith) (by ring)
    else .single false

/-- **Noise helps.** Let the pigeon arrive with a probability `q` of at most `1 / 2`. Then it is an
equilibrium that the sender uses the pigeon in the state `0` only, and that the receiver chooses `0`
if the pigeon arrives, and `1` otherwise.

Reference: Myerson, *Communication, Correlated Equilibria and Incentive Compatibility*
(1994), §3, for `q = 1 / 3`. -/
theorem isNoisyTalkEquilibrium_pigeon {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1 / 2) :
    game.IsNoisyTalkEquilibrium prior (pigeon q hq (by linarith))
      (.deterministic fun ω => ω = 0) (.deterministic fun m => if m then 0 else 1) := by
  have hκ (m : Bool) (f : Fin 3 → ℝ) : ((pigeon q hq (by linarith)).postprocess
      (.deterministic fun m => if m then 0 else 1) m).iConvexComb f =
        if m then q * f 0 + (1 - q) * f 1 else f 1 := by
    rw [Experiment.postprocess, ← iConvexComb_assoc]
    simp only [Experiment.deterministic, iConvexComb_single]
    rw [iConvexComb_eq_univ_sum, Fintype.sum_bool]
    cases m <;> simp [pigeon]
  have hσ (ω : Fin 2) (m : Bool) : ((Experiment.deterministic fun ω : Fin 2 =>
      (ω = 0 : Bool)).postprocess (pigeon q hq (by linarith)) ω).weights m =
        if ω = 0 then if m then q else 1 - q else if m then 0 else 1 := by
    rw [Experiment.postprocess, Experiment.deterministic, iConvexComb_single]
    fin_cases ω <;> cases m <;> simp [pigeon]
  refine isNoisyTalkEquilibrium_of_forall (fun ω _ m hm m' => ?_) fun m a ha b => ?_
  · have hm : m = (ω = 0 : Bool) := by
      by_contra h
      exact hm (by simp [Experiment.deterministic, Ne.symm h])
    subst hm
    rw [hκ, hκ]
    fin_cases ω <;> cases m' <;> simp [game] <;> linarith
  · have ha : a = if m then 0 else 1 := by
      by_contra h
      exact ha (by simp [Experiment.deterministic, Ne.symm h])
    subst ha
    simp only [iConvexComb_prior, hσ]
    cases m <;> fin_cases b <;> simp [game] <;> linarith

/-! ### With a mediator -/

/-- The conditions for a plan of a mediator, as inequalities. -/
private theorem isMediated_iff_le {π : Experiment (Fin 2) (Fin 3)} : game.IsMediated prior π ↔
    (2 * (π 1).weights 0 - (π 1).weights 2 ≤ 2 * (π 0).weights 0 - (π 0).weights 2 ∧
      (π 0).weights 0 + 2 * (π 0).weights 1 ≤ (π 1).weights 0 + 2 * (π 1).weights 1) ∧
    2 * (π 1).weights 0 ≤ (π 0).weights 0 ∧
    (π 0).weights 1 ≤ 2 * (π 1).weights 1 ∧ (π 1).weights 1 ≤ 2 * (π 0).weights 1 ∧
    2 * (π 0).weights 2 ≤ (π 1).weights 2 := by
  have h₀ (a : Fin 3) := (π 0).weights_nonneg a
  have h₁ (a : Fin 3) := (π 1).weights_nonneg a
  have hp (a : Fin 3) : 0 ≤ (π 0).weights a ∧ 0 ≤ (π 1).weights a := ⟨h₀ a, h₁ a⟩
  constructor
  · rintro ⟨hs, hr⟩
    have h₂ := hs 0 (weights_prior 0) 1
    have h₃ := hs 1 (weights_prior 1) 0
    have h₄ := hr 0 1
    have h₅ := hr 1 0
    have h₆ := hr 1 2
    have h₇ := hr 2 1
    simp only [iConvexComb_prior, iConvexComb_three] at h₂ h₃ h₄ h₅ h₆ h₇
    simp [game] at h₂ h₃ h₄ h₅ h₆ h₇
    refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;> linarith
  · rintro ⟨⟨h₂, h₃⟩, h₄, h₅, h₆, h₇⟩
    refine ⟨fun ω _ ω' => ?_, fun a b => ?_⟩
    · simp only [iConvexComb_three]
      fin_cases ω <;> fin_cases ω' <;> simp [game] <;> linarith
    · simp only [iConvexComb_prior]
      fin_cases a <;> fin_cases b <;> simp [game] <;> linarith [hp 0, hp 1, hp 2]

/-- A law on the three actions. -/
@[expose] noncomputable def mix (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (h : x + y + z = 1) : StdSimplex ℝ (Fin 3) where
  weights := Finsupp.equivFunOnFinite.symm ![x, y, z]
  nonneg a := by fin_cases a <;> simpa
  total := by
    rw [Finsupp.sum_fintype _ _ fun _ => rfl, Fin.sum_univ_three]
    simpa using h

/-- The best plan for the sender in the state `0`. -/
@[expose] noncomputable def senderPlan : Experiment (Fin 2) (Fin 3) := fun ω =>
  if ω = 0 then mix (4 / 5) (1 / 5) 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  else mix (2 / 5) (2 / 5) (1 / 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- The best plan for the receiver. -/
@[expose] noncomputable def receiverPlan : Experiment (Fin 2) (Fin 3) := fun ω =>
  if ω = 0 then mix (2 / 3) (1 / 3) 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  else mix 0 (2 / 3) (1 / 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- The players follow this plan, and the sender expects `8 / 5` in the state `0`. -/
theorem isMediated_senderPlan : game.IsMediated prior senderPlan ∧
    (senderPlan 0).iConvexComb (game.senderPayoff 0) = 8 / 5 := by
  rw [isMediated_iff_le, iConvexComb_three]
  norm_num [senderPlan, mix, game]

/-- **The limit for the sender.** With any mediator, the sender expects at most `8 / 5` in the state
`0`.

Reference: Myerson, *Communication, Correlated Equilibria and Incentive Compatibility*
(1994), §3. -/
theorem senderPayoff_le {π : Experiment (Fin 2) (Fin 3)} (h : game.IsMediated prior π) :
    (π 0).iConvexComb (game.senderPayoff 0) ≤ 8 / 5 := by
  obtain ⟨⟨h₂, h₃⟩, h₄, h₅, h₆, h₇⟩ := isMediated_iff_le.1 h
  rw [iConvexComb_three]
  simp [game]
  linarith [total_three (π 0), total_three (π 1), (π 0).weights_nonneg 2, (π 1).weights_nonneg 2,
    (π 0).weights_nonneg 0, (π 1).weights_nonneg 0]

/-- The players follow this plan, and the receiver expects `5 / 2`. -/
theorem isMediated_receiverPlan : game.IsMediated prior receiverPlan ∧
    (prior.iConvexComb fun ω => (receiverPlan ω).iConvexComb (game.receiverPayoff ω)) = 5 / 2 := by
  rw [isMediated_iff_le, iConvexComb_prior, iConvexComb_three, iConvexComb_three]
  norm_num [receiverPlan, mix, game]

/-- **The limit for the receiver.** With any mediator, the receiver expects at most `5 / 2`.

Reference: Myerson, *Communication, Correlated Equilibria and Incentive Compatibility*
(1994), §3. -/
theorem receiverPayoff_le {π : Experiment (Fin 2) (Fin 3)} (h : game.IsMediated prior π) :
    (prior.iConvexComb fun ω => (π ω).iConvexComb (game.receiverPayoff ω)) ≤ 5 / 2 := by
  obtain ⟨⟨h₂, h₃⟩, h₄, h₅, h₆, h₇⟩ := isMediated_iff_le.1 h
  rw [iConvexComb_prior, iConvexComb_three, iConvexComb_three]
  simp [game]
  linarith [total_three (π 0), total_three (π 1), (π 0).weights_nonneg 2, (π 1).weights_nonneg 2,
    (π 0).weights_nonneg 0, (π 1).weights_nonneg 0]

end

end GameTheoryLib.Examples.CarrierPigeon
