module

public import GameTheoryLib.Examples.NormalForm.RandomAccessCount
public import GameTheoryLib.Examples.NormalForm.SpatialAccess

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Random access with regret

Users of a radio network transmit or wait. As in `SpatialAccess`, some users disturb others. There
are three costs. Each transmission costs `δ`, a user who is disturbed also pays `γ`, and a user who
waits has the regret `κ` if a transmission would have been successful.

Let all users decide by chance. Then the *quiet* of a user is the probability that nobody disturbs
this user.

- A user only compares the quiet with the threshold `(γ + δ) / (1 + γ + κ)`
  (`isNashEquilibrium_iff_quiet`).
- If each user is disturbed by exactly `m` others, then it is an equilibrium that all users wait
  with the `m`-th root of the threshold (`exists_isNashEquilibrium_regular`). So there is an
  equilibrium by chance also for an odd circle of users.
- If all users disturb each other, then the regret has the same effect as a higher gain. There are
  `2 ^ K - 1` equilibria for `K` users (`ncard_isNashEquilibrium_regret`). Take an equilibrium in
  which nobody always transmits. Then nobody loses if instead only one user transmits
  (`payoff_lt_single`).

## References

* `[LT11]`, §9.2.5
-/

namespace GameTheoryLib.Examples.RandomAccessRegret

@[expose] public section

open Convexity Finset Function RandomAccess SpatialAccess StrategicGame

variable {N : Type*}

open Classical in
/-- The game of one time slot. Here `d j i` says that user `j` disturbs user `i`. The action `true`
is to transmit, and `false` is to wait.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), equation
(9.34), where each user disturbs all others. -/
noncomputable def regretGame (d : N → N → Prop) (δ γ κ : ℝ) : StrategicGame N ℝ where
  strategy _ := Bool
  payoff p i :=
    if ∃ j, p j = true ∧ d j i then if p i then -γ - δ else 0 else if p i then 1 - δ else -κ

open Classical in
/-- The probability that nobody disturbs user `i`. User `j` transmits with the probability `x j`. -/
noncomputable def quiet [Fintype N] (d : N → N → Prop) (x : N → ℝ) (i : N) : ℝ :=
  ∏ j with d j i, (1 - x j)

variable {d : N → N → Prop} {δ γ κ : ℝ}

/-- Without regret and without an extra cost of a collision, this is the game of `SpatialAccess`. -/
theorem regretGame_zero (c : ℝ) : regretGame d c 0 0 = spatialGame d c := by
  classical
  refine congrArg (StrategicGame.mk _) (funext fun p => funext fun i => ?_)
  by_cases h : ∃ j, p j = true ∧ d j i <;> cases hp : p i <;> simp [h]

variable [Fintype N]

theorem quiet_ne [DecidableEq N] (x : N → ℝ) (i : N) : quiet (· ≠ ·) x i = silence x i := by
  refine prod_congr (ext fun j => ?_) fun _ _ => rfl
  simp

theorem quiet_mem {x : N → ℝ} (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) (i : N) :
    quiet d x i ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨prod_nonneg fun j _ => sub_nonneg.2 (hx j).2,
    prod_le_one₀ (fun j _ => sub_nonneg.2 (hx j).2) fun j _ => sub_le_self _ (hx j).1⟩

variable [DecidableEq N]

private theorem weights_false (p : MixedStrategy Bool) : p.weights false = 1 - p.weights true := by
  have := p.total
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fintype.sum_bool] at this
  linarith

/-- **The expected payoffs.** The last term is the regret of a user who always waits. It does not
depend on the own choice. -/
theorem expectedPayoff_regretGame (hd : ∀ i, ¬ d i i) (δ γ κ : ℝ) (μ : N → MixedStrategy Bool)
    (i : N) : (regretGame d δ γ κ).expectedPayoff μ i =
      (μ i).weights true * ((1 + γ + κ) * quiet d (fun j => (μ j).weights true) i - (γ + δ)) -
        κ * quiet d (fun j => (μ j).weights true) i := by
  classical
  -- The payoff is a sum of three products over the users.
  let own (j : N) (c : Bool) : ℝ := if j = i then if c then 1 else 0 else 1
  let calm (j : N) (c : Bool) : ℝ := if d j i then if c then 0 else 1 else 1
  have hown (p : N → Bool) : ∏ j, own j (p j) = if p i then 1 else 0 := by
    rw [prod_eq_single i (fun j _ hj => ite_eq_right hj) (by simp)]
    exact ite_eq_left rfl
  have hcalm (p : N → Bool) : ∏ j, calm j (p j) = if ∃ j, p j = true ∧ d j i then 0 else 1 := by
    split_ifs with h
    · obtain ⟨j, hj, hji⟩ := h
      exact prod_eq_zero (mem_univ j) (by simp [calm, hj, hji])
    · refine prod_eq_one fun j _ => ?_
      by_cases hji : d j i
      · have hj : p j = false := by
          by_contra hj
          exact h ⟨j, by simpa using hj, hji⟩
        simp [calm, hj]
      · simp [calm, hji]
  have hpay (p : N → Bool) : (regretGame d δ γ κ).payoff p i =
      (1 + γ + κ) * ∏ j, own j (p j) * calm j (p j) - (γ + δ) * ∏ j, own j (p j) -
        κ * ∏ j, calm j (p j) := by
    rw [prod_mul_distrib, hown, hcalm]
    simp only [regretGame]
    by_cases h : ∃ j, p j = true ∧ d j i <;> cases hp : p i <;> simp [h] <;> ring
  have hsum (g : N → Bool → ℝ) : ∑ p : N → Bool, (∏ j, (μ j).weights (p j)) * ∏ j, g j (p j) =
      ∏ j, ((μ j).weights true * g j true + (μ j).weights false * g j false) := by
    have h1 (j : N) : (μ j).weights true * g j true + (μ j).weights false * g j false =
        ∑ c, (μ j).weights c * g j c := by rw [Fintype.sum_bool]
    simp_rw [h1, prod_univ_sum, Fintype.piFinset_univ, prod_mul_distrib]
  have hq : quiet d (fun j => (μ j).weights true) i =
      ∏ j, if d j i then 1 - (μ j).weights true else 1 := prod_filter _ _
  let _ : ∀ j, Fintype ((regretGame d δ γ κ).strategy j) := fun _ => inferInstanceAs (Fintype Bool)
  refine ((regretGame d δ γ κ).expectedPayoff_eq_sum μ i).trans ?_
  change ∑ p : N → Bool, (∏ j, (μ j).weights (p j)) * (regretGame d δ γ κ).payoff p i = _
  refine (Fintype.sum_congr _ _ fun p => congrArg (_ * ·) (hpay p)).trans ?_
  simp_rw [mul_sub, mul_left_comm _ (1 + γ + κ), mul_left_comm _ (γ + δ), mul_left_comm _ κ,
    sum_sub_distrib, ← mul_sum]
  rw [hsum fun j c => own j c * calm j c, hsum own, hsum calm]
  have h₁ : ∏ j, ((μ j).weights true * own j true + (μ j).weights false * own j false) =
      (μ i).weights true := by
    rw [prod_eq_single i (fun j _ hj => by simp [own, hj, weights_false]) (by simp)]
    simp [own]
  have h₂ : ∏ j, ((μ j).weights true * calm j true + (μ j).weights false * calm j false) =
      quiet d (fun j => (μ j).weights true) i := by
    rw [hq]
    refine prod_congr rfl fun j _ => ?_
    by_cases h : d j i <;> simp [calm, h, weights_false]
  have h₃ : ∏ j, ((μ j).weights true * (own j true * calm j true) +
      (μ j).weights false * (own j false * calm j false)) =
        (μ i).weights true * quiet d (fun j => (μ j).weights true) i := by
    rw [← h₁, ← h₂, ← prod_mul_distrib]
    refine prod_congr rfl fun j _ => ?_
    rcases eq_or_ne j i with rfl | hj
    · simp [own, calm, hd j, weights_false]
    · simp [own, hj, weights_false]
  rw [h₁, h₂, h₃]
  ring

/-- **A user compares the quiet with the threshold.** A user who transmits sometimes has a quiet of
at least the threshold, and a user who waits sometimes has a quiet of at most the threshold.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), §9.2.5,
where the threshold is called `β_r`. -/
theorem isNashEquilibrium_iff_quiet (hd : ∀ i, ¬ d i i) (h₀ : 0 < 1 + γ + κ)
    (μ : N → MixedStrategy Bool) :
    (regretGame d δ γ κ).mixedExtension.IsNashEquilibrium μ ↔ ∀ i,
      (0 < (μ i).weights true →
        (γ + δ) / (1 + γ + κ) ≤ quiet d (fun j => (μ j).weights true) i) ∧
      ((μ i).weights true < 1 →
        quiet d (fun j => (μ j).weights true) i ≤ (γ + δ) / (1 + γ + κ)) := by
  classical
  have hdev (i : N) (p : MixedStrategy Bool) :
      (regretGame d δ γ κ).mixedExtension.payoff (deviate μ i p) i =
        p.weights true * ((1 + γ + κ) * quiet d (fun j => (μ j).weights true) i - (γ + δ)) -
          κ * quiet d (fun j => (μ j).weights true) i := by
    refine (expectedPayoff_regretGame hd δ γ κ (update μ i p) i).trans ?_
    have h : quiet d (fun j => (update μ i p j).weights true) i =
        quiet d (fun j => (μ j).weights true) i := by
      refine prod_congr rfl fun j hj => ?_
      have hne : j ≠ i := by
        rintro rfl
        exact hd j (mem_filter.1 hj).2
      exact congrArg (fun q : MixedStrategy Bool => 1 - q.weights true) (update_of_ne hne p μ)
    rw [h, update_self]
  have hμ (i : N) := expectedPayoff_regretGame hd δ γ κ μ i
  refine forall_congr' fun i => ?_
  have hx := weights_mem (μ i)
  rw [div_le_iff₀ h₀, le_div_iff₀ h₀]
  constructor
  · intro h
    have hT := (hdev i (.single true)).symm.trans_le ((h (.single true)).trans_eq (hμ i))
    have hF := (hdev i (.single false)).symm.trans_le ((h (.single false)).trans_eq (hμ i))
    rw [StdSimplex.weights_single, Finsupp.single_eq_same, one_mul] at hT
    rw [StdSimplex.weights_single, Finsupp.single_eq_of_ne (by decide), zero_mul] at hF
    refine ⟨fun h0 => ?_, fun h0 => ?_⟩
    · have := nonneg_of_mul_nonneg_right ((sub_le_sub_iff_right _).1 hF) h0
      linarith
    · by_contra! hlt
      nlinarith [mul_pos (sub_pos.2 h0) (sub_pos.2 hlt)]
  · rintro ⟨hl, hr⟩ p
    have hp := weights_mem p
    refine (hdev i p).trans_le (le_of_le_of_eq (sub_le_sub_right ?_ _) (hμ i).symm)
    rcases hx.1.eq_or_lt with h0 | h0
    · have := hr (by linarith)
      rw [← h0, zero_mul]
      exact mul_nonpos_of_nonneg_of_nonpos hp.1 (by linarith)
    · have h3 := hl h0
      rcases hx.2.eq_or_lt with h4 | h4
      · rw [h4]
        exact mul_le_mul_of_nonneg_right hp.2 (by linarith)
      · have h5 := hr h4
        rw [show (1 + γ + κ) * quiet d (fun j => (μ j).weights true) i - (γ + δ) = 0 by linarith]
        simp

/-! ### Networks in which all users have the same number of neighbors -/

/-- Let each user be disturbed by exactly `m` others, and let all transmit with the same probability
`x` between zero and one. This is an equilibrium if and only if `(1 - x) ^ m` is the threshold. -/
theorem isNashEquilibrium_coin_iff [Nonempty N] (hd : ∀ i, ¬ d i i) (h₀ : 0 < 1 + γ + κ) {m : ℕ}
    (hm : ∀ i, {j | d j i}.ncard = m) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    (regretGame d δ γ κ).mixedExtension.IsNashEquilibrium
        (fun _ => coin x ⟨hx.1.le, hx.2.le⟩) ↔ (1 - x) ^ m = (γ + δ) / (1 + γ + κ) := by
  classical
  have h₁ : (coin x ⟨hx.1.le, hx.2.le⟩).weights true = x := by simp [coin]
  have h₂ (i : N) : quiet d (fun _ => x) i = (1 - x) ^ m := by
    rw [quiet, prod_const, ← hm i, Set.ncard_eq_toFinset_card']
    simp
  rw [isNashEquilibrium_iff_quiet hd h₀]
  simp only [h₁, h₂, hx.1, hx.2, forall_const]
  exact ⟨fun h => h.2.antisymm h.1, fun h => ⟨h.ge, h.le⟩⟩

/-- **An equilibrium by chance.** Let each user be disturbed by exactly `m ≥ 1` others. Then there
is an equilibrium in which all users transmit with the same probability between zero and one. -/
theorem exists_isNashEquilibrium_regular [Nonempty N] (hd : ∀ i, ¬ d i i) (hγδ : 0 < γ + δ)
    (hδ : δ < 1 + κ) {m : ℕ} (hm₀ : m ≠ 0) (hm : ∀ i, {j | d j i}.ncard = m) :
    ∃ x, ∃ hx : x ∈ Set.Ioo (0 : ℝ) 1, (1 - x) ^ m = (γ + δ) / (1 + γ + κ) ∧
      (regretGame d δ γ κ).mixedExtension.IsNashEquilibrium
        fun _ => coin x ⟨hx.1.le, hx.2.le⟩ := by
  have h₀ : 0 < 1 + γ + κ := by linarith
  have ht₀ : 0 < (γ + δ) / (1 + γ + κ) := div_pos hγδ h₀
  have ht₁ : (γ + δ) / (1 + γ + κ) < 1 := (div_lt_one h₀).2 (by linarith)
  have hm' : (0 : ℝ) < (m : ℝ)⁻¹ := inv_pos.2 (Nat.cast_pos.2 (Nat.pos_of_ne_zero hm₀))
  have hx : 1 - ((γ + δ) / (1 + γ + κ)) ^ (m : ℝ)⁻¹ ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨sub_pos.2 (Real.rpow_lt_one ht₀.le ht₁ hm'), sub_lt_self _ (Real.rpow_pos_of_pos ht₀ _)⟩
  have h : (1 - (1 - ((γ + δ) / (1 + γ + κ)) ^ (m : ℝ)⁻¹)) ^ m = (γ + δ) / (1 + γ + κ) := by
    rw [sub_sub_cancel, Real.rpow_inv_natCast_pow ht₀.le hm₀]
  exact ⟨_, hx, h, (isNashEquilibrium_coin_iff hd h₀ hm hx).2 h⟩

/-! ### All users disturb each other -/

/-- **Regret has the same effect as a higher gain.** The equilibria are those of the game without
regret in which a successful user gains `1 - δ + κ` and a disturbed user pays `γ + δ`.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), §9.2.5. -/
theorem isNashEquilibrium_regret_iff (h₀ : 0 < 1 + γ + κ) (μ : N → MixedStrategy Bool) :
    (regretGame (· ≠ ·) δ γ κ).mixedExtension.IsNashEquilibrium μ ↔
      (accessGame (fun _ : N => 1 - δ + κ) fun _ => γ + δ).mixedExtension.IsNashEquilibrium μ := by
  have h : 1 - δ + κ + (γ + δ) = 1 + γ + κ := by ring
  rw [isNashEquilibrium_iff_quiet (fun i h => h rfl) h₀,
    isNashEquilibrium_iff_threshold fun _ => h₀.trans_eq h.symm, IsAccessEquilibrium,
    and_iff_right fun i => weights_mem (μ i)]
  simp only [quiet_ne, h]

/-- **The number of equilibria** for `K` users is `2 ^ K - 1`.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), §9.2.5. -/
theorem ncard_isNashEquilibrium_regret [Nonempty N] (hγδ : 0 < γ + δ) (hδ : δ < 1 + κ) :
    {μ : N → MixedStrategy Bool |
      (regretGame (· ≠ ·) δ γ κ).mixedExtension.IsNashEquilibrium μ}.ncard =
        2 ^ Fintype.card N - 1 := by
  simp only [isNashEquilibrium_regret_iff (N := N) (δ := δ) (γ := γ) (κ := κ) (by linarith)]
  exact ncard_isNashEquilibrium (by linarith) hγδ

/-- **Chance is not good for the users.** Take an equilibrium in which nobody always transmits. If
instead user `k` always transmits and all others wait, then `k` gains, and nobody loses.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), §9.2.5. -/
theorem payoff_lt_single (h₀ : 0 < 1 + γ + κ) (hκ : 0 ≤ κ) (hδ : δ < 1)
    {μ : N → MixedStrategy Bool}
    (hμ : (regretGame (· ≠ ·) δ γ κ).mixedExtension.IsNashEquilibrium μ)
    (hlt : ∀ i, (μ i).weights true < 1) (k : N) :
    (∀ i, (regretGame (· ≠ ·) δ γ κ).expectedPayoff μ i ≤
      (regretGame (· ≠ ·) δ γ κ).payoff (fun j => decide (j = k)) i) ∧
    (regretGame (· ≠ ·) δ γ κ).expectedPayoff μ k <
      (regretGame (· ≠ ·) δ γ κ).payoff (fun j => decide (j = k)) k := by
  classical
  have h₁ (i : N) : (regretGame (· ≠ ·) δ γ κ).expectedPayoff μ i ≤ 0 := by
    rw [expectedPayoff_regretGame fun i h => h rfl]
    have h₂ := (isNashEquilibrium_iff_quiet (fun i h => h rfl) h₀ μ).1 hμ i
    have h₃ := h₂.2 (hlt i)
    rw [le_div_iff₀ h₀] at h₃
    have h₄ := mul_nonneg hκ (quiet_mem (d := (· ≠ ·)) (fun j => weights_mem (μ j)) i).1
    have h₅ := mul_nonpos_of_nonneg_of_nonpos (weights_mem (μ i)).1
      (show (1 + γ + κ) * quiet (· ≠ ·) (fun j => (μ j).weights true) i - (γ + δ) ≤ 0 by linarith)
    linarith
  have h₂ (i : N) : (regretGame (· ≠ ·) δ γ κ).payoff (fun j => decide (j = k)) i =
      if i = k then 1 - δ else 0 := by
    rcases eq_or_ne i k with rfl | hi
    · simp [regretGame]
    · simp [regretGame, hi, hi.symm]
  refine ⟨fun i => ?_, ?_⟩
  · rw [h₂]
    split_ifs
    · linarith [h₁ i]
    · exact h₁ i
  · rw [h₂, ite_eq_left rfl]
    linarith [h₁ k]

end

end GameTheoryLib.Examples.RandomAccessRegret
