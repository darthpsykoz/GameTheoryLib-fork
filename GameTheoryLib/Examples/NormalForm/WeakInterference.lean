module

public import GameTheoryLib.Examples.NormalForm.ParallelChannels
public import Mathlib.Analysis.InnerProductSpace.PiL2

import GameTheoryLib.MathlibExtras.TakingTurns
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Repeated water-filling

Users split power budgets over channels, and each receiver also hears the other users. The best
response of a user is to fill water. In repeated water-filling, the users change their powers again
and again to the best response. They can take turns, change at the same time, or follow any other
schedule.

This converges for weak interference. Let `c j i` be a bound for the ratio of the gain from user `j`
to the receiver of user `i` and the own gain of user `i`, for all channels. The interference is weak
if `∑ j ≠ i, c j i * w j ≤ κ * w i` for some positive weights `w` and some `κ < 1`. Then there is
exactly one equilibrium, and repeated water-filling converges to it from every start.

The reason is that water-filling does not increase distances. So the distance to the equilibrium
shrinks by the factor `κ` when all users have changed their powers.
-/

namespace GameTheoryLib.Examples.ParallelChannels

@[expose] public section

open Filter Function MathlibExtras Topology

variable {N Q : Type*} [Fintype N] [DecidableEq N] [Fintype Q] {h : N → N → Q → ℝ}
  {s : N → Q → ℝ} {P : N → ℝ}

/-- The interference is weak: the number `c j i` bounds the gain from user `j` to the receiver of
user `i`, relative to the own gain of user `i`. With the weights `w`, the sum of these bounds is at
most `κ < 1`. -/
structure IsWeak (h : N → N → Q → ℝ) (c : N → N → ℝ) (w : N → ℝ) (κ : ℝ) : Prop where
  /-- The relative gains are bounded by `c`. -/
  gain_le : ∀ i j q, h j i q ≤ c j i * h i i q
  /-- The weights are positive. -/
  weight_pos : ∀ i, 0 < w i
  /-- The weighted sum of the bounds is small for each user. -/
  sum_le : ∀ i, ∑ j ∈ Finset.univ.erase i, c j i * w j ≤ κ * w i
  /-- The factor is below one. -/
  lt_one : κ < 1

variable {c : N → N → ℝ} {w : N → ℝ} {κ : ℝ}

/-- The Euclidean distance of the powers of user `i` in two profiles, divided by the weight. -/
noncomputable def powerDist (w : N → ℝ) (p p' : N → Q → ℝ) (i : N) : ℝ :=
  ‖WithLp.toLp 2 (p i - p' i)‖ / w i

private theorem norm_mul_le {r z : Q → ℝ} {C : ℝ} (hr : ∀ q, 0 ≤ r q) (hC : ∀ q, r q ≤ C) :
    ‖WithLp.toLp 2 (fun q => r q * z q)‖ ≤ C * ‖WithLp.toLp 2 z‖ := by
  rcases isEmpty_or_nonempty Q with hQ | ⟨⟨q₀⟩⟩
  · simp [EuclideanSpace.norm_eq]
  have hC₀ : 0 ≤ C := (hr q₀).trans (hC q₀)
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun q _ => sq_nonneg _), Finset.mul_sum]
  refine Finset.sum_le_sum fun q _ => ?_
  simp only [Real.norm_eq_abs, sq_abs, mul_pow]
  gcongr
  exacts [hr q, hC q]

/-- **Best responses shrink the distance.** If the distances of all users are at most `M`, then the
distance of the best responses of user `i` is at most `κ * M`. -/
theorem powerDist_le_of_isBestResponse [Nonempty Q] (hh : ∀ i j q, 0 ≤ h i j q)
    (hd : ∀ i q, 0 < h i i q) (hs : ∀ i q, 0 < s i q) (hP : ∀ i, 0 < P i) (hw : IsWeak h c w κ)
    {σ τ : (game P (interferenceRate h s)).toStrategicGame.Profile} {i : N}
    {a b : (game P (interferenceRate h s)).actions i}
    (ha : (game P (interferenceRate h s)).toStrategicGame.IsBestResponse σ i a)
    (hb : (game P (interferenceRate h s)).toStrategicGame.IsBestResponse τ i b) {M : ℝ}
    (hM : ∀ j, powerDist w (fun j => (σ j).val) (fun j => (τ j).val) j ≤ M) :
    ‖WithLp.toLp 2 (a.val - b.val)‖ / w i ≤ κ * M := by
  obtain ⟨ν, ha, ha'⟩ := (isBestResponse_iff_waterFill hh hd hs hP σ i a).1 ha
  obtain ⟨μ, hb, hb'⟩ := (isBestResponse_iff_waterFill hh hd hs hP τ i b).1 hb
  have hM₀ : 0 ≤ M := (div_nonneg (norm_nonneg _) (hw.weight_pos i).le).trans (hM i)
  have hc (j : N) : 0 ≤ c j i := by
    let q := Classical.arbitrary Q
    exact nonneg_of_mul_nonneg_left ((hh j i q).trans (hw.gain_le i j q)) (hd i q)
  rw [div_le_iff₀ (hw.weight_pos i), ha, hb]
  refine (norm_waterFill_sub_le _ _ (by rw [← ha, ← hb, ha', hb'])).trans ?_
  -- The difference is a sum over the other users.
  have hsum : WithLp.toLp 2 ((fun q => interference h s i q (fun j => (σ j).val q) / h i i q) -
      fun q => interference h s i q (fun j => (τ j).val q) / h i i q) =
        ∑ j ∈ Finset.univ.erase i,
          WithLp.toLp 2 fun q => h j i q / h i i q * ((σ j).val - (τ j).val) q := by
    rw [← WithLp.toLp_sum]
    congr 1
    funext q
    simp only [Pi.sub_apply, Finset.sum_apply, interference]
    rw [← sub_div, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hsum]
  calc _ ≤ ∑ j ∈ Finset.univ.erase i, c j i * ‖WithLp.toLp 2 ((σ j).val - (τ j).val)‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => norm_mul_le
          (fun q => div_nonneg (hh j i q) (hd i q).le)
          fun q => (div_le_iff₀ (hd i q)).2 (hw.gain_le i j q))
    _ ≤ ∑ j ∈ Finset.univ.erase i, c j i * (M * w j) := by
        refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (hc j)
        exact (div_le_iff₀ (hw.weight_pos j)).1 (hM j)
    _ = M * ∑ j ∈ Finset.univ.erase i, c j i * w j := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
    _ ≤ M * (κ * w i) := mul_le_mul_of_nonneg_left (hw.sum_le i) hM₀
    _ = κ * M * w i := by ring

omit [Fintype Q] in
private theorem factor_nonneg [Nonempty N] [Nonempty Q] (hh : ∀ i j q, 0 ≤ h i j q)
    (hd : ∀ i q, 0 < h i i q) (hw : IsWeak h c w κ) : 0 ≤ κ := by
  let i := Classical.arbitrary N
  let q := Classical.arbitrary Q
  refine nonneg_of_mul_nonneg_left ((Finset.sum_nonneg fun j _ => mul_nonneg ?_
    (hw.weight_pos j).le).trans (hw.sum_le i)) (hw.weight_pos i)
  exact nonneg_of_mul_nonneg_left ((hh j i q).trans (hw.gain_le i j q)) (hd i q)

/-- **Repeated water-filling converges to each equilibrium for weak interference.** In step `t`, the
users in `S t` change their powers to a best response, and the others do not change. Every user
changes again and again.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), §5.2,
which refers to Scutari et al. (2009) for conditions of this kind. -/
theorem tendsto_of_isBestResponse [Nonempty Q] (hh : ∀ i j q, 0 ≤ h i j q)
    (hd : ∀ i q, 0 < h i i q) (hs : ∀ i q, 0 < s i q) (hP : ∀ i, 0 < P i) (hw : IsWeak h c w κ)
    {σ : (game P (interferenceRate h s)).toStrategicGame.Profile}
    (hσ : (game P (interferenceRate h s)).toStrategicGame.IsNashEquilibrium σ)
    {p : ℕ → (game P (interferenceRate h s)).toStrategicGame.Profile} {S : ℕ → Set N}
    (hbr : ∀ t, ∀ i ∈ S t,
      (game P (interferenceRate h s)).toStrategicGame.IsBestResponse (p t) i (p (t + 1) i))
    (hstay : ∀ t, ∀ i ∉ S t, p (t + 1) i = p t i) (hS : ∀ i, ∃ᶠ t in atTop, i ∈ S t) (i : N)
    (q : Q) : Tendsto (fun t => (p t i).val q) atTop (𝓝 ((σ i).val q)) := by
  have : Nonempty N := ⟨i⟩
  have hσ' := StrategicGame.isNashEquilibrium_iff_isBestResponse.1 hσ
  have hlim := tendsto_error_zero
    (d := fun t => powerDist w (fun j => (p t j).val) fun j => (σ j).val)
    (factor_nonneg hh hd hw) hw.lt_one
    (fun t i => div_nonneg (norm_nonneg _) (hw.weight_pos i).le)
    (fun t M hM i hi => powerDist_le_of_isBestResponse hh hd hs hP hw (hbr t i hi) (hσ' i) hM)
    (fun t i hi => by simp only [powerDist, hstay t i hi, le_refl]) hS i
  have hlim' := hlim.mul_const (w i)
  simp only [powerDist, div_mul_cancel₀ _ (hw.weight_pos i).ne', zero_mul] at hlim'
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun t => norm_nonneg _)
    (fun t => PiLp.norm_apply_le (WithLp.toLp 2 ((p t i).val - (σ i).val)) q) hlim'

/-- If all users change their powers in each step, then the distance to the equilibrium shrinks
geometrically. -/
theorem powerDist_le_pow_mul [Nonempty Q] (hh : ∀ i j q, 0 ≤ h i j q)
    (hd : ∀ i q, 0 < h i i q) (hs : ∀ i q, 0 < s i q) (hP : ∀ i, 0 < P i) (hw : IsWeak h c w κ)
    {σ : (game P (interferenceRate h s)).toStrategicGame.Profile}
    (hσ : (game P (interferenceRate h s)).toStrategicGame.IsNashEquilibrium σ)
    {p : ℕ → (game P (interferenceRate h s)).toStrategicGame.Profile}
    (hbr : ∀ t i,
      (game P (interferenceRate h s)).toStrategicGame.IsBestResponse (p t) i (p (t + 1) i))
    {M : ℝ} (hM : ∀ i, powerDist w (fun j => (p 0 j).val) (fun j => (σ j).val) i ≤ M) (t : ℕ)
    (i : N) : powerDist w (fun j => (p t j).val) (fun j => (σ j).val) i ≤ κ ^ t * M :=
  error_le_pow_mul (d := fun t => powerDist w (fun j => (p t j).val) fun j => (σ j).val)
    (fun t _ hM i => powerDist_le_of_isBestResponse hh hd hs hP hw (hbr t i)
      (StrategicGame.isNashEquilibrium_iff_isBestResponse.1 hσ i) hM) hM t i

/-- **For weak interference there is exactly one equilibrium.** -/
theorem existsUnique_isNashEquilibrium_of_isWeak [Nonempty Q] (hh : ∀ i j q, 0 ≤ h i j q)
    (hd : ∀ i q, 0 < h i i q) (hs : ∀ i q, 0 < s i q) (hP : ∀ i, 0 < P i)
    (hw : IsWeak h c w κ) :
    ∃! σ, (game P (interferenceRate h s)).toStrategicGame.IsNashEquilibrium σ := by
  obtain ⟨σ, hσ⟩ := exists_isNashEquilibrium_interferenceRate hh hs fun i => (hP i).le
  refine ⟨σ, hσ, fun τ hτ => funext fun i => Subtype.ext (funext fun q => ?_)⟩
  -- An equilibrium does not change under best responses.
  exact tendsto_nhds_unique tendsto_const_nhds (tendsto_of_isBestResponse hh hd hs hP hw hσ
    (p := fun _ => τ) (S := fun _ => Set.univ)
    (fun _ i _ => StrategicGame.isNashEquilibrium_iff_isBestResponse.1 hτ i)
    (fun _ _ hi => absurd (Set.mem_univ _) hi) (fun _ => Frequently.of_forall fun _ => trivial)
    i q)

omit [Fintype Q] in
/-- If all cross gains are at most `g` times the own gain of the receiver, then the interference is
weak for `(K - 1) * g < 1`, where `K` is the number of users. -/
theorem isWeak_of_le [Nonempty N] {g : ℝ} (hg : ∀ i j q, j ≠ i → h j i q ≤ g * h i i q)
    (hK : (Fintype.card N - 1) * g < 1) :
    IsWeak h (fun j i => if j = i then 1 else g) (fun _ => 1) ((Fintype.card N - 1) * g) where
  gain_le i j q := by
    split_ifs with hij
    · rw [hij, one_mul]
    · exact hg i j q hij
  weight_pos _ := one_pos
  sum_le i := by
    rw [Finset.sum_congr rfl fun j hj => by rw [ite_eq_right (Finset.ne_of_mem_erase hj)],
      Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
      nsmul_eq_mul, Nat.cast_pred Fintype.card_pos]
    simp
  lt_one := hK

end

end GameTheoryLib.Examples.ParallelChannels
