module

public import GameTheoryLib.MathlibExtras.WaterFilling
public import GameTheoryLib.NormalForm.Constrained
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

import GameTheoryLib.NormalForm.ConstrainedPiLp
import GameTheoryLib.NormalForm.Existence
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.MetricSpace.ProperSpace.Real

/-!
# Parallel channels with several receivers

Each user splits a power budget over finitely many channels. The payoff is the sum of the rates over
the channels. The rate on a channel depends only on the powers of all users on this channel. If the
rates are continuous and concave in the own power, then the game has an equilibrium.

The main example is interference. Each user has a receiver, and this receiver also hears the other
users. An allocation is an equilibrium if and only if every user fills water over the noise and the
interference at the own receiver. In `PowerAllocation.lean` all users have the same receiver, and
the sum rate is a potential. Here the gains can depend on the receiver, and we use no potential.
-/

namespace GameTheoryLib.Examples.ParallelChannels

@[expose] public section

open Function MathlibExtras

variable {N Q : Type*} [Fintype Q]

/-- Users choose nonnegative powers within their budgets. The number `rate i q x` is the rate of
user `i` on channel `q` if the users have the powers `x` there. The payoff is the total rate. -/
noncomputable def game (P : N → ℝ) (rate : N → Q → (N → ℝ) → ℝ) :
    ConstrainedGame N (fun _ => Q → ℝ) ℝ where
  actions i := {p | (∀ q, 0 ≤ p q) ∧ ∑ q, p q ≤ P i}
  payoff p i := ∑ q, rate i q fun j => p j q

variable [DecidableEq N]

omit [Fintype Q] in
private theorem update_apply_channel (p : N → Q → ℝ) (i : N) (a : Q → ℝ) (q : Q) :
    (fun j => update p i a j q) = update (fun j => p j q) i (a q) :=
  funext fun j => apply_update (fun _ (b : Q → ℝ) => b q) p i a j

/-- **An equilibrium exists** if each rate is continuous, and concave in the own power.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), §8.4, uses
this argument for relays. It is an application of Rosen's existence theorem. -/
theorem exists_isNashEquilibrium [Finite N] {P : N → ℝ} {rate : N → Q → (N → ℝ) → ℝ}
    (hP : ∀ i, 0 ≤ P i) (hcont : ∀ i q, ContinuousOn (rate i q) (Set.Ici 0))
    (hconc : ∀ i q x, 0 ≤ x → ConcaveOn ℝ (Set.Ici 0) fun t => rate i q (update x i t)) :
    ∃ σ, (game P rate).toStrategicGame.IsNashEquilibrium σ := by
  have hv (i : N) : Convex ℝ ((game P rate).actions i) := by
    intro p hp p' hp' a b ha hb hab
    refine ⟨fun q => add_nonneg (mul_nonneg ha (hp.1 q)) (mul_nonneg hb (hp'.1 q)), ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    calc a * ∑ q, p q + b * ∑ q, p' q ≤ a * P i + b * P i := by gcongr; exacts [hp.2, hp'.2]
      _ = P i := by rw [← add_mul, hab, one_mul]
  refine ConstrainedGame.exists_isNashEquilibrium_of_concaveOn
    (fun i => ⟨0, fun _ => le_rfl, by simpa using hP i⟩) (fun i => ?_) (fun i => ?_)
    fun p hp i => ⟨hv i, fun y hy z hz a b ha hb hab => ?_⟩
  · refine (isCompact_Icc (a := (0 : Q → ℝ)) (b := fun _ => P i)).of_isClosed_subset ?_
      fun p hp => ⟨hp.1, fun q =>
        (Finset.single_le_sum (fun q _ => hp.1 q) (Finset.mem_univ q)).trans hp.2⟩
    change IsClosed {p : Q → ℝ | (∀ q, 0 ≤ p q) ∧ ∑ q, p q ≤ P i}
    simp only [Set.ofPred_and, Set.ofPred_forall]
    exact (isClosed_iInter fun q => isClosed_le continuous_const (continuous_apply q)).inter
      (isClosed_le (continuous_finsetSum _ fun q _ => continuous_apply q) continuous_const)
  · exact continuousOn_finsetSum _ fun q _ => (hcont i q).comp
      (Continuous.continuousOn (by fun_prop)) fun p hp j => (hp j (Set.mem_univ j)).1 q
  · change a • ∑ q, rate i q (fun j => update p i y j q) +
      b • ∑ q, rate i q (fun j => update p i z j q) ≤
        ∑ q, rate i q fun j => update p i (a • y + b • z) j q
    simp only [update_apply_channel, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun q _ => (hconc i q (fun j => p j q)
      fun j => (hp j (Set.mem_univ j)).1 q).2 (hy.1 q) (hz.1 q) ha hb hab

/-- If the received power is nonnegative and concave in the own power, then the rate is concave. -/
theorem concaveOn_log_one_add_div {f : ℝ → ℝ} {I : ℝ} (hf : ConcaveOn ℝ (Set.Ici 0) f)
    (h₀ : ∀ t, 0 ≤ t → 0 ≤ f t) (hI : 0 < I) :
    ConcaveOn ℝ (Set.Ici 0) fun t => Real.log (1 + f t / I) := by
  refine ⟨hf.1, fun y hy z hz a b ha hb hab => ?_⟩
  have hy' : 0 < 1 + f y / I := by have := h₀ y hy; positivity
  have hz' : 0 < 1 + f z / I := by have := h₀ z hz; positivity
  refine (strictConcaveOn_log_Ioi.concaveOn.2 hy' hz' ha hb hab).trans (Real.log_le_log ?_ ?_)
  · exact (convex_Ioi (0 : ℝ)) hy' hz' ha hb hab
  · have h := hf.2 hy hz ha hb hab
    simp only [smul_eq_mul] at h ⊢
    calc a * (1 + f y / I) + b * (1 + f z / I) = 1 + (a * f y + b * f z) / I := by
          linear_combination hab
      _ ≤ _ := by gcongr

variable [Fintype N] (h : N → N → Q → ℝ) (s : N → Q → ℝ)

/-- Noise plus the received powers of the other users, at the receiver of user `i` on channel `q`.
The number `h j i q` is the gain from user `j` to this receiver. -/
def interference (i : N) (q : Q) (x : N → ℝ) : ℝ :=
  s i q + ∑ j ∈ Finset.univ.erase i, h j i q * x j

/-- The rate of user `i` on channel `q`. The other users are treated as noise. -/
noncomputable def interferenceRate (i : N) (q : Q) (x : N → ℝ) : ℝ :=
  Real.log (1 + h i i q * x i / interference h s i q x)

variable {h s} {P : N → ℝ}

omit [Fintype Q] in
private theorem interference_update (i : N) (q : Q) (x : N → ℝ) (t : ℝ) :
    interference h s i q (update x i t) = interference h s i q x := by
  unfold interference
  congr 1
  exact Finset.sum_congr rfl fun j hj => by rw [update_of_ne (Finset.ne_of_mem_erase hj)]

omit [Fintype Q] in
/-- Noise plus interference is positive. -/
theorem interference_pos (hh : ∀ i j q, 0 ≤ h i j q) (hs : ∀ i q, 0 < s i q) {x : N → ℝ}
    (hx : 0 ≤ x) (i : N) (q : Q) : 0 < interference h s i q x :=
  add_pos_of_pos_of_nonneg (hs i q) (Finset.sum_nonneg fun j _ => mul_nonneg (hh j i q) (hx j))

omit [Fintype Q] in
/-- The rates are continuous. -/
theorem continuousOn_interferenceRate (hh : ∀ i j q, 0 ≤ h i j q) (hs : ∀ i q, 0 < s i q) (i : N)
    (q : Q) : ContinuousOn (interferenceRate h s i q) (Set.Ici 0) := by
  have hc : Continuous (interference h s i q) := by unfold interference; fun_prop
  refine ContinuousOn.log (continuousOn_const.add
    (ContinuousOn.div (by fun_prop) hc.continuousOn fun x hx =>
      (interference_pos hh hs hx i q).ne')) fun x hx => ?_
  have h₁ := interference_pos hh hs hx i q
  have h₂ := mul_nonneg (hh i i q) (hx i)
  positivity

omit [Fintype Q] in
/-- The rates are concave in the own power. -/
theorem concaveOn_interferenceRate (hh : ∀ i j q, 0 ≤ h i j q) (hs : ∀ i q, 0 < s i q) (i : N)
    (q : Q) {x : N → ℝ} (hx : 0 ≤ x) :
    ConcaveOn ℝ (Set.Ici 0) fun t => interferenceRate h s i q (update x i t) := by
  simp only [interferenceRate, interference_update, update_self]
  exact concaveOn_log_one_add_div ((concaveOn_id (convex_Ici 0)).smul (hh i i q))
    (fun t ht => mul_nonneg (hh i i q) ht) (interference_pos hh hs hx i q)

/-- **Interference games have an equilibrium.** The gains can be zero.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), §8.4.3,
which refers to Chung et al. (2003) and to Luo and Pang (2006). -/
theorem exists_isNashEquilibrium_interferenceRate (hh : ∀ i j q, 0 ≤ h i j q)
    (hs : ∀ i q, 0 < s i q) (hP : ∀ i, 0 ≤ P i) :
    ∃ σ, (game P (interferenceRate h s)).toStrategicGame.IsNashEquilibrium σ :=
  exists_isNashEquilibrium hP (continuousOn_interferenceRate hh hs)
    fun i q _ hx => concaveOn_interferenceRate hh hs i q hx

/-- **The best response is water-filling.** User `i` raises the noise plus interference, divided by
the own gain `h i i q`, to a common level and spends the whole budget.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011),
§8.2.1.1, for one receiver. -/
theorem isBestResponse_iff_waterFill [Nonempty Q] (hh : ∀ i j q, 0 ≤ h i j q)
    (hd : ∀ i q, 0 < h i i q) (hs : ∀ i q, 0 < s i q) (hP : ∀ i, 0 < P i)
    (σ : (game P (interferenceRate h s)).toStrategicGame.Profile) (i : N)
    (a : (game P (interferenceRate h s)).actions i) :
    (game P (interferenceRate h s)).toStrategicGame.IsBestResponse σ i a ↔
      ∃ ν, a.val = waterFill (fun q => interference h s i q (fun j => (σ j).val q) / h i i q) ν ∧
        ∑ q, a.val q = P i := by
  rw [ConstrainedGame.isBestResponse_iff_isMaxOn]
  have hI (q : Q) := interference_pos hh hs (x := fun j => (σ j).val q)
    (fun j => (σ j).property.1 q) i q
  rw [← isMaxOn_sum_log_iff_exists (fun q => div_pos (hI q) (hd i q)) (hP i)
    a.property.1 a.property.2]
  -- The two objectives differ by a constant.
  let c : ℝ := ∑ q, Real.log (h i i q / interference h s i q fun j => (σ j).val q)
  have hobj {b : Q → ℝ} (hb : b ∈ (game P (interferenceRate h s)).actions i) :
      (game P (interferenceRate h s)).ownPayoff
          ((game P (interferenceRate h s)).profileEquiv σ).val i b =
        ∑ q, Real.log (interference h s i q (fun j => (σ j).val q) / h i i q + b q) + c := by
    change ∑ q, interferenceRate h s i q (fun j => update (fun j => (σ j).val) i b j q) = _
    simp only [update_apply_channel, interferenceRate, interference_update, update_self]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    have h₁ := hI q
    have h₂ := hd i q
    have h₃ := hb.1 q
    rw [← Real.log_mul (by positivity) (by positivity)]
    congr 1
    field_simp
  simp only [isMaxOn_iff]
  refine forall₂_congr fun b hb => ?_
  rw [hobj hb, hobj a.property, add_le_add_iff_right]

/-- **At an equilibrium every user fills water.** User `i` raises the noise plus interference,
divided by the own gain `h i i q`, to a common level and spends the whole budget.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011),
§8.2.1.1, for one receiver. -/
theorem isNashEquilibrium_iff_waterFill [Nonempty Q] (hh : ∀ i j q, 0 ≤ h i j q)
    (hd : ∀ i q, 0 < h i i q) (hs : ∀ i q, 0 < s i q) (hP : ∀ i, 0 < P i)
    (σ : (game P (interferenceRate h s)).toStrategicGame.Profile) :
    (game P (interferenceRate h s)).toStrategicGame.IsNashEquilibrium σ ↔
      ∀ i, ∃ ν, (σ i).val =
        waterFill (fun q => interference h s i q (fun j => (σ j).val q) / h i i q) ν ∧
          ∑ q, (σ i).val q = P i :=
  StrategicGame.isNashEquilibrium_iff_isBestResponse.trans
    (forall_congr' fun i => isBestResponse_iff_waterFill hh hd hs hP σ i (σ i))

end

end GameTheoryLib.Examples.ParallelChannels
