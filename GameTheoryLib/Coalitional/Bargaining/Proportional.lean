module

public import GameTheoryLib.Coalitional.Bargaining.KalaiSmorodinsky

import Mathlib.Algebra.Order.Field.Pi
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Proportional solutions of bargaining games

A proportional solution fixes the ratios of the gains in advance, and then makes the gains as large
as possible. With equal ratios, all players gain the same.

If there are more alternatives, then nobody loses at a proportional solution. For games with
disagreement point zero in which the players can give up a part of their gains, the proportional
solutions are the only weakly efficient and homogeneous solution concepts with this property at
which everybody gains.

The textbook proves this for two players. Here the number of players is arbitrary. The upper bound
in the proof uses a hyperplane that supports the set of alternatives at the proportional solution.
-/

open Filter Set
open scoped Topology

namespace GameTheoryLib

namespace BargainingGame

variable {N : Type*}

@[expose] public section

/-- No other agreement is better for everybody.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed., 2020), Definition 16.9. -/
def IsWeaklyEfficient (G : BargainingGame N) (x : N → ℝ) : Prop :=
  ∀ y ∈ G.alternatives, ¬ ∀ i, x i < y i

/-- An efficient agreement is weakly efficient. -/
theorem IsEfficient.isWeaklyEfficient [Nonempty N] {G : BargainingGame N} {x : N → ℝ}
    (h : G.IsEfficient x) : G.IsWeaklyEfficient x := fun y hy hlt => by
  have i := Classical.arbitrary N
  exact (hlt i).ne' (congrFun (h y hy fun i => (hlt i).le) i)

/-- **Weights at a weakly efficient point** of a convex set. The point maximizes a weighted sum of
the coordinates, with weights that are nonnegative and not all zero. -/
theorem exists_weights_of_convex [Fintype N] {A : Set (N → ℝ)} (hA : Convex ℝ A) {x : N → ℝ}
    (hx : x ∈ A) (h : ∀ y ∈ A, ¬ ∀ i, x i < y i) :
    ∃ q : N → ℝ, 0 ≤ q ∧ q ≠ 0 ∧ ∀ y ∈ A, ∑ i, q i * y i ≤ ∑ i, q i * x i := by
  classical
  have hO : {y : N → ℝ | ∀ i, x i < y i} = Set.univ.pi fun i => Ioi (x i) := by
    ext y
    simp
  obtain ⟨f, u, hf, hu⟩ := geometric_hahn_banach_open
    (s := {y : N → ℝ | ∀ i, x i < y i}) (t := A)
    (hO ▸ convex_pi fun i _ => convex_Ioi (x i))
    (hO ▸ isOpen_set_pi Set.finite_univ fun i _ => isOpen_Ioi) hA
    (Set.disjoint_left.2 fun y hy hy' => h y hy' hy)
  have hsum (y : N → ℝ) : ∑ i, -f (Pi.single i 1) * y i = -f y := by
    conv_rhs => rw [← Finset.univ_sum_single y, map_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : Pi.single i (y i) = y i • (Pi.single i 1 : N → ℝ) := by
      rw [← Pi.single_smul, smul_eq_mul, mul_one]
    rw [this, map_smul, smul_eq_mul]
    ring
  have hxu : f x ≤ u := by
    have hlim : Tendsto (fun t : ℝ => f (x + fun _ => t)) (𝓝[>] 0) (𝓝 (f x)) := by
      have : ContinuousAt (fun t : ℝ => f (x + fun _ => t)) 0 := by fun_prop
      have := this.tendsto
      rw [show (x + fun _ => (0 : ℝ)) = x from add_zero x] at this
      exact this.mono_left nhdsWithin_le_nhds
    refine le_of_tendsto hlim ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (hf _ fun i => lt_add_of_pos_right _ ht).le
  refine ⟨fun i => -f (Pi.single i 1), fun i => ?_, fun h0 => ?_, fun y hy => ?_⟩
  · -- Otherwise a large payoff of player `i` would be on the wrong side.
    by_contra! hi
    have hi : 0 < f (Pi.single i 1) := by simpa using hi
    set t := (u - f (x + 1)) / f (Pi.single i 1)
    have hx1 : f (x + 1) < u := hf _ fun i => lt_add_one _
    have ht : 0 ≤ t := div_nonneg (sub_pos.2 hx1).le hi.le
    have := hf (x + 1 + t • Pi.single i 1) fun j => by
      have : 0 ≤ (Pi.single i 1 : N → ℝ) j := by
        rw [Pi.single_apply]
        split <;> norm_num
      have := mul_nonneg ht this
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply]
      linarith
    rw [map_add, map_smul, smul_eq_mul, div_mul_cancel₀ _ hi.ne'] at this
    linarith
  · have h1 := hsum (x + 1)
    have h2 := hsum x
    simp only [funext_iff, Pi.zero_apply] at h0
    simp only [h0, zero_mul, Finset.sum_const_zero] at h1 h2
    have := hf (x + 1) fun i => lt_add_one _
    have := hu x hx
    linarith
  · rw [hsum, hsum]
    linarith [hu y hy]

/-- **Weights at a weakly efficient agreement.** It maximizes a weighted sum of the payoffs, with
weights that are nonnegative and not all zero. -/
theorem IsWeaklyEfficient.exists_weights [Fintype N] {G : BargainingGame N} {x : N → ℝ}
    (hx : x ∈ G.alternatives) (h : G.IsWeaklyEfficient x) :
    ∃ q : N → ℝ, 0 ≤ q ∧ q ≠ 0 ∧ ∀ y ∈ G.alternatives, ∑ i, q i * y i ≤ ∑ i, q i * x i :=
  exists_weights_of_convex G.convex hx h

/-- The largest `t` such that the players can gain `t` times the vector `p`. -/
noncomputable def maxGain (G : BargainingGame N) (p : N → ℝ) : ℝ :=
  sSup {t | G.disagreement + t • p ∈ G.alternatives}

/-- The **proportional solution**: the gains have the ratios of the vector `p`, and are as large as
possible.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed., 2020), §16.8, where it is called `λ_α`
for two players and the angle `α` of the vector `p`. -/
noncomputable def proportional (G : BargainingGame N) (p : N → ℝ) : N → ℝ :=
  G.disagreement + G.maxGain p • p

theorem proportional_apply (G : BargainingGame N) (p : N → ℝ) (i : N) :
    G.proportional p i = G.disagreement i + G.maxGain p * p i := rfl

variable [Nonempty N] {G : BargainingGame N} {p : N → ℝ}

theorem maxGain_isGreatest (G : BargainingGame N) (hp : ∀ i, 0 < p i) :
    IsGreatest {t | G.disagreement + t • p ∈ G.alternatives} (G.maxGain p) := by
  have i := Classical.arbitrary N
  have hclosed : IsClosed {t : ℝ | G.disagreement + t • p ∈ G.alternatives} :=
    G.isCompact.isClosed.preimage (by fun_prop)
  have hbdd : BddAbove {t : ℝ | G.disagreement + t • p ∈ G.alternatives} := by
    refine ⟨(G.utopia i - G.disagreement i) / p i, fun t ht => ?_⟩
    rw [le_div_iff₀ (hp i)]
    have := le_utopia ht i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this
    linarith
  exact ⟨hclosed.csSup_mem ⟨0, by simp [G.disagreement_mem]⟩ hbdd, fun t ht => le_csSup hbdd ht⟩

theorem proportional_mem (G : BargainingGame N) (hp : ∀ i, 0 < p i) :
    G.proportional p ∈ G.alternatives := (G.maxGain_isGreatest hp).1

theorem maxGain_eq (hp : ∀ i, 0 < p i) {t : ℝ} (h : G.disagreement + t • p ∈ G.alternatives)
    (h' : ∀ s, G.disagreement + s • p ∈ G.alternatives → s ≤ t) : G.maxGain p = t :=
  (G.maxGain_isGreatest hp).unique ⟨h, h'⟩

/-- If some agreement is better than `x` for everybody, then `x` can be improved a little in the
direction `p`. -/
private theorem exists_pos_add_smul_le [Finite N] (hp : ∀ i, 0 < p i) {x y : N → ℝ}
    (h : ∀ i, x i < y i) : ∃ t : ℝ, 0 < t ∧ x + t • p ≤ y := by
  obtain ⟨i, hi⟩ := Finite.exists_min fun i => (y i - x i) / p i
  refine ⟨_, div_pos (sub_pos.2 (h i)) (hp i), fun j => ?_⟩
  have := (le_div_iff₀ (hp j)).1 (hi j)
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linarith

theorem maxGain_pos [Finite N] (hG : G.IsComprehensive) (hp : ∀ i, 0 < p i) :
    0 < G.maxGain p := by
  obtain ⟨x, hx, hlt⟩ := G.exists_lt
  obtain ⟨t, ht, hle⟩ := exists_pos_add_smul_le hp hlt
  exact ht.trans_le ((G.maxGain_isGreatest hp).2 ((hG x hx).2 _
    (le_add_of_nonneg_right fun i => mul_nonneg ht.le (hp i).le) hle))

/-- Everybody gains at a proportional solution.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed., 2020), Exercise 16.23. -/
theorem disagreement_lt_proportional [Finite N] (hG : G.IsComprehensive) (hp : ∀ i, 0 < p i)
    (i : N) : G.disagreement i < G.proportional p i :=
  lt_add_of_pos_right _ (mul_pos (maxGain_pos hG hp) (hp i))

/-- A proportional solution is weakly efficient.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed., 2020), Exercise 16.23. -/
theorem isWeaklyEfficient_proportional [Finite N] (hG : G.IsComprehensive) (hp : ∀ i, 0 < p i) :
    G.IsWeaklyEfficient (G.proportional p) := by
  intro y hy hlt
  obtain ⟨t, ht, hle⟩ := exists_pos_add_smul_le hp hlt
  have heq : G.disagreement + (G.maxGain p + t) • p = G.proportional p + t • p := by
    rw [proportional, add_smul, add_assoc]
  have hmem : G.disagreement + (G.maxGain p + t) • p ∈ G.alternatives := by
    refine (hG y hy).2 _ (le_add_of_nonneg_right fun i => ?_) (heq ▸ hle)
    exact mul_nonneg (add_pos (maxGain_pos hG hp) ht).le (hp i).le
  linarith [(G.maxGain_isGreatest hp).2 hmem]

/-- More alternatives hurt nobody at a proportional solution.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed., 2020), Definition 16.27 and Exercise
16.23. -/
theorem proportional_mono {H : BargainingGame N} (hp : ∀ i, 0 < p i)
    (hd : G.disagreement = H.disagreement) (hsub : G.alternatives ⊆ H.alternatives) :
    G.proportional p ≤ H.proportional p := by
  have hle : G.maxGain p ≤ H.maxGain p :=
    (H.maxGain_isGreatest hp).2 (mem_ofPred_eq ▸ hd ▸ hsub (G.proportional_mem hp))
  intro i
  rw [proportional_apply, proportional_apply, hd]
  have := (hp i).le
  gcongr

/-- A proportional solution does not depend on the origins of the utilities, and not on the unit if
all players have the same one.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed., 2020), Definition 16.29 and Exercise
16.23. -/
theorem proportional_rescale (G : BargainingGame N) (hp : ∀ i, 0 < p i) {c : ℝ} (hc : 0 < c)
    (b : N → ℝ) :
    (G.rescale (fun _ => c) b fun _ => hc).proportional p = c • G.proportional p + b := by
  have hpoint (t : ℝ) : (G.rescale (fun _ => c) b fun _ => hc).disagreement + (c * t) • p =
      (fun _ => c) * (G.disagreement + t • p) + b := by
    funext i
    simp only [rescale, Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hinj : Function.Injective fun x : N → ℝ => (fun _ => c) * x + b := fun x y hxy =>
    funext fun i => mul_left_cancel₀ hc.ne' (add_right_cancel (congrFun hxy i))
  have : (G.rescale (fun _ => c) b fun _ => hc).maxGain p = c * G.maxGain p := by
    refine maxGain_eq hp (hpoint _ ▸ mem_image_of_mem _ (G.proportional_mem hp)) fun s hs => ?_
    rw [show s = c * (s / c) by field_simp, hpoint] at hs
    rw [← div_le_iff₀' hc]
    exact (G.maxGain_isGreatest hp).2 (hinj.mem_set_image.1 hs)
  rw [proportional, this, hpoint]
  rfl

omit [Nonempty N] in
/-- With equal ratios, everybody gains the same.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed., 2020), Exercise 16.23. -/
theorem proportional_one_sub_eq (G : BargainingGame N) (i j : N) :
    G.proportional 1 i - G.disagreement i = G.proportional 1 j - G.disagreement j := by
  simp [proportional_apply]

end

section Characterization

variable [Fintype N]

/-- The payoff vectors between `0` and `u` for which the sum with weights `q` is at most `h`. -/
private noncomputable def cut (q u : N → ℝ) (h : ℝ) (hq : ∀ i, 0 < q i) (hu : ∀ i, 0 < u i)
    (hh : 0 < h) : BargainingGame N where
  alternatives := Icc 0 u ∩ {x | ∑ i, q i * x i ≤ h}
  disagreement := 0
  isCompact := (isCompact_Icc (a := (0 : N → ℝ)) (b := u)).inter_right
    (isClosed_le (f := fun x : N → ℝ => ∑ i, q i * x i) (by fun_prop) continuous_const)
  convex := by
    refine (convex_Icc (0 : N → ℝ) u).inter ?_
    intro x hx y hy s t hs ht hst
    simp only [mem_ofPred_eq] at hx hy ⊢
    calc ∑ i, q i * (s • x + t • y) i = s * ∑ i, q i * x i + t * ∑ i, q i * y i := by
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
            ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ => by ring
      _ ≤ s * h + t * h := by gcongr
      _ = h := by rw [← add_mul, hst, one_mul]
  disagreement_mem := ⟨⟨le_rfl, fun i => (hu i).le⟩, by simpa using hh.le⟩
  exists_lt := by
    have hs : 0 ≤ ∑ i, q i * u i := Finset.sum_nonneg fun i _ => (mul_pos (hq i) (hu i)).le
    have hpos : 0 < h + ∑ i, q i * u i := by linarith
    set t := h / (h + ∑ i, q i * u i) with ht
    have ht0 : 0 < t := div_pos hh hpos
    have ht1 : t ≤ 1 := (div_le_one hpos).2 (by linarith)
    refine ⟨t • u, ⟨⟨fun i => (mul_pos ht0 (hu i)).le, fun i => ?_⟩, ?_⟩,
      fun i => mul_pos ht0 (hu i)⟩
    · exact mul_le_of_le_one_left (hu i).le ht1
    · calc ∑ i, q i * (t • u) i = t * ∑ i, q i * u i := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ => by
              rw [Pi.smul_apply, smul_eq_mul]
              ring
        _ ≤ t * (h + ∑ i, q i * u i) := by gcongr; linarith
        _ = h := div_mul_cancel₀ _ hpos.ne'

variable {q u : N → ℝ} {h : ℝ} {hq : ∀ i, 0 < q i} {hu : ∀ i, 0 < u i} {hh : 0 < h}

private theorem cut_isComprehensive : (cut q u h hq hu hh).IsComprehensive := by
  rintro x ⟨⟨h0, hxu⟩, hx⟩
  exact ⟨h0, fun y hy hyx => ⟨⟨hy, hyx.trans hxu⟩, (Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (hyx i) (hq i).le).trans hx⟩⟩

/-- A weakly efficient point that does not touch the upper bounds uses up the whole sum. -/
private theorem sum_eq_of_isWeaklyEfficient [Nonempty N] {x : N → ℝ}
    (hx : x ∈ (cut q u h hq hu hh).alternatives)
    (heff : (cut q u h hq hu hh).IsWeaklyEfficient x) (hlt : ∀ i, x i < u i) :
    ∑ i, q i * x i = h := by
  refine le_antisymm hx.2 (le_of_not_gt fun hsum => ?_)
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, (∀ i, x i + t < u i) ∧ ∑ i, q i * (x i + t) < h := by
    refine nhdsWithin_le_nhds ((eventually_all.2 fun i => ?_).and ?_)
    · exact ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simpa using hlt i)
    · exact ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simpa using hsum)
  obtain ⟨t, ⟨h₁, h₂⟩, ht⟩ := (hev.and self_mem_nhdsWithin).exists
  have ht : 0 < t := ht
  exact heff (fun i => x i + t)
    ⟨⟨fun i => add_nonneg (hx.1.1 i) ht.le, fun i => (h₁ i).le⟩, h₂.le⟩
    fun i => lt_add_of_pos_right _ ht

/-- Two such points are equal if one of them is at least as good for everybody. -/
private theorem eq_of_le_of_sum_eq {x y : N → ℝ} (hq : ∀ i, 0 < q i) (hle : x ≤ y)
    (hsum : ∑ i, q i * x i = ∑ i, q i * y i) : x = y := by
  have := (Finset.sum_eq_sum_iff_of_le fun i _ =>
    mul_le_mul_of_nonneg_left (hle i) (hq i).le).1 hsum
  exact funext fun i => mul_left_cancel₀ (hq i).ne' (this i (Finset.mem_univ i))

@[expose] public section

/-- Four properties of a solution concept `φ` for the games with disagreement point zero in which
the players can give up a part of their gains: weak efficiency, homogeneity, strict individual
rationality, and full monotonicity.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed., 2020), Definitions 16.11, 16.27, 16.29,
and 16.30. -/
structure SatisfiesKalaiAxioms (φ : BargainingGame N → N → ℝ) : Prop where
  mem (G : BargainingGame N) : G.IsComprehensive → G.disagreement = 0 → φ G ∈ G.alternatives
  weaklyEfficient (G : BargainingGame N) : G.IsComprehensive → G.disagreement = 0 →
    G.IsWeaklyEfficient (φ G)
  homogeneous (G : BargainingGame N) (c : ℝ) (hc : 0 < c) : G.IsComprehensive →
    G.disagreement = 0 → φ (G.rescale (fun _ => c) 0 fun _ => hc) = c • φ G
  pos (G : BargainingGame N) : G.IsComprehensive → G.disagreement = 0 → ∀ i, 0 < φ G i
  mono (G H : BargainingGame N) : G.IsComprehensive → G.disagreement = 0 → H.IsComprehensive →
    H.disagreement = 0 → G.alternatives ⊆ H.alternatives → φ G ≤ φ H

end

variable [Nonempty N] {φ : BargainingGame N → N → ℝ} {G : BargainingGame N}

/-- The lower bound: `y` is the solution of the game of dividing one unit. -/
private theorem proportional_le (hφ : SatisfiesKalaiAxioms φ) {y : N → ℝ} (hy : ∀ i, 0 < y i)
    (hy' : φ (cut 1 2 1 (fun _ => one_pos) (fun _ => two_pos) one_pos) = y)
    (hsum : ∑ i, y i = 1) (hG : G.IsComprehensive) (hd : G.disagreement = 0) :
    G.proportional y ≤ φ G := by
  intro i
  have hT := maxGain_pos hG hy
  have hz := G.proportional_mem hy
  have key (r : ℝ) (hr : 1 < r) : G.proportional y i ≤ φ G i * r := by
    have hr0 : 0 < r := one_pos.trans hr
    -- In this smaller game, only `y` is weakly efficient and not better than `y` for anybody.
    set V := cut (1 : N → ℝ) (fun i => min (r * y i) 2) 1 (fun _ => one_pos)
      (fun i => lt_min (mul_pos hr0 (hy i)) two_pos) one_pos with hV
    have hVcomp : V.IsComprehensive := cut_isComprehensive
    have hle : φ V ≤ y := hy' ▸ hφ.mono _ _ hVcomp rfl cut_isComprehensive rfl
      fun x hx => ⟨⟨hx.1.1, fun i => (hx.1.2 i).trans (min_le_right _ _)⟩, hx.2⟩
    have hy1 (i : N) : y i ≤ 1 := hsum ▸ Finset.single_le_sum (fun i _ => (hy i).le)
      (Finset.mem_univ i)
    have hφV : φ V = y := by
      refine eq_of_le_of_sum_eq (q := 1) (fun _ => one_pos) hle ?_
      rw [sum_eq_of_isWeaklyEfficient (hφ.mem V hVcomp rfl) (hφ.weaklyEfficient V hVcomp rfl)
        fun i => (hle i).trans_lt (lt_min (lt_mul_of_one_lt_left (hy i) hr)
          ((hy1 i).trans_lt one_lt_two))]
      simpa using hsum.symm
    have hc : 0 < G.maxGain y / r := div_pos hT hr0
    have hsub : (V.rescale (fun _ => G.maxGain y / r) 0 fun _ => hc).alternatives ⊆
        G.alternatives := by
      rintro _ ⟨x, hx, rfl⟩
      refine (hG _ hz).2 _ (fun i => ?_) fun i => ?_
      · simpa [hd] using mul_nonneg hc.le (hx.1.1 i)
      · have := mul_le_mul_of_nonneg_left ((hx.1.2 i).trans (min_le_left _ _)) hc.le
        have heq : G.maxGain y / r * (r * y i) = G.maxGain y * y i := by field_simp
        simpa [hd, proportional_apply] using heq ▸ this
    have := hφ.mono _ _ (hVcomp.rescale _ _ _) (by simp [rescale, hV, cut]) hG hd hsub i
    rw [hφ.homogeneous V _ hc hVcomp rfl, hφV, Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div,
      div_le_iff₀ hr0] at this
    simpa [proportional_apply, hd] using this
  have hlim : Tendsto (fun r : ℝ => φ G i * r) (𝓝[>] 1) (𝓝 (φ G i)) := by
    have : ContinuousAt (fun r : ℝ => φ G i * r) 1 := by fun_prop
    have := this.tendsto
    rw [mul_one] at this
    exact this.mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto hlim (by filter_upwards [self_mem_nhdsWithin] with r hr using key r hr)

omit [Fintype N] in
/-- The upper bound: enlarge the game to all payoff vectors below a hyperplane. -/
private theorem le_proportional [Finite N] (hφ : SatisfiesKalaiAxioms φ) {y : N → ℝ}
    (hy : ∀ i, 0 < y i)
    (hlow : ∀ G : BargainingGame N, G.IsComprehensive → G.disagreement = 0 →
      G.proportional y ≤ φ G)
    (hG : G.IsComprehensive) (hd : G.disagreement = 0) : φ G ≤ G.proportional y := by
  let := Fintype.ofFinite N
  have hz := G.proportional_mem hy
  have hT := maxGain_pos hG hy
  have hzT (i : N) : G.proportional y i = G.maxGain y * y i := by simp [proportional_apply, hd]
  obtain ⟨q, hq, hq0, hqz⟩ := (isWeaklyEfficient_proportional hG hy).exists_weights hz
  have hqy : 0 < ∑ i, q i * y i := by
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hq0
    exact Finset.sum_pos' (fun i _ => mul_nonneg (hq i) (hy i).le)
      ⟨j, Finset.mem_univ j, mul_pos (lt_of_le_of_ne (hq j) (Ne.symm hj)) (hy j)⟩
  have hu (i : N) : 0 ≤ G.utopia i := by
    have := (G.disagreement_lt_utopia i).le
    rwa [hd] at this
  set B := ∑ i, G.utopia i
  have hB : 0 ≤ B := Finset.sum_nonneg fun i _ => hu i
  have hqzT : ∑ i, q i * G.proportional y i = G.maxGain y * ∑ i, q i * y i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [hzT]; ring
  intro i
  have key (δ : ℝ) (hδ : 0 < δ) :
      φ G i ≤ (G.maxGain y + δ * (B / ∑ i, q i * y i)) * y i := by
    set h := G.maxGain y * ∑ i, q i * y i + δ * B with hh
    have hpos : 0 < h := add_pos_of_pos_of_nonneg (mul_pos hT hqy) (mul_nonneg hδ.le hB)
    have hq' (i : N) : 0 < q i + δ := add_pos_of_nonneg_of_pos (hq i) hδ
    have hu' (i : N) : 0 < h / (q i + δ) + 1 := add_pos (div_pos hpos (hq' i)) one_pos
    set H := cut (fun i => q i + δ) (fun i => h / (q i + δ) + 1) h hq' hu' hpos
    have hHcomp : H.IsComprehensive := cut_isComprehensive
    have hbound {x : N → ℝ} (h0 : 0 ≤ x) (hx : ∑ i, (q i + δ) * x i ≤ h) (i : N) :
        x i < h / (q i + δ) + 1 := by
      have := (Finset.single_le_sum (fun i _ => mul_nonneg (hq' i).le (h0 i))
        (Finset.mem_univ i)).trans hx
      rw [← le_div_iff₀' (hq' i)] at this
      linarith
    have hsub : G.alternatives ⊆ H.alternatives := by
      intro x hx
      have h0 : 0 ≤ x := hd ▸ (hG x hx).1
      have hsum : ∑ i, (q i + δ) * x i ≤ h := by
        have h₁ := hqz x hx
        rw [hqzT] at h₁
        have h₂ : ∑ i, x i ≤ B := Finset.sum_le_sum fun i _ => le_utopia hx i
        simp only [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
        linarith [mul_le_mul_of_nonneg_left h₂ hδ.le]
      exact ⟨⟨h0, fun i => (hbound h0 hsum i).le⟩, hsum⟩
    have hsum {x : N → ℝ} (hx : x ∈ H.alternatives) (heff : H.IsWeaklyEfficient x) :
        ∑ i, (q i + δ) * x i = h :=
      sum_eq_of_isWeaklyEfficient hx heff (hbound hx.1.1 hx.2)
    have hHz := hsum (H.proportional_mem hy) (isWeaklyEfficient_proportional hHcomp hy)
    have hφH : H.proportional y = φ H := eq_of_le_of_sum_eq hq' (hlow H hHcomp rfl)
      (hHz.trans (hsum (hφ.mem H hHcomp rfl) (hφ.weaklyEfficient H hHcomp rfl)).symm)
    have hval (i : N) : H.proportional y i = H.maxGain y * y i := zero_add _
    have hTH : H.maxGain y ≤ G.maxGain y + δ * (B / ∑ i, q i * y i) := by
      have h₁ : H.maxGain y * ∑ i, q i * y i ≤ h := by
        rw [← hHz, Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        rw [hval]
        have := mul_nonneg hδ.le (mul_pos (maxGain_pos hHcomp hy) (hy i)).le
        linarith
      rw [← le_div_iff₀ hqy] at h₁
      refine h₁.trans_eq ?_
      rw [hh]
      field_simp
    calc φ G i ≤ φ H i := hφ.mono G H hG hd hHcomp rfl hsub i
      _ = H.maxGain y * y i := by rw [← hφH, hval]
      _ ≤ _ := mul_le_mul_of_nonneg_right hTH (hy i).le
  have hlim : Tendsto (fun δ : ℝ => (G.maxGain y + δ * (B / ∑ i, q i * y i)) * y i) (𝓝[>] 0)
      (𝓝 (G.proportional y i)) := by
    have : ContinuousAt (fun δ : ℝ => (G.maxGain y + δ * (B / ∑ i, q i * y i)) * y i) 0 := by
      fun_prop
    have := this.tendsto
    rw [zero_mul, add_zero, ← hzT] at this
    exact this.mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto hlim (by filter_upwards [self_mem_nhdsWithin] with δ hδ using key δ hδ)

omit [Fintype N] in
/-- **Kalai's theorem on proportional solutions.** Consider the games with disagreement point zero
in which the players can give up a part of their gains. A solution concept is weakly efficient,
homogeneous, monotone in the set of alternatives, and gives everybody a gain, exactly if it is a
proportional solution.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed., 2020), Theorem 16.31 and Exercise 16.23
(two players). -/
public theorem satisfiesKalaiAxioms_iff [Finite N] :
    SatisfiesKalaiAxioms φ ↔ ∃ p : N → ℝ, (∀ i, 0 < p i) ∧
      ∀ G : BargainingGame N, G.IsComprehensive → G.disagreement = 0 →
        φ G = G.proportional p := by
  constructor
  · intro hφ
    let := Fintype.ofFinite N
    set D : BargainingGame N := cut 1 2 1 (fun _ => one_pos) (fun _ => two_pos) one_pos
    have hD : D.IsComprehensive := cut_isComprehensive
    have hmem := hφ.mem D hD rfl
    have hsum : ∑ i, φ D i = 1 := by
      have := sum_eq_of_isWeaklyEfficient hmem (hφ.weaklyEfficient D hD rfl) fun i => by
        have h := (Finset.single_le_sum (fun i _ => mul_nonneg zero_le_one (hmem.1.1 i))
          (Finset.mem_univ i)).trans hmem.2
        have h : φ D i ≤ 1 := by simpa using h
        exact h.trans_lt one_lt_two
      simpa using this
    have hpos := hφ.pos D hD rfl
    exact ⟨φ D, hpos, fun G hG hd => le_antisymm
      (le_proportional hφ hpos (fun G hG hd => proportional_le hφ hpos rfl hsum hG hd) hG hd)
      (proportional_le hφ hpos rfl hsum hG hd)⟩
  · rintro ⟨p, hp, h⟩
    refine ⟨fun G hG hd => h G hG hd ▸ G.proportional_mem hp,
      fun G hG hd => h G hG hd ▸ isWeaklyEfficient_proportional hG hp,
      fun G c hc hG hd => ?_, fun G hG hd i => ?_, fun G H hG hd hH hd' hsub => ?_⟩
    · rw [h _ (hG.rescale _ _ _) (by simp [rescale, hd]), h G hG hd, proportional_rescale G hp hc,
        add_zero]
    · have := disagreement_lt_proportional hG hp i
      rwa [hd, ← h G hG hd] at this
    · rw [h G hG hd, h H hH hd']
      exact proportional_mono hp (hd.trans hd'.symm) hsub

end Characterization

end BargainingGame

end GameTheoryLib
