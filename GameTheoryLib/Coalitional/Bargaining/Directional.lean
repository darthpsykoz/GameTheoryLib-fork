module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs

import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Bargaining with an uncertain disagreement point

The players know what they can share, but they do not know yet what happens without an agreement.
They can wait until they know it, or they can agree now, with the expected disagreement point. If
all of them always prefer to agree now, then the solution is concave in the disagreement point.

We fix the set of feasible payoffs. The directional solutions go from the disagreement point in a
fixed direction until they reach the boundary. They are concave in the disagreement point, and we
show that there are no other such solutions. This is a theorem of Chun and Thomson.

The idea of the proof is as follows. Look at a boundary point `x` where a ball inside the set
touches the boundary. Compare the gains with the distance to the tangent plane at `x`. The largest
ratios give one direction, and by concavity they are almost reached together near `x`. If the
disagreement point moves away from the agreement, then the agreement does not change. So the same
ratios hold for all disagreement points.
-/

open Set Filter Topology

namespace GameTheoryLib

namespace Bargaining

public section

variable {N : Type*}

/-- A set of feasible payoffs for bargaining with a variable disagreement point. It is closed and
convex, and it is not the whole space. If the players give up payoffs, then the result is feasible,
and then everybody can gain.

Reference: Thomson, *Cooperative Models of Bargaining* (1994), §5.2. The last condition is there not
assumed. -/
structure IsFeasibleSet (S : Set (N → ℝ)) : Prop where
  isClosed : IsClosed S
  convex : Convex ℝ S
  nonempty : S.Nonempty
  ne_univ : S ≠ univ
  mem_interior : ∀ x ∈ S, ∀ y ≤ x, y ≠ x → y ∈ interior S

/-- The solution `f` gives each disagreement point `d` in the interior of `S` a feasible agreement.
It is not worse than `d` for anybody, and no feasible payoffs are better for everybody. -/
@[expose] def IsAgreementRule (S : Set (N → ℝ)) (f : (N → ℝ) → N → ℝ) : Prop :=
  ∀ d ∈ interior S, f d ∈ S ∧ d ≤ f d ∧ ¬ ∃ y ∈ S, ∀ i, f d i < y i

/-- **Disagreement point concavity.** Everybody prefers to agree now, with the expected
disagreement point, instead of waiting until the disagreement point is known.

Reference: Thomson, *Cooperative Models of Bargaining* (1994), §5.2. -/
@[expose] def IsDisagreementConcave (S : Set (N → ℝ)) (f : (N → ℝ) → N → ℝ) : Prop :=
  ∀ i, ConcaveOn ℝ (interior S) fun d => f d i

/-- The **directional solution** goes from the disagreement point as far as possible in the
direction `δ`.

Reference: Thomson, *Cooperative Models of Bargaining* (1994), §5.2. -/
@[expose] noncomputable def directional (S : Set (N → ℝ)) (δ d : N → ℝ) : N → ℝ :=
  d + sSup {t : ℝ | d + t • δ ∈ S} • δ

namespace IsFeasibleSet

variable {S : Set (N → ℝ)} {f : (N → ℝ) → N → ℝ}

theorem mem_of_le (hS : IsFeasibleSet S) {x y : N → ℝ} (hx : x ∈ S) (h : y ≤ x) : y ∈ S := by
  by_cases he : y = x
  · exact he ▸ hx
  · exact interior_subset (hS.mem_interior x hx y h he)

theorem nonempty_players (hS : IsFeasibleSet S) : Nonempty N := by
  by_contra h
  have := not_nonempty_iff.1 h
  obtain ⟨x, hx⟩ := hS.nonempty
  exact hS.ne_univ (eq_univ_of_forall fun y => Subsingleton.elim x y ▸ hx)

/-- The interior points are the feasible points such that everybody can gain. -/
theorem mem_interior_iff [Finite N] (hS : IsFeasibleSet S) {x : N → ℝ} :
    x ∈ interior S ↔ ∃ y ∈ S, ∀ i, x i < y i := by
  have := hS.nonempty_players
  constructor
  · intro hx
    have hc : Tendsto (fun t : ℝ => x + t • (1 : N → ℝ)) (𝓝[>] 0) (𝓝 x) := by
      have h : Continuous fun t : ℝ => x + t • (1 : N → ℝ) := by fun_prop
      have h' := h.tendsto 0
      simp only [zero_smul, add_zero] at h'
      exact h'.mono_left nhdsWithin_le_nhds
    obtain ⟨t, ht, ht₀⟩ := ((hc.eventually (mem_interior_iff_mem_nhds.1 hx)).and
      self_mem_nhdsWithin).exists
    refine ⟨_, ht, fun i => ?_⟩
    have : (0 : ℝ) < t := ht₀
    simpa using this
  · rintro ⟨y, hy, h⟩
    obtain ⟨i⟩ := this
    exact hS.mem_interior y hy x (fun i => (h i).le) fun he => (h i).ne (congrFun he i)

/-- The gains of player `i` are at least proportional on a segment from a feasible point. -/
private theorem mul_gain_le (hS : IsFeasibleSet S) (hf : IsAgreementRule S f)
    (hc : IsDisagreementConcave S f) {x y : N → ℝ} (hx : x ∈ S) (hy : y ∈ interior S) (i : N)
    {m : ℝ} (hm : 0 < m) (hm₁ : m ≤ 1) :
    m * (f y i - y i) ≤ f (x + m • (y - x)) i - (x + m • (y - x)) i := by
  have hin {t : ℝ} (ht : 0 < t) (ht₁ : t ≤ 1) : x + t • (y - x) ∈ interior S := by
    have h := hS.convex.combo_self_interior_mem_interior hx hy (sub_nonneg.2 ht₁) ht (by ring)
    convert h using 1
    funext j
    simp
    ring
  rcases hm₁.eq_or_lt with rfl | hm₁
  · simp
  have hlim : Tendsto (fun e : ℝ => (m - e) / (1 - e) * (f y i - y i)) (𝓝[>] 0)
      (𝓝 (m * (f y i - y i))) := by
    have h : ContinuousAt (fun e : ℝ => (m - e) / (1 - e) * (f y i - y i)) 0 :=
      ((continuousAt_const.sub continuousAt_id).div (continuousAt_const.sub continuousAt_id)
        (by norm_num)).mul continuousAt_const
    have h' := h.tendsto
    simp only [sub_zero, div_one] at h'
    exact h'.mono_left nhdsWithin_le_nhds
  refine le_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT hm] with e he
  have he₁ : 0 < 1 - e := by linarith [he.2]
  have hz := hin he.1 (by linarith [he.2])
  have h := (hc i).2 hy hz
    (show 0 ≤ (m - e) / (1 - e) from div_nonneg (sub_nonneg.2 he.2.le) he₁.le)
    (show 0 ≤ (1 - m) / (1 - e) from div_nonneg (sub_nonneg.2 hm₁.le) he₁.le)
      (by field_simp; ring)
  have heq : ((m - e) / (1 - e)) • y + ((1 - m) / (1 - e)) • (x + e • (y - x)) =
      x + m • (y - x) := by
    funext j
    simp
    field_simp
    ring
  have h₁ := mul_le_mul_of_nonneg_left ((hf _ hz).2.1 i)
    (div_nonneg (sub_nonneg.2 hm₁.le) he₁.le)
  have h₂ := congrFun heq i
  simp only [smul_eq_mul, heq] at h
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply] at h₁ h₂ ⊢
  rw [mul_sub]
  linarith

variable [Finite N]

omit [Finite N] in
/-- A boundary point that is touched by a ball inside `S`, with the normal vector `p` there. -/
private theorem exists_tangent [Fintype N] (hS : IsFeasibleSet S) :
    ∃ x p : N → ℝ, (∀ i, 0 < p i) ∧ (∀ y ∈ S, ∑ i, p i * (y i - x i) ≤ 0) ∧
      (∀ y ∈ interior S, ∑ i, p i * (y i - x i) < 0) ∧
      ∀ w : N → ℝ, 2 * ∑ i, p i * w i + ∑ i, w i * w i < 0 → x + w ∈ interior S := by
  classical
  have := hS.nonempty_players
  obtain ⟨s, hs⟩ := hS.nonempty
  have hc : s - 1 ∈ interior S := hS.mem_interior s hs _ (by simp) (by simp)
  set c := s - 1
  let q : (N → ℝ) → ℝ := fun z => ∑ i, (z i - c i) * (z i - c i)
  have hq : Continuous q := by fun_prop
  obtain ⟨z₀, hz₀⟩ := (ne_univ_iff_exists_notMem S).1 hS.ne_univ
  have hz₀' : z₀ ∈ (interior S)ᶜ := fun h => hz₀ (interior_subset h)
  -- The point of the complement that is nearest to `c`.
  have hK : IsCompact ((interior S)ᶜ ∩ {z | q z ≤ q z₀}) := by
    refine Metric.isCompact_of_isClosed_isBounded
      (isOpen_interior.isClosed_compl.inter (isClosed_le hq continuous_const)) ?_
    refine (Metric.isBounded_closedBall (x := c) (r := q z₀ + 1)).subset fun z hz => ?_
    have h₀ : 0 ≤ q z₀ := Finset.sum_nonneg fun i _ => mul_self_nonneg _
    refine (dist_pi_le_iff (by linarith)).2 fun i => ?_
    have h₁ : (z i - c i) * (z i - c i) ≤ q z₀ :=
      (Finset.single_le_sum (f := fun i => (z i - c i) * (z i - c i))
        (fun i _ => mul_self_nonneg _) (Finset.mem_univ i)).trans hz.2
    rw [Real.dist_eq]
    refine abs_le.2 ⟨?_, ?_⟩ <;> nlinarith
  obtain ⟨x, ⟨hx, hxq⟩, hmin⟩ := hK.exists_isMinOn ⟨z₀, hz₀', le_refl (q z₀)⟩ hq.continuousOn
  have hball (z : N → ℝ) (hz : q z < q x) : z ∈ interior S := by
    by_contra h
    exact (not_le.2 hz) (hmin ⟨h, hz.le.trans hxq⟩)
  let p : N → ℝ := x - c
  have hw (w : N → ℝ) (h : 2 * ∑ i, p i * w i + ∑ i, w i * w i < 0) : x + w ∈ interior S := by
    refine hball _ ?_
    have : q (x + w) = q x + (2 * ∑ i, p i * w i + ∑ i, w i * w i) := by
      simp only [q, p, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by simp only [Pi.add_apply, Pi.sub_apply]; ring
    linarith
  have hle (y : N → ℝ) (hy : y ∈ S) : ∑ i, p i * (y i - x i) ≤ 0 := by
    by_contra! h
    set a := ∑ i, p i * (y i - x i)
    set b := ∑ i, (y i - x i) * (y i - x i)
    have hb : 0 ≤ b := Finset.sum_nonneg fun i _ => mul_self_nonneg _
    let e := a / (b + 1)
    have he : 0 < e := by positivity
    have heb : e * b < 2 * a := by
      have : e * (b + 1) = a := div_mul_cancel₀ _ (by positivity)
      nlinarith
    have hin : x + (-e) • (y - x) ∈ interior S := by
      refine hw _ ?_
      have h₁ : ∑ i, p i * ((-e) • (y - x)) i = -e * a := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by simp; ring
      have h₂ : ∑ i, ((-e) • (y - x)) i * ((-e) • (y - x)) i = e * (e * b) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by simp; ring
      rw [h₁, h₂]
      nlinarith
    refine hx ((hS.convex.openSegment_interior_self_subset_interior hin hy)
      ⟨1 / (1 + e), e / (1 + e), by positivity, by positivity, by field_simp, funext fun i => ?_⟩)
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    field_simp
    ring
  have hlt (y : N → ℝ) (hy : y ∈ interior S) : ∑ i, p i * (y i - x i) < 0 := by
    obtain ⟨z, hz, hyz⟩ := hS.mem_interior_iff.1 hy
    have hp₀ (i : N) : 0 ≤ p i := by
      by_contra! h
      let M := (1 + ∑ j, p j * ((x ⊓ z) j - x j) * -1) / (-p i)
      have h₁ := hle (x ⊓ z - Pi.single i (max M 0)) (hS.mem_of_le hz ((sub_le_self _
        ((Pi.single_nonneg (i := i)).2 (le_max_right M 0))).trans inf_le_right))
      have h₂ : ∑ j, p j * ((x ⊓ z - Pi.single i (max M 0) : N → ℝ) j - x j) =
          ∑ j, p j * ((x ⊓ z) j - x j) - p i * max M 0 := by
        have : ∑ j, p j * (Pi.single i (max M 0) : N → ℝ) j = p i * max M 0 := by
          simp [Pi.single_apply]
        rw [← this, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ => by simp only [Pi.sub_apply]; ring
      have h₃ : -p i * M = 1 + ∑ j, p j * ((x ⊓ z) j - x j) * -1 :=
        mul_div_cancel₀ _ (by linarith)
      rw [← Finset.sum_mul] at h₃
      have := le_max_left M 0
      nlinarith
    have hp : ∃ i, 0 < p i := by
      by_contra! h
      have hpz : p = 0 := funext fun i => (h i).antisymm (hp₀ i)
      exact hx (by rwa [sub_eq_zero.1 hpz])
    obtain ⟨i, hi⟩ := hp
    exact (Finset.sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left
      (sub_le_sub_right (hyz j).le _) (hp₀ j)) ⟨i, Finset.mem_univ i,
        mul_lt_mul_of_pos_left (sub_lt_sub_right (hyz i) _) hi⟩).trans_le (hle z hz)
  have hxS : x ∈ S := by
    -- The segment from `c` to `x` is in the ball.
    have ht : Tendsto (fun t : ℝ => c + t • (x - c)) (𝓝[<] 1) (𝓝 x) := by
      have h : Continuous fun t : ℝ => c + t • (x - c) := by fun_prop
      have h' := h.tendsto 1
      simp only [one_smul, add_sub_cancel] at h'
      exact h'.mono_left nhdsWithin_le_nhds
    have hx₀ : 0 < q x := by
      refine lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg _) fun h => ?_
      have h' := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_self_nonneg _).1 h.symm
      refine hx ?_
      rwa [show x = c from funext fun i =>
        sub_eq_zero.1 (mul_self_eq_zero.1 (h' i (Finset.mem_univ i)))]
    refine hS.isClosed.mem_of_tendsto ht ?_
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 from one_pos)] with t ht
    refine interior_subset (hball _ ?_)
    have : q (c + t • (x - c)) = t * t * q x := by
      simp only [q, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by simp; ring
    rw [this]
    nlinarith [ht.1, ht.2, mul_pos ht.1 hx₀]
  refine ⟨x, p, fun i => ?_, hle, hlt, hw⟩
  have h := hlt (x - Pi.single i 1) (hS.mem_interior x hxS _ (sub_le_self _
    (Pi.single_nonneg.2 zero_le_one)) (by simp))
  have h' : ∑ j, p j * ((x - Pi.single i 1 : N → ℝ) j - x j) = -p i := by
    simp [Pi.single_apply]
  linarith

omit [Finite N] in
/-- At a boundary point that is touched by a ball, one direction bounds all gains. -/
private theorem exists_direction [Fintype N] (hS : IsFeasibleSet S) (hf : IsAgreementRule S f)
    (hc : IsDisagreementConcave S f) :
    ∃ x p c : N → ℝ, (∀ i, 0 < p i) ∧ (∀ i, 0 ≤ c i) ∧ ∑ i, p i * c i ≤ 1 ∧
      ∀ y ∈ interior S, ∀ i, f y i - y i ≤ c i * ∑ j, p j * (x j - y j) := by
  have := hS.nonempty_players
  obtain ⟨x, p, hp, hle, hlt, hball⟩ := hS.exists_tangent
  let P : (N → ℝ) →ₗ[ℝ] ℝ := ∑ i, p i • LinearMap.proj i
  have hP (v : N → ℝ) : P v = ∑ i, p i * v i := by simp [P]
  have hPx (y : N → ℝ) : ∑ j, p j * (x j - y j) = -P (y - x) := by
    rw [hP, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by simp only [Pi.sub_apply]; ring
  have hneg (y : N → ℝ) (hy : y ∈ interior S) : 0 < -P (y - x) := by
    have := hlt y hy
    rw [hP]
    simpa using this
  have hnear (v : N → ℝ) (hv : P v < 0) : ∀ᶠ t : ℝ in 𝓝[>] 0, x + t • v ∈ interior S := by
    have hQ : 0 ≤ ∑ i, v i * v i := Finset.sum_nonneg fun i _ => mul_self_nonneg _
    have hpos : 0 < -P v / (∑ i, v i * v i + 1) := div_pos (neg_pos.2 hv) (by linarith)
    filter_upwards [Ioo_mem_nhdsGT hpos] with t ht
    refine hball _ ?_
    have h₁ : ∑ i, p i * (t • v) i = t * P v := by rw [← hP, map_smul, smul_eq_mul]
    have h₂ : ∑ i, (t • v) i * (t • v) i = t * (t * ∑ i, v i * v i) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by simp; ring
    have h₃ := (lt_div_iff₀ (by linarith)).1 ht.2
    rw [h₁, h₂]
    nlinarith [ht.1, mul_pos ht.1 (neg_pos.2 hv)]
  have hgain (y : N → ℝ) (hy : y ∈ interior S) (i : N) : 0 ≤ f y i - y i :=
    sub_nonneg.2 ((hf y hy).2.1 i)
  have hsum (y : N → ℝ) (hy : y ∈ interior S) : ∑ i, p i * (f y i - y i) ≤ -P (y - x) := by
    have h := hle _ (hf y hy).1
    rw [hP, ← Finset.sum_neg_distrib]
    have : ∑ i, p i * (f y i - y i) = ∑ i, p i * (f y i - x i) + ∑ i, -(p i * (y - x) i) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by simp only [Pi.sub_apply]; ring
    linarith
  obtain ⟨s, hs⟩ := hS.nonempty
  have hs' : s - 1 ∈ interior S := hS.mem_interior s hs _ (by simp) (by simp)
  let A (i : N) : Set ℝ := (fun y => (f y i - y i) / -P (y - x)) '' interior S
  have hA (i : N) : BddAbove (A i) := by
    refine ⟨1 / p i, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    refine (div_le_div_iff₀ (hneg y hy) (hp i)).2 ?_
    have := (Finset.single_le_sum (f := fun i => p i * (f y i - y i))
      (fun j _ => mul_nonneg (hp j).le (hgain y hy j)) (Finset.mem_univ i)).trans (hsum y hy)
    linarith
  refine ⟨x, p, fun i => sSup (A i), hp, fun i => ?_, ?_, fun y hy i => ?_⟩
  · exact (div_nonneg (hgain _ hs' i) (hneg _ hs').le).trans
      (le_csSup (hA i) (mem_image_of_mem _ hs'))
  · -- Near `x`, the bounds are almost reached in one common direction `v`.
    have hpp : 0 < P p := by
      rw [hP]
      exact Finset.sum_pos (fun i _ => mul_pos (hp i) (hp i)) Finset.univ_nonempty
    obtain ⟨v, hv⟩ : ∃ v, P v = -1 := ⟨(-(P p)⁻¹) • p, by simp [hpp.ne']⟩
    have hkey (i : N) {k : ℝ} (hk : k < sSup (A i)) :
        ∀ᶠ t : ℝ in 𝓝[>] 0, t * k ≤ f (x + t • v) i - (x + t • v) i := by
      rcases le_or_gt k 0 with hk₀ | hk₀
      · filter_upwards [hnear v (by rw [hv]; norm_num), self_mem_nhdsWithin] with t ht ht₀
        exact (mul_nonpos_of_nonneg_of_nonpos (le_of_lt ht₀) hk₀).trans (hgain _ ht i)
      obtain ⟨_, ⟨y, hy, rfl⟩, hky⟩ := exists_lt_of_lt_csSup ((nonempty_of_mem hs').image _) hk
      have ha := hneg y hy
      set a := -P (y - x)
      set b := (f y i - y i) / a
      have hb : 0 < b := hk₀.trans hky
      have hkb : k / b < 1 := (div_lt_one hb).2 hky
      obtain ⟨w, hwa⟩ : ∃ w, w = a⁻¹ • (y - x) := ⟨_, rfl⟩
      have hw : P w = -1 := by
        rw [hwa, map_smul, smul_eq_mul, show P (y - x) = -a from (neg_neg _).symm, mul_neg,
          inv_mul_cancel₀ ha.ne']
      obtain ⟨z, hza⟩ : ∃ z, z = (1 - k / b)⁻¹ • (v - (k / b) • w) := ⟨_, rfl⟩
      have hz : P z = -1 := by
        rw [hza, map_smul, map_sub, map_smul, hv, hw, smul_eq_mul, smul_eq_mul]
        have : 1 - k / b ≠ 0 := (sub_pos.2 hkb).ne'
        rw [show -1 - k / b * -1 = -(1 - k / b) by ring, mul_neg, inv_mul_cancel₀ this]
      have hvz : v = (k / b) • w + (1 - k / b) • z := by
        rw [hza, smul_smul (1 - k / b), mul_inv_cancel₀ (sub_pos.2 hkb).ne', one_smul,
          add_sub_cancel]
      filter_upwards [hnear w (by rw [hw]; norm_num), hnear z (by rw [hz]; norm_num),
        Ioo_mem_nhdsGT ha] with t htw htz ht
      have h₁ := hS.mul_gain_le hf hc (hS.isClosed.closure_eq ▸ mem_closure_of_tendsto
        (b := 𝓝[>] (0 : ℝ)) (f := fun t : ℝ => x + t • w) (by
          have h : Continuous fun t : ℝ => x + t • w := by fun_prop
          have h' := h.tendsto 0
          simp only [zero_smul, add_zero] at h'
          exact h'.mono_left nhdsWithin_le_nhds)
        ((hnear w (by rw [hw]; norm_num)).mono fun _ h => interior_subset h)) hy i
          (m := t / a) (div_pos ht.1 ha) ((div_le_one ha).2 ht.2.le)
      rw [show x + (t / a) • (y - x) = x + t • w by
        rw [hwa, smul_smul, div_eq_mul_inv]] at h₁
      have h₂ := (hc i).2 htw htz (div_nonneg hk₀.le hb.le) (sub_nonneg.2 hkb.le) (by ring)
      have heq : (k / b) • (x + t • w) + (1 - k / b) • (x + t • z) = x + t • v := by
        rw [hvz]
        funext j
        simp
        ring
      have h₃ := congrFun heq i
      have h₄ := mul_le_mul_of_nonneg_left (hgain _ htz i) (sub_nonneg.2 hkb.le)
      have h₅ := mul_le_mul_of_nonneg_left h₁ (div_nonneg hk₀.le hb.le)
      have h₆ : k / b * (t / a * (f y i - y i)) = t * k := by
        rw [show t / a * (f y i - y i) = t * b by simp only [b]; ring]
        field_simp
      simp only [heq, smul_eq_mul] at h₂
      rw [h₆] at h₅
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h₃ h₄ h₅ ⊢
      nlinarith
    refine le_of_forall_pos_le_add fun e he => ?_
    have hq : 0 < ∑ i, p i := Finset.sum_pos (fun i _ => hp i) Finset.univ_nonempty
    obtain ⟨t, ht, htS, ht₀⟩ := ((eventually_all.2 fun i =>
      hkey i (sub_lt_self (sSup (A i)) (div_pos he hq))).and
        ((hnear v (by rw [hv]; norm_num)).and self_mem_nhdsWithin)).exists
    have ht₀ : 0 < t := ht₀
    have h₁ : ∑ i, p i * (t * (sSup (A i) - e / ∑ i, p i)) ≤ t := by
      refine (Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (ht i) (hp i).le).trans ((hsum _ htS).trans_eq ?_)
      rw [add_sub_cancel_left, map_smul, hv, smul_eq_mul, mul_neg_one, neg_neg]
    have h₂ : ∑ i, p i * (t * (sSup (A i) - e / ∑ i, p i)) =
        t * (∑ i, p i * sSup (A i) - e) := by
      have : e = ∑ i, p i * (e / ∑ i, p i) := by
        rw [← Finset.sum_mul, mul_div_cancel₀ _ hq.ne']
      conv_rhs => rw [this]
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [h₂] at h₁
    have := le_of_mul_le_mul_left (h₁.trans_eq (mul_one t).symm) ht₀
    linarith
  · rw [hPx]
    exact (div_le_iff₀ (hneg y hy)).1 (le_csSup (hA i) (mem_image_of_mem _ hy))

/-- All gains of a concave agreement rule have the same direction. -/
private theorem exists_gain_eq (hS : IsFeasibleSet S) (hf : IsAgreementRule S f)
    (hc : IsDisagreementConcave S f) :
    ∃ c : N → ℝ, 0 ≤ c ∧ ∀ d ∈ interior S, ∃ t : ℝ, 0 < t ∧ f d = d + t • c := by
  have := hS.nonempty_players
  have := Fintype.ofFinite N
  obtain ⟨x, p, c, hp, hc₀, hpc, hbound⟩ := hS.exists_direction hf hc
  refine ⟨c, hc₀, fun d hd => ?_⟩
  obtain ⟨hmem, hge, heff⟩ := hf d hd
  have hnot : f d ∉ interior S := fun h => heff (hS.mem_interior_iff.1 h)
  have hne : f d ≠ d := fun h => hnot (by rwa [h])
  let u : N → ℝ := f d - d
  have hu₀ (i : N) : 0 ≤ u i := sub_nonneg.2 (hge i)
  -- On the ray behind `d`, the agreement does not change.
  have hray {s : ℝ} (hs : 1 ≤ s) :
      f d - s • u ∈ interior S ∧ f (f d - s • u) = f d := by
    have hs₀ : 0 < s := one_pos.trans_le hs
    have hin : f d - s • u ∈ interior S := by
      refine hS.mem_interior _ hmem _ (sub_le_self _ (smul_nonneg hs₀.le hu₀)) fun h => hne ?_
      have := sub_eq_self.1 h
      exact sub_eq_zero.1 ((smul_eq_zero.1 this).resolve_left hs₀.ne')
    refine ⟨hin, ?_⟩
    have hle : f (f d - s • u) ≤ f d := fun i => by
      have h := hS.mul_gain_le hf hc hmem hin i (inv_pos.2 hs₀) (inv_le_one_of_one_le₀ hs)
      rw [show f d + s⁻¹ • (f d - s • u - f d) = d by
        rw [sub_sub_cancel_left, smul_neg, smul_smul, inv_mul_cancel₀ hs₀.ne', one_smul]
        simp [u], inv_mul_le_iff₀ hs₀] at h
      have : (f d - s • u) i = f d i - s * (f d i - d i) := rfl
      rw [this] at h
      linarith
    by_contra h
    exact (hf _ hin).2.2 (hS.mem_interior_iff.1 (hS.mem_interior _ hmem _ hle h))
  set m := ∑ j, p j * u j
  have hm : 0 < m := by
    refine lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_nonneg (hp i).le (hu₀ i)) fun h => ?_
    have h' := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
      mul_nonneg (hp i).le (hu₀ i)).1 h.symm
    exact hne (funext fun i => sub_eq_zero.1
      ((mul_eq_zero.1 (h' i (Finset.mem_univ i))).resolve_left (hp i).ne'))
  have hule (i : N) : u i ≤ c i * m := by
    by_contra! h
    set K := c i * ∑ j, p j * (x j - f d j)
    have hs : 1 ≤ max 1 (K / (u i - c i * m) + 1) := le_max_left _ _
    set s := max 1 (K / (u i - c i * m) + 1)
    obtain ⟨hin, heq⟩ := hray hs
    have h₁ := hbound _ hin i
    have h₂ : ∑ j, p j * (x j - (f d - s • u) j) = ∑ j, p j * (x j - f d j) + s * m := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [heq, h₂, mul_add] at h₁
    have h₃ : K / (u i - c i * m) < s := (lt_add_one _).trans_le (le_max_right _ _)
    rw [div_lt_iff₀ (sub_pos.2 h)] at h₃
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h₁
    linarith
  have hueq (i : N) : u i = c i * m := by
    have h₁ : ∑ i, p i * (c i * m) ≤ ∑ i, p i * u i := by
      have : ∑ i, p i * (c i * m) = (∑ i, p i * c i) * m := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [this]
      exact mul_le_of_le_one_left hm.le hpc
    have h₂ := (Finset.sum_eq_sum_iff_of_le fun i _ =>
      mul_le_mul_of_nonneg_left (hule i) (hp i).le).1
        ((Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hule i) (hp i).le).antisymm h₁)
    exact mul_left_cancel₀ (hp i).ne' (h₂ i (Finset.mem_univ i))
  refine ⟨m, hm, funext fun i => ?_⟩
  have h := hueq i
  simp only [u, Pi.sub_apply] at h
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linarith

variable {δ d : N → ℝ}

/-- The largest step in the direction `δ` exists. -/
theorem isGreatest_step (hS : IsFeasibleSet S) (h₀ : 0 ≤ δ) (hδ : δ ≠ 0) (hd : d ∈ S) :
    IsGreatest {t : ℝ | d + t • δ ∈ S} (sSup {t : ℝ | d + t • δ ∈ S}) := by
  have := Fintype.ofFinite N
  obtain ⟨x, p, hp, hle, -⟩ := hS.exists_tangent
  refine IsClosed.isGreatest_csSup (hS.isClosed.preimage (by fun_prop)) ⟨0, by simpa using hd⟩ ?_
  have hpos : 0 < ∑ i, p i * δ i := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hδ
    exact Finset.sum_pos' (fun i _ => mul_nonneg (hp i).le (h₀ i))
      ⟨i, Finset.mem_univ i, mul_pos (hp i) (lt_of_le_of_ne (h₀ i) hi.symm)⟩
  refine ⟨(∑ i, p i * (x i - d i)) / ∑ i, p i * δ i, fun t ht => (le_div_iff₀ hpos).2 ?_⟩
  have h := hle _ ht
  have : ∑ i, p i * ((d + t • δ) i - x i) = t * ∑ i, p i * δ i - ∑ i, p i * (x i - d i) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  linarith

/-- If a step in the direction `δ` cannot be improved for everybody, then it is the directional
solution. -/
theorem directional_eq (hS : IsFeasibleSet S) (h₀ : 0 ≤ δ) (hδ : δ ≠ 0) {t : ℝ}
    (ht : d + t • δ ∈ S) (heff : ¬ ∃ y ∈ S, ∀ i, (d + t • δ) i < y i) (ht₀ : 0 ≤ t) :
    directional S δ d = d + t • δ := by
  have hd : d ∈ S := hS.mem_of_le ht (le_add_of_nonneg_right (smul_nonneg ht₀ h₀))
  have hmax := hS.isGreatest_step h₀ hδ hd
  have h := hmax.2 ht
  rcases h.eq_or_lt with h | h
  · rw [directional, ← h]
  · refine absurd (hS.mem_interior_iff.1 (hS.mem_interior _ hmax.1 _ ?_ fun he => ?_)) heff
    · exact add_le_add_right (smul_le_smul_of_nonneg_right h.le h₀) d
    · exact h.ne (smul_left_injective ℝ hδ (add_left_cancel he))

/-- The directional solutions give feasible agreements that are not worse than the disagreement
point, and that cannot be improved for everybody. -/
theorem isAgreementRule_directional (hS : IsFeasibleSet S) (h₀ : 0 ≤ δ) (hδ : δ ≠ 0) :
    IsAgreementRule S (directional S δ) := by
  intro d hd
  have hmax := hS.isGreatest_step h₀ hδ (interior_subset hd)
  have hnn : 0 ≤ sSup {t : ℝ | d + t • δ ∈ S} := hmax.2 (by simpa using interior_subset hd)
  refine ⟨hmax.1, le_add_of_nonneg_right (smul_nonneg hnn h₀), fun h => ?_⟩
  have hc : Tendsto (fun e : ℝ => directional S δ d + e • δ) (𝓝[>] 0)
      (𝓝 (directional S δ d)) := by
    have h : Continuous fun e : ℝ => directional S δ d + e • δ := by fun_prop
    have h' := h.tendsto 0
    simp only [zero_smul, add_zero] at h'
    exact h'.mono_left nhdsWithin_le_nhds
  obtain ⟨e, he, he₀⟩ := ((hc.eventually (mem_interior_iff_mem_nhds.1
    (hS.mem_interior_iff.2 h))).and self_mem_nhdsWithin).exists
  have he₀ : 0 < e := he₀
  rw [directional, add_assoc, ← add_smul] at he
  linarith [hmax.2 he]

/-- The directional solutions are concave in the disagreement point. -/
theorem isDisagreementConcave_directional (hS : IsFeasibleSet S) (h₀ : 0 ≤ δ) (hδ : δ ≠ 0) :
    IsDisagreementConcave S (directional S δ) := by
  refine fun i => ⟨hS.convex.interior, fun d hd e he a b ha hb hab => ?_⟩
  have h₁ := (hS.isGreatest_step h₀ hδ (interior_subset hd)).1
  have h₂ := (hS.isGreatest_step h₀ hδ (interior_subset he)).1
  have h := hS.convex h₁ h₂ ha hb hab
  have hmix := interior_subset (hS.convex.interior hd he ha hb hab)
  have hle := (hS.isGreatest_step h₀ hδ hmix).2
    (show a • d + b • e + (a * sSup {t : ℝ | d + t • δ ∈ S} + b * sSup {t : ℝ | e + t • δ ∈ S}) •
      δ ∈ S by
        convert h using 1
        module)
  have := mul_le_mul_of_nonneg_right hle (h₀ i)
  simp only [directional, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this ⊢
  linarith

/-- **The theorem of Chun and Thomson.** The set of feasible payoffs is fixed. A solution gives
feasible agreements that are not worse than the disagreement point and that cannot be improved for
everybody, and it is concave in the disagreement point, if and only if it is a directional solution.

Reference: Thomson, *Cooperative Models of Bargaining* (1994), Theorem 12. There, the players can
possibly give up payoffs without a gain for the others, and the solution is assumed to be
continuous. -/
theorem isDisagreementConcave_iff_exists_directional (hS : IsFeasibleSet S) :
    (IsAgreementRule S f ∧ IsDisagreementConcave S f) ↔
      ∃ δ : N → ℝ, 0 ≤ δ ∧ δ ≠ 0 ∧ ∀ d ∈ interior S, f d = directional S δ d := by
  constructor
  · rintro ⟨hf, hc⟩
    obtain ⟨δ, h₀, h⟩ := hS.exists_gain_eq hf hc
    have hδ : δ ≠ 0 := by
      rintro rfl
      obtain ⟨s, hs⟩ := hS.nonempty
      have := hS.nonempty_players
      have hd : s - 1 ∈ interior S := hS.mem_interior s hs _ (by simp) (by simp)
      obtain ⟨t, -, ht⟩ := h _ hd
      rw [smul_zero, add_zero] at ht
      exact (hf _ hd).2.2 (ht.symm ▸ hS.mem_interior_iff.1 hd)
    refine ⟨δ, h₀, hδ, fun d hd => ?_⟩
    obtain ⟨t, ht, heq⟩ := h d hd
    have hfd := hf d hd
    rw [heq] at hfd ⊢
    exact (hS.directional_eq h₀ hδ hfd.1 hfd.2.2 ht.le).symm
  · rintro ⟨δ, h₀, hδ, h⟩
    refine ⟨fun d hd => h d hd ▸ hS.isAgreementRule_directional h₀ hδ d hd, fun i => ?_⟩
    exact (hS.isDisagreementConcave_directional h₀ hδ i).congr fun d hd => by rw [h d hd]

end IsFeasibleSet

end

end Bargaining

end GameTheoryLib
