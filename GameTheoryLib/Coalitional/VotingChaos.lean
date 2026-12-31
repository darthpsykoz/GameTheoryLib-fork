module

public import GameTheoryLib.Coalitional.SpatialVoting

import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas

/-!
# Chaos in votes

A group votes again and again. In each vote, a new option is compared with the current one, and the
winner stays. The options are the points of a space of finite dimension, and each voter likes
options that are closer to an ideal point.

If no option is stable, then the group can go from any option to any other option. So the person who
sets the agenda has full control. This is McKelvey's theorem. It is true for all voting rules in
which all voters together can win, and not only for majorities.

For the proof, look at all options that can be reached. If they were in a ball, then take the
smallest such ball. Its center is defeated, so some winning coalition lies on one side of the
center. If an option is not far on this side, then the coalition can move it out of the ball. So all
options are on this side, and there is a smaller ball. This is not possible. So some options are far
from all voters, and all voters like the goal better.
-/

namespace GameTheoryLib.CoalitionalGame

public section

open scoped InnerProductSpace

variable {N E K : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Zero K] [One K]
  [NeZero (1 : K)] {G : CoalitionalGame N K} {v : N → E}

/-- If the center of a ball is defeated, then a smaller ball is enough for all options that can be
reached. -/
private theorem exists_smaller_ball {R : Set E} (hR : ∀ y ∈ R, ∀ z,
    G.Defeats (spatialValue v) z y → z ∈ R) {o : E} {r : ℝ} (hr : ∀ y ∈ R, dist y o ≤ r)
    (ho : ¬ G.IsStableOption v o) :
    ∃ c > 0, ∃ p, ∀ y ∈ R, dist y p ^ 2 ≤ r ^ 2 - c := by
  obtain ⟨y, hy⟩ := not_forall_not.1 ho
  obtain ⟨S, hS, u, hu⟩ := exists_defeats_iff.1 ⟨y, hy⟩
  have hne : S.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    exact one_ne_zero (hS.symm.trans G.worth_empty)
  obtain ⟨u, hu₁, c, hc, hcu⟩ : ∃ u : E, ‖u‖ = 1 ∧ ∃ c > 0, ∀ i ∈ S, c ≤ ⟪u, v i - o⟫_ℝ := by
    obtain ⟨j, hj, hmin⟩ := S.exists_min_image (fun i => ⟪u, v i - o⟫_ℝ) hne
    have hu₀ : 0 < ‖u‖ := norm_pos_iff.2 fun h => by simpa [h] using hu j hj
    refine ⟨‖u‖⁻¹ • u, by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hu₀.ne'],
      ‖u‖⁻¹ * ⟪u, v j - o⟫_ℝ, mul_pos (inv_pos.2 hu₀) (hu j hj), fun i hi => ?_⟩
    rw [real_inner_smul_left]
    exact mul_le_mul_of_nonneg_left (hmin i hi) (inv_pos.2 hu₀).le
  -- A move by `s` in the direction `u` changes the distance to `o` in this way.
  have hmove (y : E) (s : ℝ) :
      dist (y + s • u) o ^ 2 = dist y o ^ 2 + s ^ 2 + 2 * s * ⟪u, y - o⟫_ℝ := by
    rw [dist_eq_norm, dist_eq_norm, show y + s • u - o = (y - o) + s • u by abel,
      norm_add_sq_real, norm_smul, hu₁, mul_one, Real.norm_eq_abs, sq_abs, real_inner_smul_right,
      real_inner_comm]
    ring
  -- If an option is not far in the direction `u`, then the coalition can move it.
  have hjump {y : E} (hy : y ∈ R) {s : ℝ} (hs : 0 < s) (hsc : s < 2 * (c - ⟪u, y - o⟫_ℝ)) :
      dist y o ^ 2 + s ^ 2 + 2 * s * ⟪u, y - o⟫_ℝ ≤ r ^ 2 := by
    rw [← hmove]
    refine pow_le_pow_left₀ dist_nonneg (hr _ (hR y hy _ ⟨S, hS, fun i hi => ?_⟩)) 2
    have h₁ : ⟪u, v i - y⟫_ℝ = ⟪u, v i - o⟫_ℝ - ⟪u, y - o⟫_ℝ := by
      rw [← inner_sub_right]
      congr 1
      abel
    rw [spatialValue, spatialValue, neg_lt_neg_iff, dist_add_lt_dist_iff, norm_smul, hu₁, mul_one,
      Real.norm_eq_abs, sq_abs, real_inner_smul_left, h₁]
    nlinarith [hcu i hi]
  refine ⟨c ^ 2 / 4, by positivity, o + (c / 2) • u, fun y hy => ?_⟩
  have h₁ : dist y (o + (c / 2) • u) ^ 2 = dist y o ^ 2 + (c / 2) ^ 2 - c * ⟪u, y - o⟫_ℝ := by
    rw [show dist y (o + (c / 2) • u) = dist (y + (-(c / 2)) • u) o by
      rw [dist_eq_norm, dist_eq_norm, neg_smul]; congr 1; abel, hmove]
    ring
  have h₂ : dist y o ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ dist_nonneg (hr y hy) 2
  rw [h₁]
  set a := ⟪u, y - o⟫_ℝ
  rcases le_total (c / 2) a with ha | ha
  · nlinarith
  · rcases le_total 0 a with ha₀ | ha₀
    · have := hjump hy (s := c - a) (by linarith) (by linarith)
      nlinarith
    · have := hjump hy (s := c - 2 * a) (by linarith) (by linarith)
      nlinarith

/-- If no option is stable, then the options that can be reached are not bounded. -/
private theorem not_isBounded [FiniteDimensional ℝ E] {R : Set E} (hne : R.Nonempty)
    (hR : ∀ y ∈ R, ∀ z, G.Defeats (spatialValue v) z y → z ∈ R)
    (h : ∀ x, ¬ G.IsStableOption v x) : ¬ Bornology.IsBounded R := by
  intro hb
  have := FiniteDimensional.proper ℝ E
  obtain ⟨y₀, hy₀⟩ := hne
  obtain ⟨r₀, hr₀⟩ := hb.subset_closedBall y₀
  -- These are all balls that contain the options and are not too large.
  let T : Set (E × ℝ) := {p | p.2 ≤ r₀} ∩ ⋂ y ∈ R, {p | dist y p.1 ≤ p.2}
  have hT : IsCompact T := by
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · refine (isClosed_le continuous_snd continuous_const).inter
        (isClosed_biInter fun y _ => ?_)
      exact isClosed_le (continuous_const.dist continuous_fst) continuous_snd
    · refine ((Metric.isBounded_closedBall (x := y₀) (r := r₀)).prod
        (Metric.isBounded_Icc 0 r₀)).subset fun p hp => ?_
      have h₁ : dist y₀ p.1 ≤ p.2 := Set.mem_iInter₂.1 hp.2 y₀ hy₀
      exact ⟨by rw [Metric.mem_closedBall, dist_comm]; exact h₁.trans hp.1,
        dist_nonneg.trans h₁, hp.1⟩
  obtain ⟨⟨o, r⟩, hor, hmin⟩ := hT.exists_isMinOn
    ⟨(y₀, r₀), le_refl r₀, Set.mem_iInter₂.2 fun y hy => hr₀ hy⟩ continuous_snd.continuousOn
  have hr (y) (hy : y ∈ R) : dist y o ≤ r := Set.mem_iInter₂.1 hor.2 y hy
  obtain ⟨c, hc, p, hp⟩ := exists_smaller_ball hR hr (h o)
  have hr' : 0 ≤ r := dist_nonneg.trans (hr y₀ hy₀)
  have hlt : √(r ^ 2 - c) < r := by
    rcases hr'.eq_or_lt with h₀ | h₀
    · have := hp y₀ hy₀
      nlinarith [sq_nonneg (dist y₀ p)]
    · exact (Real.sqrt_lt' h₀).2 (by linarith)
  refine hlt.not_ge (hmin (a := (p, √(r ^ 2 - c)))
    ⟨hlt.le.trans hor.1, Set.mem_iInter₂.2 fun y hy => Real.le_sqrt_of_sq_le (hp y hy)⟩)

/-- **McKelvey's theorem.** Let all voters together win. If no option is stable, then every option
`y` can be reached from every option `x`: there is a chain of votes in which each new option defeats
the last one.

Reference: Straffin, *Power and stability in politics*, in *Handbook of Game Theory* 2 (1994),
Theorem 6.2 (McKelvey), for majorities. -/
theorem transGen_defeats [FiniteDimensional ℝ E] [Fintype N] (hG : G.worth Finset.univ = 1)
    (h : ∀ x, ¬ G.IsStableOption v x) (x y : E) :
    Relation.TransGen (G.Defeats (spatialValue v)) y x := by
  let R : Set E := {z | Relation.TransGen (G.Defeats (spatialValue v)) z x}
  have hne : R.Nonempty := by
    obtain ⟨z, hz⟩ := not_forall_not.1 (h x)
    exact ⟨z, .single hz⟩
  have hR := not_isBounded hne (fun z hz w hw => Relation.TransGen.head hw hz) h
  -- Some option in the set is so far from all voters that all of them prefer `y`.
  obtain ⟨z, hz, hzy⟩ : ∃ z ∈ R, ∀ i, dist y (v i) < dist z (v i) := by
    by_contra! hno
    refine hR ((Bornology.isBounded_iUnion.2 fun i : N =>
      Metric.isBounded_closedBall (x := v i) (r := dist y (v i))).subset fun z hz => ?_)
    obtain ⟨i, hi⟩ := hno z hz
    exact Set.mem_iUnion.2 ⟨i, hi⟩
  exact .head ⟨Finset.univ, hG, fun i _ => neg_lt_neg (hzy i)⟩ hz

/-- **Stability or chaos.** Let all voters together win. Then every option can be reached from
every option if and only if no option is stable.

Reference: Straffin, *Power and stability in politics*, in *Handbook of Game Theory* 2 (1994),
Theorem 6.2 (McKelvey), for majorities. -/
theorem forall_transGen_defeats_iff [FiniteDimensional ℝ E] [Fintype N]
    (hG : G.worth Finset.univ = 1) :
    (∀ x y, Relation.TransGen (G.Defeats (spatialValue v)) y x) ↔
      ∀ x, ¬ G.IsStableOption v x := by
  refine ⟨fun h x hx => ?_, transGen_defeats hG⟩
  obtain ⟨z, -, hz⟩ := Relation.TransGen.tail'_iff.1 (h x x)
  exact hx z hz

end

end GameTheoryLib.CoalitionalGame
