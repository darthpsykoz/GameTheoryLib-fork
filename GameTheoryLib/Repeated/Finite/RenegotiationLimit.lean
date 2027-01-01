module

public import GameTheoryLib.Repeated.Finite.Renegotiation
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import GameTheoryLib.Repeated.Finite.FolkTheorem
import Mathlib.Analysis.Convex.Topology
import Mathlib.Data.Fintype.Lattice
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# When renegotiation leads to efficient payoffs

Two players play the same game `T` times, and they can renegotiate in each round. Let the sets of
average payoffs converge to a set `K` for large `T`.

* If `K` has at least two points, then all points of `K` are efficient: no feasible vector is better
  for both players (`IsRenegotiationLimit.not_forall_lt_of_ne`).
* If the best equilibrium payoffs of the two players in the stage game are not feasible at the same
  time, then all points of `K` are efficient (`IsRenegotiationLimit.not_forall_lt_of_notMem`).

The idea of the proof: if a feasible vector `v'` is better than a point of `K`, then start with a
plan that is good for one player. First add rounds that are as good as possible for the other
player. Nobody has to be threatened there. After some rounds, both players have something to lose.
Then add rounds that give `v'` on average.
-/

namespace GameTheoryLib.StrategicGame

public section

open Filter Topology

variable {N : Type*} [DecidableEq N] {S : StrategicGame N ℝ} {K : Set (N → ℝ)} {M : ℝ} {T : ℕ}

variable (S) in
/-- The sets of average payoffs of renegotiation-proof plans for `T` rounds converge to `K` for
large `T`, in the sense of Hausdorff.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), §4.6.1. -/
@[expose]
def IsRenegotiationLimit [Fintype N] (K : Set (N → ℝ)) : Prop :=
  Tendsto (fun T => Metric.hausdorffEDist (S.renegotiationPayoffs T) K) atTop (𝓝 0)

/-- **The best equilibrium is always possible.** Let `e` be an equilibrium of the stage game. For
each number of rounds, some renegotiation-proof plan gives each player at least as much as `e` in
all rounds.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), Lemma 4.6.1. -/
theorem exists_mem_renegotiationSums_ge [Nonempty N] [Finite S.Profile] {e : S.Profile}
    (he : S.IsNashEquilibrium e) (T : ℕ) :
    ∃ x ∈ S.renegotiationSums T, ∀ i, T * S.payoff e i ≤ x i := by
  induction T with
  | zero => exact ⟨0, rfl, by simp⟩
  | succ T ih =>
    obtain ⟨x, hx, h⟩ := ih
    obtain ⟨w, hw, hle⟩ := exists_le_of_mem_renegotiationSums hx e (fun _ => x) (fun _ => hx)
      fun k b => add_le_add_left (he k b) _
    refine ⟨w, hw, fun i => le_trans ?_ (hle i)⟩
    rw [Pi.add_apply]
    push_cast
    linarith [h i]

/-- Add the rounds of a path, one after the other. In each round and for each player, either no
deviation is a gain in this round, or some punishment is strong enough. -/
private theorem exists_le_of_path [Nonempty N] [Finite S.Profile] {x : N → ℝ}
    (hx : x ∈ S.renegotiationSums T) {y : ℕ → S.Profile} {m : ℕ}
    (h : ∀ n < m, ∀ k, (∀ b, S.payoff (deviate (y n) k b) k ≤ S.payoff (y n) k) ∨
      ∃ p ∈ S.renegotiationSums (T + n), ∀ b, S.payoff (deviate (y n) k b) k + p k ≤
        S.payoff (y n) k + (x k + ∑ s ∈ Finset.range n, S.payoff (y s) k)) :
    ∃ w ∈ S.renegotiationSums (T + m), ∀ k,
      x k + ∑ s ∈ Finset.range m, S.payoff (y s) k ≤ w k := by
  induction m with
  | zero => exact ⟨x, hx, by simp⟩
  | succ m ih =>
    obtain ⟨w, hw, hle⟩ := ih fun n hn => h n (hn.trans (Nat.lt_succ_self m))
    have hp (k : N) : ∃ p ∈ S.renegotiationSums (T + m), ∀ b,
        S.payoff (deviate (y m) k b) k + p k ≤ S.payoff (y m) k + w k := by
      rcases h m (Nat.lt_succ_self m) k with h₁ | ⟨p, hp, h₁⟩
      · exact ⟨w, hw, fun b => add_le_add_left (h₁ b) _⟩
      · exact ⟨p, hp, fun b => (h₁ b).trans (add_le_add_right (hle k) _)⟩
    choose p hp h₁ using hp
    obtain ⟨w', hw', hle'⟩ := exists_le_of_mem_renegotiationSums hw (y m) p hp h₁
    refine ⟨w', hw', fun k => le_trans ?_ (hle' k)⟩
    rw [Finset.sum_range_succ, Pi.add_apply]
    linarith [hle k]

variable (S) in
/-- For large `T`, some renegotiation-proof plan gives almost `v` on average. -/
private def IsNear (v : N → ℝ) : Prop :=
  ∀ ε > 0, ∃ T₀ : ℕ, ∀ T ≥ T₀, ∃ x ∈ S.renegotiationSums T, ∀ k, |x k - T * v k| ≤ T * ε

private theorem IsRenegotiationLimit.isNear [Fintype N] (hK : S.IsRenegotiationLimit K)
    {v : N → ℝ} (hv : v ∈ K) : S.IsNear v := by
  intro ε hε
  have h := (hK.eventually_lt_const (ENNReal.ofReal_pos.2 hε)).and (eventually_gt_atTop 0)
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.1 h
  refine ⟨T₀, fun T hT => ?_⟩
  obtain ⟨h₁, h₂⟩ := hT₀ T hT
  rw [Metric.hausdorffEDist_comm] at h₁
  obtain ⟨_, ⟨x, hx, rfl⟩, h₃⟩ := Metric.exists_edist_lt_of_hausdorffEDist_lt hv h₁
  refine ⟨x, hx, fun k => ?_⟩
  rw [edist_lt_ofReal] at h₃
  have h₄ := (dist_le_pi_dist v _ k).trans h₃.le
  have hT' : (0 : ℝ) < T := Nat.cast_pos.2 h₂
  rw [Real.dist_eq, abs_sub_comm] at h₄
  calc |x k - T * v k| = T * |x k / T - v k| := by
        rw [← abs_of_pos hT', ← abs_mul, abs_of_pos hT']
        congr 1
        field_simp
    _ ≤ T * ε := by gcongr

private theorem IsRenegotiationLimit.exists_near [Fintype N] (hK : S.IsRenegotiationLimit K)
    {ε : ℝ} (hε : 0 < ε) : ∃ T₀ : ℕ, ∀ T ≥ T₀, ∀ x ∈ S.renegotiationSums T,
      ∃ v ∈ K, ∀ k, |x k / T - v k| < ε := by
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.1 (hK.eventually_lt_const (ENNReal.ofReal_pos.2 hε))
  refine ⟨T₀, fun T hT x hx => ?_⟩
  obtain ⟨v, hv, h⟩ := Metric.exists_edist_lt_of_hausdorffEDist_lt
    (show (fun i => x i / T) ∈ S.renegotiationPayoffs T from ⟨x, hx, rfl⟩) (hT₀ T hT)
  rw [edist_lt_ofReal] at h
  exact ⟨v, hv, fun k => (dist_le_pi_dist _ v k).trans_lt h⟩

omit [DecidableEq N] in
/-- No feasible vector gives a player more than the largest payoff in the stage game. -/
private theorem le_of_mem_feasiblePayoffs {v : N → ℝ} (hv : v ∈ S.feasiblePayoffs) {j : N} {c : ℝ}
    (hc : ∀ a, S.payoff a j ≤ c) : v j ≤ c := by
  have h : convexHull ℝ (Set.range S.payoff) ⊆ {w | w j ≤ c} := by
    refine convexHull_min ?_ fun x hx y hy α β hα hβ hαβ => ?_
    · rintro _ ⟨a, rfl⟩
      exact hc a
    · have := add_le_add (mul_le_mul_of_nonneg_left hx hα) (mul_le_mul_of_nonneg_left hy hβ)
      rw [← add_mul, hαβ, one_mul] at this
      exact this
  exact h hv

/-- **The main step.** Let `i` and `j` be the players. Let `z` be better for `i` than the
punishment `q`, and not worse for `j` than the punishment `q'`. Then no feasible vector that is
better than both punishments is better for both players than a limit `v`. -/
private theorem not_forall_lt_of_gap [Finite N] [Finite S.Profile] {i j : N}
    (hN : ∀ k, k = i ∨ k = j) {z q q' v v' : N → ℝ} (hz : S.IsNear z) (hq : S.IsNear q)
    (hq' : S.IsNear q') (hv : S.IsNear v) (hv' : v' ∈ S.feasiblePayoffs) (hzi : q i < z i)
    (hzj : q' j ≤ z j) (hi : q i < v' i) (hj : q' j < v' j) : ¬ ∀ k, v k < v' k := by
  intro hlt
  let := Fintype.ofFinite N
  have : Nonempty N := ⟨i⟩
  have : Nonempty S.Profile :=
    Set.range_nonempty_iff_nonempty.1 (convexHull_nonempty_iff.1 ⟨v', hv'⟩)
  -- All payoffs are bounded, and some actions are best for player `j`.
  obtain ⟨M, hM₀, hM⟩ : ∃ M ≥ 0, ∀ a k, |S.payoff a k| ≤ M := by
    choose m hm using S.boundedPayoff_of_finite
    obtain ⟨M, hM⟩ := (Set.finite_range m).bddAbove
    have hM (a : S.Profile) (k : N) : |S.payoff a k| ≤ M := (hm k a).trans (hM ⟨k, rfl⟩)
    exact ⟨M, (abs_nonneg _).trans (hM (Classical.arbitrary _) i), hM⟩
  obtain ⟨A, hA⟩ := Finite.exists_max fun a => S.payoff a j
  have hAv : v' j ≤ S.payoff A j := le_of_mem_feasiblePayoffs hv' hA
  obtain ⟨c, hc⟩ := FinitelyRepeated.exists_path hv'
  set D := ((Fintype.card N : ℝ) + 1) ^ 2 * M
  have hc (k : N) (n : ℕ) : n * v' k - D ≤ ∑ t ∈ Finset.range n, S.payoff (c t) k := by
    have := (abs_le.1 (hc k M (fun a => hM a k) n)).1
    linarith
  have hD₀ : 0 ≤ D := by positivity
  -- Choose the numbers.
  set C := M + |q i| + 1
  have hC₀ : 0 < C := by positivity
  obtain ⟨l, hl⟩ := exists_nat_gt (4 * C / (z i - q i))
  have hg₁ : 0 < z i - q i := sub_pos.2 hzi
  have hg₂ : 0 < v' j - q' j := sub_pos.2 hj
  have hg₃ : 0 < v' i - q i := sub_pos.2 hi
  have hl₀ : (0 : ℝ) < l := lt_trans (by positivity) hl
  have hl : 4 * C ≤ l * (z i - q i) := ((div_lt_iff₀ hg₁).1 hl).le
  obtain ⟨ε, hε, hε₁, hε₂, hε₃, hε₄, hε₅⟩ : ∃ ε > 0, ε ≤ 1 ∧ ε ≤ (z i - q i) / 8 ∧
      8 * (l * ε) ≤ v' j - q' j ∧ ε ≤ (v' j - q' j) / 2 ∧ ε ≤ v' i - q i := by
    refine ⟨min 1 (min ((z i - q i) / 8) (min ((v' j - q' j) / (8 * l))
      (min ((v' j - q' j) / 2) (v' i - q i)))), by positivity, by simp, by simp, ?_, by simp,
      by simp⟩
    have : min 1 (min ((z i - q i) / 8) (min ((v' j - q' j) / (8 * l))
      (min ((v' j - q' j) / 2) (v' i - q i)))) ≤ (v' j - q' j) / (8 * l) := by simp
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  obtain ⟨T₁, hT₁⟩ := hz ε hε
  obtain ⟨T₂, hT₂⟩ := hq ε hε
  obtain ⟨T₃, hT₃⟩ := hq' ε hε
  obtain ⟨n, hn₁, hn₂, hn₃⟩ : ∃ n : ℕ, T₁ + T₂ + T₃ ≤ n ∧
      2 * M + D ≤ n * ((z i - q i) / 2) ∧ 2 * M + D ≤ n * ((v' j - q' j) / 4) := by
    have h (r : ℝ) (hr : 0 < r) : ∀ᶠ n : ℕ in atTop, 2 * M + D ≤ n * r :=
      (tendsto_natCast_atTop_atTop.atTop_mul_const hr).eventually_ge_atTop _
    exact ((eventually_ge_atTop _).and ((h _ (by positivity)).and (h _ (by positivity)))).exists
  have hl₁ : 1 ≤ l := Nat.one_le_iff_ne_zero.2 (by rintro rfl; simp at hl₀)
  have hnT : n ≤ l * n := Nat.le_mul_of_pos_left n hl₁
  obtain ⟨x, hx, hxz⟩ := hT₁ (l * n) (by omega)
  have hxi := (abs_le.1 (hxz i)).1
  have hxj := (abs_le.1 (hxz j)).1
  push_cast at hxi hxj
  have hn₀ : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hl₁' : (1 : ℝ) ≤ l := by exact_mod_cast hl₁
  have hln : (n : ℝ) ≤ l * n := by exact_mod_cast hnT
  -- Consequences for the gaps of the two players.
  have hgapi (r : ℝ) (hr₀ : 0 ≤ r) (hr : r ≤ n) :
      2 * M + D ≤ l * n * (z i - q i - 2 * ε) - r * (M + q i + ε) := by
    have h₁ : r * (M + q i + ε) ≤ n * C := by
      have : M + q i + ε ≤ C := by linarith [le_abs_self (q i)]
      exact (mul_le_mul_of_nonneg_left this hr₀).trans (mul_le_mul_of_nonneg_right hr hC₀.le)
    have h₂ := mul_le_mul_of_nonneg_left hl hn₀
    have h₃ := mul_le_mul_of_nonneg_left hε₂ (hn₀.trans hln)
    have h₄ := mul_le_mul_of_nonneg_right hln hg₁.le
    linarith
  have hgapj : 2 * M + D ≤ n * (S.payoff A j - q' j - ε) - 2 * (l * n * ε) := by
    have h₁ := mul_le_mul_of_nonneg_left hε₃ hn₀
    have h₂ := mul_le_mul_of_nonneg_left
      (show (v' j - q' j) / 2 ≤ S.payoff A j - q' j - ε by linarith) hn₀
    linarith
  -- First play `A`, and then follow `v'`.
  let y (t : ℕ) : S.Profile := if t < n then A else c (t - n)
  have hy₁ {t : ℕ} (ht : t < n) : y t = A := ite_eq_left ht
  have hy₂ (s : ℕ) : y (n + s) = c s := by simp [y]
  have hsum₁ {r : ℕ} (hr : r ≤ n) (k : N) :
      ∑ s ∈ Finset.range r, S.payoff (y s) k = r * S.payoff A k := by
    rw [Finset.sum_congr rfl fun s hs => by rw [hy₁ ((Finset.mem_range.1 hs).trans_le hr)]]
    simp
  have hsum₂ (s : ℕ) (k : N) : n * S.payoff A k + (s * v' k - D) ≤
      ∑ t ∈ Finset.range (n + s), S.payoff (y t) k := by
    rw [Finset.sum_range_add, hsum₁ le_rfl]
    simp only [hy₂]
    exact add_le_add_right (hc k s) _
  have hgrow (m : ℕ) : ∃ w ∈ S.renegotiationSums (l * n + m), ∀ k,
      x k + ∑ s ∈ Finset.range m, S.payoff (y s) k ≤ w k := by
    refine exists_le_of_path hx fun t _ k => ?_
    have hdev (b) := (abs_le.1 (hM (deviate (y t) k b) k)).2
    have hown := (abs_le.1 (hM (y t) k)).1
    rcases hN k with rfl | rfl
    · -- Player `i` always has something to lose.
      right
      obtain ⟨p, hp, hpq⟩ := hT₂ (l * n + t) (by omega)
      have hpq := (abs_le.1 (hpq k)).2
      push_cast at hpq
      refine ⟨p, hp, fun b => ?_⟩
      have hb := hdev b
      rcases lt_or_ge t n with ht | ht
      · rw [hsum₁ ht.le]
        have ht' : (t : ℝ) ≤ n := Nat.cast_le.2 ht.le
        have h₁ := hgapi t (Nat.cast_nonneg t) ht'
        have h₂ := mul_le_mul_of_nonneg_left (abs_le.1 (hM A k)).1 (Nat.cast_nonneg (α := ℝ) t)
        linarith
      · obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le ht
        have h₁ := hgapi n hn₀ le_rfl
        have h₂ := mul_le_mul_of_nonneg_left (abs_le.1 (hM A k)).1 hn₀
        have h₃ := hsum₂ s k
        have h₄ := mul_nonneg (Nat.cast_nonneg (α := ℝ) s) (sub_nonneg.2 hε₅)
        push_cast at hpq
        linarith
    · rcases lt_or_ge t n with ht | ht
      · -- Player `j` already gets the largest payoff.
        left
        intro b
        rw [hy₁ ht]
        exact hA _
      · right
        obtain ⟨p, hp, hpq⟩ := hT₃ (l * n + t) (by omega)
        have hpq := (abs_le.1 (hpq k)).2
        push_cast at hpq
        refine ⟨p, hp, fun b => ?_⟩
        have hb := hdev b
        obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le ht
        have h₃ := hsum₂ s k
        have h₄ := mul_nonneg (Nat.cast_nonneg (α := ℝ) s)
          (show 0 ≤ v' k - q' k - ε by linarith)
        have h₅ := mul_nonneg (hn₀.trans hln) (sub_nonneg.2 hzj)
        push_cast at hpq
        linarith
  -- In the long run, these plans are better than plans with payoffs close to `v`.
  obtain ⟨η, hη, hηv⟩ : ∃ η > 0, ∀ k, v k + 2 * η ≤ v' k := by
    obtain ⟨k, hk⟩ := Finite.exists_min fun k => v' k - v k
    exact ⟨(v' k - v k) / 2, half_pos (sub_pos.2 (hlt k)), fun k' => by linarith [hk k']⟩
  obtain ⟨T₄, hT₄⟩ := hv η hη
  have hlarge : ∀ᶠ s : ℕ in atTop, ∀ k,
      (l * n + n) * (v k + η) + D - n * S.payoff A k - x k < s * η :=
    eventually_all.2 fun k =>
      (tendsto_natCast_atTop_atTop.atTop_mul_const hη).eventually_gt_atTop _
  obtain ⟨s, hs, hsT⟩ := (hlarge.and (eventually_ge_atTop T₄)).exists
  obtain ⟨w, hw, hwle⟩ := hgrow (n + s)
  obtain ⟨u, hu, huv⟩ := hT₄ (l * n + (n + s)) (by omega)
  refine not_forall_lt_of_mem_renegotiationSums hu hw fun k => ?_
  have h₁ := (abs_le.1 (huv k)).2
  have h₂ := hwle k
  have h₃ := hsum₂ s k
  have h₄ := hs k
  have h₅ := mul_le_mul_of_nonneg_left (hηv k) (Nat.cast_nonneg (α := ℝ) s)
  push_cast at h₁
  linarith

/-- **A limit with two points is efficient.** Let there be two players with finitely many actions.
Let the average payoffs of renegotiation-proof plans converge to a set `K` that has two different
points. Then no feasible vector is better for both players than a point of `K`.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), Remark 4.6.2, which refers
to Benoit and Krishna (1993). -/
theorem IsRenegotiationLimit.not_forall_lt_of_ne [Fintype N] [Finite S.Profile] {i j : N}
    (hN : ∀ k, k = i ∨ k = j) (hK : S.IsRenegotiationLimit K) {z z' : N → ℝ} (hz : z ∈ K)
    (hz' : z' ∈ K) (hne : z ≠ z') {v : N → ℝ} (hv : v ∈ K) {v' : N → ℝ}
    (hv' : v' ∈ S.feasiblePayoffs) : ¬ ∀ k, v k < v' k := by
  intro hlt
  have key {i j : N} (hN : ∀ k, k = i ∨ k = j) {z z' : N → ℝ} (hz : z ∈ K) (hz' : z' ∈ K)
      (h : z' i < z i) : False := by
    obtain ⟨q, hq, h₁, h₂⟩ : ∃ q ∈ K, q i < z i ∧ q i < v' i := by
      rcases le_total (z' i) (v i) with h' | h'
      · exact ⟨z', hz', h, h'.trans_lt (hlt i)⟩
      · exact ⟨v, hv, h'.trans_lt h, hlt i⟩
    obtain ⟨q', hq', h₃, h₄⟩ : ∃ q' ∈ K, q' j ≤ z j ∧ q' j < v' j := by
      rcases le_total (z j) (v j) with h' | h'
      · exact ⟨z, hz, le_rfl, h'.trans_lt (hlt j)⟩
      · exact ⟨v, hv, h', hlt j⟩
    exact not_forall_lt_of_gap hN (hK.isNear hz) (hK.isNear hq) (hK.isNear hq') (hK.isNear hv) hv'
      h₁ h₃ h₂ h₄ hlt
  have key' {k k' : N} (hN : ∀ r, r = k ∨ r = k') (h : z k ≠ z' k) : False := by
    rcases h.lt_or_gt with h | h
    exacts [key hN hz' hz h, key hN hz hz' h]
  obtain ⟨k, hk⟩ := Function.ne_iff.1 hne
  rcases hN k with rfl | rfl
  exacts [key' hN hk, key' (fun r => (hN r).symm) hk]

/-- **Conflicting equilibria lead to efficiency.** Let there be two players `i` and `j` with
finitely many actions. Let the equilibrium `e` of the stage game be at least as good for `i` as the
equilibrium `e'`, and let `e'` be at least as good for `j` as `e`. Suppose that no feasible vector
gives the payoff from `e` to `i` and the payoff from `e'` to `j`. If the average payoffs of
renegotiation-proof plans converge to a set `K`, then no feasible vector is better for both players
than a point of `K`.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), Proposition 4.6.1. -/
theorem IsRenegotiationLimit.not_forall_lt_of_notMem [Fintype N] [Finite S.Profile] {i j : N}
    (hN : ∀ k, k = i ∨ k = j) (hK : S.IsRenegotiationLimit K) {e e' : S.Profile}
    (he : S.IsNashEquilibrium e) (he' : S.IsNashEquilibrium e')
    (hi : S.payoff e' i ≤ S.payoff e i) (hj : S.payoff e j ≤ S.payoff e' j)
    (hb : ∀ w ∈ S.feasiblePayoffs, ¬(w i = S.payoff e i ∧ w j = S.payoff e' j)) {v : N → ℝ}
    (hv : v ∈ K) {v' : N → ℝ} (hv' : v' ∈ S.feasiblePayoffs) : ¬ ∀ k, v k < v' k := by
  have : Nonempty N := ⟨i⟩
  have : Nonempty S.Profile := ⟨e⟩
  by_cases hone : ∀ w ∈ K, w = v
  swap
  · push Not at hone
    obtain ⟨w, hw, hne⟩ := hone
    exact hK.not_forall_lt_of_ne hN hw hv hne hv hv'
  exfalso
  -- The only limit `v` is at least as good as all equilibria of the stage game, and feasible.
  have hge {d : S.Profile} (hd : S.IsNashEquilibrium d) (k : N) : S.payoff d k ≤ v k := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨T₀, hT₀⟩ := hK.exists_near hε
    obtain ⟨x, hx, hxd⟩ := exists_mem_renegotiationSums_ge hd (T₀ + 1)
    obtain ⟨w, hw, h⟩ := hT₀ (T₀ + 1) (by omega) x hx
    rw [hone w hw] at h
    have h₁ : S.payoff d k ≤ x k / (T₀ + 1 : ℕ) := by
      rw [le_div_iff₀ (by positivity), mul_comm]
      exact hxd k
    linarith [(abs_lt.1 (h k)).2]
  have hfeas : v ∈ S.feasiblePayoffs := by
    have hclosed : IsClosed S.feasiblePayoffs := (Set.finite_range S.payoff).isClosed_convexHull ℝ
    refine hclosed.closure_subset (Metric.mem_closure_iff.2 fun ε hε => ?_)
    obtain ⟨T₀, hT₀⟩ := hK.exists_near hε
    obtain ⟨x, hx, -⟩ := exists_mem_renegotiationSums_ge he (T₀ + 1)
    obtain ⟨w, hw, h⟩ := hT₀ (T₀ + 1) (by omega) x hx
    rw [hone w hw] at h
    obtain ⟨σ, -, hσ⟩ := exists_isSubgamePerfectFor_of_mem hx
    refine ⟨_, FinitelyRepeated.payoff_mem_feasiblePayoffs (Nat.succ_ne_zero T₀) σ, ?_⟩
    rw [dist_comm, dist_pi_lt_iff hε]
    intro k
    rw [Real.dist_eq, FinitelyRepeated.payoff_eq, hσ]
    exact h k
  have hconv : Convex ℝ S.feasiblePayoffs := convex_convexHull ℝ _
  have hmem (d : S.Profile) : S.payoff d ∈ S.feasiblePayoffs := subset_convexHull ℝ _ ⟨d, rfl⟩
  -- A mixture of `v` and the two equilibria gives the impossible vector.
  rcases hj.eq_or_lt with hj | hj
  · exact hb _ (hmem e) ⟨rfl, hj⟩
  rcases hi.eq_or_lt with hi | hi
  · exact hb _ (hmem e') ⟨hi, rfl⟩
  have hα := sub_pos.2 hj
  have hβ := sub_pos.2 hi
  have hγ := sub_nonneg.2 (hge he i)
  have hδ := sub_nonneg.2 (hge he' j)
  set r := (v j - S.payoff e' j) / (S.payoff e' j - S.payoff e j) with hr
  set s := (v i - S.payoff e i) / (S.payoff e i - S.payoff e' i) with hs
  have hr₀ : 0 ≤ r := div_nonneg hδ hα.le
  have hs₀ : 0 ≤ s := div_nonneg hγ hβ.le
  have hr₁ : r * (S.payoff e' j - S.payoff e j) = v j - S.payoff e' j := div_mul_cancel₀ _ hα.ne'
  have hs₁ : s * (S.payoff e i - S.payoff e' i) = v i - S.payoff e i := div_mul_cancel₀ _ hβ.ne'
  have h₁ := (convex_iff_div (𝕜 := ℝ)).1 hconv hfeas (hmem e) zero_le_one hr₀ (by positivity)
  have h₂ := (convex_iff_div (𝕜 := ℝ)).1 hconv h₁ (hmem e') (show 0 ≤ 1 + r by positivity) hs₀
    (by positivity)
  refine hb _ h₂ ⟨?_, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
    linarith
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
    linarith

end

end GameTheoryLib.StrategicGame
