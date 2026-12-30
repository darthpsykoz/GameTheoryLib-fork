module

public import GameTheoryLib.Information.Experiments.Defs
public import GameTheoryLib.MathlibExtras.RelativeEntropy
public import GameTheoryLib.NormalForm.TwoPlayer

import GameTheoryLib.MathlibExtras.Mixture
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Compression against nature

A letter is drawn from one of several known distributions, but it is not known from which one. A
code gives every letter a length. Its redundancy is the average length in excess of the entropy.
Nature picks the distribution, and the coder wants a small redundancy in every case.

This zero-sum game has a saddle point. Its value is the largest average relative entropy between the
distributions and their mixture. This number is the capacity of the channel from the index of the
distribution to the letter. The best code belongs to the mixture for the worst prior of nature.

Lengths are real numbers and are measured in nats. Rounding them up to integers, after a change of
unit, would cost at most one bit.
-/

namespace GameTheoryLib

public section

open Convexity MathlibExtras Real Filter Topology

variable {X Y : Type*} [Fintype Y]

/-- Lengths in nats that satisfy the inequality of Kraft.

Reference: Cover & Thomas, *Elements of Information Theory* (2nd ed., 2006), Section 13.1. -/
@[expose]
def IsCodeLength (l : Y → ℝ) : Prop := ∑ y, exp (-l y) ≤ 1

/-- The average length of the code in excess of the entropy of the distribution.

Reference: Cover & Thomas, *Elements of Information Theory* (2nd ed., 2006), equation (13.2). -/
@[expose]
noncomputable def redundancy (p : StdSimplex ℝ Y) (l : Y → ℝ) : ℝ :=
  ∑ y, p.weights y * (l y + log (p.weights y))

/-- If a distribution gives weight to every letter, its logarithms are code lengths. -/
theorem isCodeLength_neg_log {q : StdSimplex ℝ Y} (hq : ∀ y, 0 < q.weights y) :
    IsCodeLength fun y => -log (q.weights y) := by
  simp only [IsCodeLength, neg_neg, exp_log (hq _), StdSimplex.total_of_fintype, le_refl]

/-- The redundancy of a code for the distribution `q` is a relative entropy.

Reference: Cover & Thomas, *Elements of Information Theory* (2nd ed., 2006), equation (13.6). -/
theorem redundancy_neg_log {p q : StdSimplex ℝ Y} (h : ∀ y, 0 < p.weights y → 0 < q.weights y) :
    redundancy p (fun y => -log (q.weights y)) = relEntropy p q := by
  refine Finset.sum_congr rfl fun y _ => ?_
  rcases (p.weights_nonneg y).eq_or_lt with hy | hy
  · rw [← hy, zero_mul, zero_mul]
  · rw [log_div hy.ne' (h y hy).ne']
    ring

/-- No code beats the entropy. -/
theorem redundancy_nonneg (p : StdSimplex ℝ Y) {l : Y → ℝ} (hl : IsCodeLength l) :
    0 ≤ redundancy p l := by
  have key (y : Y) : p.weights y - exp (-l y) ≤ p.weights y * (l y + log (p.weights y)) := by
    rcases (p.weights_nonneg y).eq_or_lt with hy | hy
    · rw [← hy, zero_mul, zero_sub]
      exact neg_nonpos.mpr (exp_pos _).le
    · have h₁ := log_le_sub_one_of_pos (div_pos (exp_pos (-l y)) hy)
      rw [log_div (exp_pos _).ne' hy.ne', log_exp] at h₁
      have h₂ := mul_le_mul_of_nonneg_left h₁ hy.le
      rw [mul_sub_one, mul_div_cancel₀ _ hy.ne'] at h₂
      linarith
  have h := Finset.sum_le_sum fun y (_ : y ∈ Finset.univ) => key y
  rw [Finset.sum_sub_distrib, StdSimplex.total_of_fintype] at h
  exact (sub_nonneg.mpr hl).trans h

/-- The average relative entropy between the distributions and their mixture, if the index is drawn
from `r`. This is the mutual information between the index and the letter.

Reference: Cover & Thomas, *Elements of Information Theory* (2nd ed., 2006), equation (13.15). -/
@[expose]
noncomputable def informationGain (W : Experiment X Y) (r : StdSimplex ℝ X) : ℝ :=
  r.iConvexComb fun x => relEntropy (W x) (r.iConvexComb W)

section Mixture

variable (W : Experiment X Y) (r : StdSimplex ℝ X)

omit [Fintype Y] in
private theorem weights_mix_pos {W : Experiment X Y} {r : StdSimplex ℝ X} {x : X}
    (hx : x ∈ r.weights.support) {y : Y} (hy : 0 < (W x).weights y) :
    0 < (r.iConvexComb W).weights y := by
  rw [weights_iConvexComb_apply, iConvexComb_eq_sum]
  exact Finset.sum_pos' (fun j _ => mul_nonneg (r.weights_nonneg j) ((W j).weights_nonneg y))
    ⟨x, hx, mul_pos ((r.weights_nonneg x).lt_of_ne' (Finsupp.mem_support_iff.mp hx)) hy⟩

private theorem sum_mix_mul (f : Y → ℝ) : ∑ y, (r.iConvexComb W).weights y * f y =
    r.iConvexComb fun x => ∑ y, (W x).weights y * f y := by
  rw [iConvexComb_finsetSum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [weights_iConvexComb_apply, mul_comm, ← iConvexComb_const_mul]
  simp only [mul_comm (f y)]

/-- The average redundancy of a code is the information gain plus the redundancy for the mixture. -/
theorem iConvexComb_redundancy (l : Y → ℝ) : (r.iConvexComb fun x => redundancy (W x) l) =
    informationGain W r + redundancy (r.iConvexComb W) l := by
  rw [redundancy, sum_mix_mul, informationGain, ← iConvexComb_add]
  refine iConvexComb_congr fun x hx => ?_
  rw [redundancy, relEntropy, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  rcases ((W x).weights_nonneg y).eq_or_lt with hy | hy
  · simp [← hy]
  · rw [log_div hy.ne' (weights_mix_pos (Finsupp.mem_support_iff.mpr hx) hy).ne']
    ring

/-- If the prior is known, every code has at least the information gain as its average redundancy.

Reference: Cover & Thomas, *Elements of Information Theory* (2nd ed., 2006), equation (13.23). -/
theorem informationGain_le {l : Y → ℝ} (hl : IsCodeLength l) :
    informationGain W r ≤ r.iConvexComb fun x => redundancy (W x) l := by
  rw [iConvexComb_redundancy]
  exact le_add_of_nonneg_right (redundancy_nonneg _ hl)

/-- The information gain is not negative. -/
theorem informationGain_nonneg : 0 ≤ informationGain W r := by
  rw [← iConvexComb_const r (0 : ℝ)]
  exact iConvexComb_mono fun x hx => relEntropy_nonneg fun _ => weights_mix_pos hx

private theorem informationGain_eq : informationGain W r =
    (r.iConvexComb fun x => ∑ y, (W x).weights y * log ((W x).weights y)) -
      ∑ y, (r.iConvexComb W).weights y * log ((r.iConvexComb W).weights y) := by
  have h := iConvexComb_redundancy W r 0
  simp only [redundancy, Pi.zero_apply, zero_add] at h
  exact eq_sub_of_add_eq h.symm

private theorem continuous_informationGain [Finite X] : Continuous (informationGain W) := by
  let := Fintype.ofFinite X
  simp only [funext (informationGain_eq W), weights_iConvexComb_apply, iConvexComb_eq_univ_sum]
  have h (x : X) := StdSimplex.continuous_weights_apply ℝ x
  exact (continuous_finsetSum _ fun x _ => (h x).mul continuous_const).sub
    (continuous_finsetSum _ fun y _ => continuous_mul_log.comp
      (continuous_finsetSum _ fun x _ => (h x).mul continuous_const))

/-- Some prior makes the information gain as large as possible. -/
theorem exists_forall_informationGain_le [Finite X] [Nonempty X] :
    ∃ r, ∀ r', informationGain W r' ≤ informationGain W r := by
  obtain ⟨r, -, hr⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
    (continuous_informationGain W).continuousOn
  exact ⟨r, fun r' => hr (Set.mem_univ r')⟩

variable {W r}

/-- For the worst prior, the mixture gives weight to every letter that some distribution uses. No
distribution is further away from the mixture than on average.

Reference: Cover & Thomas, *Elements of Information Theory* (2nd ed., 2006), Theorem 13.1.1. -/
theorem relEntropy_le_informationGain (hr : ∀ r', informationGain W r' ≤ informationGain W r)
    (x : X) : (∀ y, 0 < (W x).weights y → 0 < (r.iConvexComb W).weights y) ∧
      relEntropy (W x) (r.iConvexComb W) ≤ informationGain W r := by
  set q := r.iConvexComb W
  set c := informationGain W r
  -- Move a small weight `t` of the prior to `x`.
  let u (t : ℝ) (y : Y) : ℝ := (1 - t) * q.weights y + t * (W x).weights y
  have hstep (t : ℝ) (h₀ : 0 < t) (h₁ : t < 1) :
      ∑ y, (W x).weights y * (log ((W x).weights y) - log (u t y)) ≤ c := by
    let r' := mix r (.single x) t
    have hlin (f : X → ℝ) : r'.iConvexComb f = (1 - t) * r.iConvexComb f + t * f x := by
      rw [iConvexComb_mix _ _ ⟨h₀.le, h₁.le⟩, iConvexComb_single]
    have hu (y : Y) : (r'.iConvexComb W).weights y = u t y := by
      rw [weights_iConvexComb_apply, hlin, ← weights_iConvexComb_apply]
    -- Use the code for the new mixture.
    let l (y : Y) : ℝ := -log (u t y)
    have h₂ := hlin fun x => redundancy (W x) l
    rw [iConvexComb_redundancy, iConvexComb_redundancy] at h₂
    have h₃ : redundancy (r'.iConvexComb W) l = 0 := by
      refine Finset.sum_eq_zero fun y _ => ?_
      rw [hu, neg_add_cancel, mul_zero]
    have h₄ : 0 ≤ redundancy q l := by
      have h₅ : redundancy q l = relEntropy q (r'.iConvexComb W) := by
        rw [← redundancy_neg_log fun y hy => ?_]
        · simp only [hu, l]
        · rw [hu]
          exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr h₁) hy)
            (mul_nonneg h₀.le ((W x).weights_nonneg y))
      rw [h₅]
      refine relEntropy_nonneg fun y hy => ?_
      rw [hu]
      exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr h₁) hy)
        (mul_nonneg h₀.le ((W x).weights_nonneg y))
    have h₆ : redundancy (W x) l ≤ c := by
      have h₇ := hr r'
      rw [h₃, add_zero] at h₂
      have h₈ := mul_nonneg (sub_pos.mpr h₁).le h₄
      refine le_of_mul_le_mul_left (a := t) ?_ h₀
      change _ = (1 - t) * (c + _) + _ at h₂
      linarith
    refine (Finset.sum_congr rfl fun y _ => ?_).trans_le h₆
    ring
  have hu₀ (y : Y) (t : ℝ) (h₀ : 0 < t) (h₁ : t < 1) (hy : 0 < (W x).weights y) : 0 < u t y :=
    add_pos_of_nonneg_of_pos (mul_nonneg (sub_pos.mpr h₁).le (q.weights_nonneg y)) (mul_pos h₀ hy)
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ t < 1 := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds one_pos)] with t h h'
    exact ⟨h, h'⟩
  have hcont (y : Y) : Tendsto (fun t => u t y) (𝓝[>] 0) (𝓝 (q.weights y)) := by
    have : Continuous fun t => u t y := by fun_prop
    simpa [u] using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  classical
  have hpos (y : Y) (hy : 0 < (W x).weights y) : 0 < q.weights y := by
    refine (q.weights_nonneg y).lt_of_ne fun h => ?_
    -- Otherwise the term of `y` would be unbounded, and the other terms are bounded below.
    have hbound : ∀ᶠ t : ℝ in 𝓝[>] 0,
        (W x).weights y * (log ((W x).weights y) - log (u t y)) ≤ c + 1 := by
      filter_upwards [hev] with t ⟨h₀, h₁⟩
      have hother (z : Y) : (W x).weights z - u t z ≤
          (W x).weights z * (log ((W x).weights z) - log (u t z)) := by
        rcases ((W x).weights_nonneg z).eq_or_lt with hz | hz
        · rw [← hz, zero_mul, zero_sub]
          exact neg_nonpos.mpr (add_nonneg (mul_nonneg (sub_pos.mpr h₁).le (q.weights_nonneg z))
            (mul_nonneg h₀.le ((W x).weights_nonneg z)))
        · have h₂ := log_le_sub_one_of_pos (div_pos (hu₀ z t h₀ h₁ hz) hz)
          rw [log_div (hu₀ z t h₀ h₁ hz).ne' hz.ne'] at h₂
          have h₃ := mul_le_mul_of_nonneg_left h₂ hz.le
          rw [mul_sub_one, mul_div_cancel₀ _ hz.ne'] at h₃
          linarith
      have htot : ∑ z, u t z = 1 := by
        simp only [u, Finset.sum_add_distrib, ← Finset.mul_sum, StdSimplex.total_of_fintype]
        ring
      have h₄ := Finset.sum_le_sum fun z (_ : z ∈ Finset.univ.erase y) => hother z
      have h₅ := Finset.add_sum_erase Finset.univ
        (fun z => (W x).weights z * (log ((W x).weights z) - log (u t z))) (Finset.mem_univ y)
      have h₆ := Finset.add_sum_erase Finset.univ (fun z => (W x).weights z - u t z)
        (Finset.mem_univ y)
      have h₁₀ : ∑ z, ((W x).weights z - u t z) = 0 := by
        rw [Finset.sum_sub_distrib, htot, StdSimplex.total_of_fintype, sub_self]
      have h₇ := (W x).weights_apply_le_one y
      have h₈ := hu₀ y t h₀ h₁ hy
      have h₉ := hstep t h₀ h₁
      linarith
    have hbot : Tendsto (fun t => log (u t y)) (𝓝[>] 0) atBot := by
      refine tendsto_log_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨h ▸ hcont y, ?_⟩)
      filter_upwards [hev] with t ⟨h₀, h₁⟩
      exact hu₀ y t h₀ h₁ hy
    obtain ⟨t, h₁, h₂⟩ := (hbound.and (hbot.eventually_lt_atBot
      (log ((W x).weights y) - (c + 1) / (W x).weights y))).exists
    rw [← le_div_iff₀' hy] at h₁
    linarith
  refine ⟨hpos, ?_⟩
  have hlim : Tendsto (fun t => ∑ y, (W x).weights y * (log ((W x).weights y) - log (u t y)))
      (𝓝[>] 0) (𝓝 (relEntropy (W x) q)) := by
    refine tendsto_finsetSum _ fun y _ => ?_
    rcases ((W x).weights_nonneg y).eq_or_lt with hy | hy
    · simp [← hy]
    · rw [log_div hy.ne' (hpos y hy).ne']
      exact ((((continuousAt_log (hpos y hy).ne').tendsto.comp (hcont y)).const_sub _).const_mul _)
  exact le_of_tendsto hlim (hev.mono fun t ht => hstep t ht.1 ht.2)

/-- A prior is the worst one iff no distribution is further away from its mixture than on average.

Reference: Cover & Thomas, *Elements of Information Theory* (2nd ed., 2006), Theorem 13.1.1. -/
theorem forall_informationGain_le_iff : (∀ r', informationGain W r' ≤ informationGain W r) ↔
    ∀ x, (∀ y, 0 < (W x).weights y → 0 < (r.iConvexComb W).weights y) ∧
      relEntropy (W x) (r.iConvexComb W) ≤ informationGain W r := by
  refine ⟨relEntropy_le_informationGain, fun h r' => ?_⟩
  have h₁ := iConvexComb_redundancy W r' fun y => -log ((r.iConvexComb W).weights y)
  simp only [redundancy_neg_log (h _).1] at h₁
  have hpos (y : Y) (hy : 0 < (r'.iConvexComb W).weights y) :
      0 < (r.iConvexComb W).weights y := by
    by_contra h₂
    have h₃ (x : X) : (W x).weights y = 0 :=
      le_antisymm (not_lt.mp fun h₄ => h₂ ((h x).1 y h₄)) ((W x).weights_nonneg y)
    rw [weights_iConvexComb_apply] at hy
    simp only [h₃, iConvexComb_const, lt_irrefl] at hy
  rw [redundancy_neg_log hpos] at h₁
  have h₅ : (r'.iConvexComb fun x => relEntropy (W x) (r.iConvexComb W)) ≤ informationGain W r :=
    (iConvexComb_mono fun x _ => (h x).2).trans_eq (iConvexComb_const r' _)
  linarith [relEntropy_nonneg hpos]

end Mixture

/-- The zero-sum game in which the coder picks lengths, and nature picks a prior on the
distributions. The coder minimizes the average redundancy.

Reference: Cover & Thomas, *Elements of Information Theory* (2nd ed., 2006), equation (13.27). -/
@[expose]
noncomputable def redundancyGame (W : Experiment X Y) :
    ZeroSumGame {l : Y → ℝ // IsCodeLength l} (StdSimplex ℝ X) ℝ where
  cost l r := r.iConvexComb fun x => redundancy (W x) l

@[simp]
theorem redundancyGame_cost (W : Experiment X Y) (l : {l : Y → ℝ // IsCodeLength l})
    (r : StdSimplex ℝ X) :
    (redundancyGame W).cost l r = r.iConvexComb fun x => redundancy (W x) l := rfl

variable {W : Experiment X Y}

/-- Take a prior with the largest information gain. The code for its mixture and this prior are a
saddle point, if the mixture uses all letters.

Reference: Cover & Thomas, *Elements of Information Theory* (2nd ed., 2006), Theorem 13.1.1. -/
theorem isSaddlePoint_redundancyGame {r : StdSimplex ℝ X}
    (hr : ∀ r', informationGain W r' ≤ informationGain W r)
    (hq : ∀ y, 0 < (r.iConvexComb W).weights y) :
    (redundancyGame W).IsSaddlePoint ⟨_, isCodeLength_neg_log hq⟩ r := by
  intro l r'
  refine le_trans ?_ (informationGain_le W r l.2)
  rw [redundancyGame_cost, ← iConvexComb_const r' (informationGain W r)]
  refine iConvexComb_mono fun x _ => ?_
  rw [redundancy_neg_log fun y _ => hq y]
  exact (relEntropy_le_informationGain hr x).2

/-- **Compression against nature.** If every letter is possible, the coder and nature have a saddle
point.

Reference: Cover & Thomas, *Elements of Information Theory* (2nd ed., 2006), Theorem 13.1.1. -/
theorem exists_isSaddlePoint_redundancyGame [Finite X] [Nonempty X]
    (h : ∀ y, ∃ x, 0 < (W x).weights y) : ∃ l r, (redundancyGame W).IsSaddlePoint l r ∧
      ∀ r', informationGain W r' ≤ informationGain W r := by
  obtain ⟨r, hr⟩ := exists_forall_informationGain_le W
  have hq (y : Y) : 0 < (r.iConvexComb W).weights y :=
    let ⟨x, hx⟩ := h y
    (relEntropy_le_informationGain hr x).1 y hx
  exact ⟨_, r, isSaddlePoint_redundancyGame hr hq, hr⟩

/-- **Redundancy is capacity.** The largest information gain, which is the capacity of the channel
`W`, is the greatest lower bound of the redundancies that a code can guarantee. Letters that never
occur are allowed.

Reference: Cover & Thomas, *Elements of Information Theory* (2nd ed., 2006), Theorem 13.1.1. -/
theorem isGLB_redundancy [Finite X] [Nonempty X] :
    IsGLB {c | ∃ l, IsCodeLength l ∧ ∀ x, redundancy (W x) l ≤ c} (⨆ r, informationGain W r) := by
  obtain ⟨r, hr⟩ := exists_forall_informationGain_le W
  have hsup : ⨆ r, informationGain W r = informationGain W r :=
    le_antisymm (ciSup_le hr) (le_ciSup ⟨_, Set.forall_mem_range.mpr hr⟩ r)
  rw [hsup]
  constructor
  · rintro c ⟨l, hl, h⟩
    refine (informationGain_le W r hl).trans ?_
    rw [← iConvexComb_const r c]
    exact iConvexComb_mono fun x _ => h x
  · intro b hb
    set q := r.iConvexComb W
    set n : ℝ := (Fintype.card Y : ℝ)
    have hn : 0 < n := by
      obtain ⟨y⟩ := q.nonempty
      exact Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨y⟩)
    -- Mix the best code with a small uniform part, so that all lengths are finite.
    have hstep (t : ℝ) (h₀ : 0 < t) (h₁ : t < 1) : b ≤ informationGain W r - log (1 - t) := by
      have ht := sub_pos.mpr h₁
      have hv (y : Y) : 0 < (1 - t) * q.weights y + t / n :=
        add_pos_of_nonneg_of_pos (mul_nonneg ht.le (q.weights_nonneg y)) (div_pos h₀ hn)
      refine hb ⟨fun y => -log ((1 - t) * q.weights y + t / n), ?_, fun x => ?_⟩
      · simp only [IsCodeLength, neg_neg, exp_log (hv _), Finset.sum_add_distrib,
          ← Finset.mul_sum, StdSimplex.total_of_fintype, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul]
        rw [mul_div_cancel₀ _ hn.ne']
        linarith
      · have hx := relEntropy_le_informationGain hr x
        rw [← redundancy_neg_log hx.1] at hx
        have h₂ : log (1 - t) = ∑ y, (W x).weights y * log (1 - t) := by
          rw [← Finset.sum_mul, StdSimplex.total_of_fintype, one_mul]
        refine le_trans ?_ (sub_le_sub_right hx.2 _)
        rw [h₂, redundancy, redundancy, ← Finset.sum_sub_distrib]
        refine Finset.sum_le_sum fun y _ => ?_
        rcases ((W x).weights_nonneg y).eq_or_lt with hy | hy
        · simp [← hy]
        · have hqy := hx.1 y hy
          have h₃ : log ((1 - t) * q.weights y) ≤ log ((1 - t) * q.weights y + t / n) :=
            log_le_log (mul_pos ht hqy) (le_add_of_nonneg_right (div_pos h₀ hn).le)
          rw [log_mul ht.ne' hqy.ne'] at h₃
          rw [← mul_sub]
          exact mul_le_mul_of_nonneg_left (by linarith) hy.le
    have hlim : Tendsto (fun t : ℝ => informationGain W r - log (1 - t)) (𝓝[>] 0)
        (𝓝 (informationGain W r)) := by
      have : ContinuousAt (fun t : ℝ => informationGain W r - log (1 - t)) 0 := by
        refine continuousAt_const.sub (ContinuousAt.log (by fun_prop) (by norm_num))
      simpa using this.tendsto.mono_left nhdsWithin_le_nhds
    refine ge_of_tendsto hlim ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds one_pos)] with t h h'
    exact hstep t h h'

end

end GameTheoryLib
