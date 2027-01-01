module

public import GameTheoryLib.Coalitional.Bargaining.KalaiSmorodinsky
public import GameTheoryLib.Coalitional.Bargaining.Nash
public import GameTheoryLib.Coalitional.Bargaining.Proportional

import GameTheoryLib.Coalitional.Bargaining.NewPlayers
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# A new disagreement point

What happens in a bargain if the players get other payoffs without an agreement? The set of possible
agreements stays the same. The new game keeps the agreements which are not worse than the new
disagreement point for any player (`moveDisagreement`).

**One player gets a better fallback position.** This player does not lose: at the Nash solution
(`nashSolution_le_moveDisagreement`), at the Kalai–Smorodinsky solution
(`kalaiSmorodinsky_le_moveDisagreement`) and at the proportional solutions. At the proportional
solutions, nobody else gains (`proportional_moveDisagreement`). This is different for the Nash
solution, see the example `ThreeLinks`.

**The disagreement point is uncertain.** At a proportional solution, each player prefers to agree
now for the mean of the two disagreement points, and not to wait (`le_proportional_mix`).

**The disagreement point moves towards the agreement.** Then the Nash solution and the proportional
solutions do not change (`nashSolution_moveDisagreement_eq`, `proportional_moveDisagreement_eq`).

Reference: Thomson, *Cooperative models of bargaining*, in: *Handbook of Game Theory* 2 (1994),
ch. 35, §§5.1–5.2. The chapter states these facts without proofs, and the proofs here are our own.
-/

namespace GameTheoryLib

namespace BargainingGame

public section

variable {N : Type*}

/-- The bargaining game with the disagreement point `d`. The players only look at agreements which
are not worse than `d` for anybody.

Reference: Thomson, *Cooperative models of bargaining* (1994), §5. -/
@[expose] def moveDisagreement (G : BargainingGame N) (d : N → ℝ) (hd : d ∈ G.alternatives)
    (h : ∃ x ∈ G.alternatives, ∀ i, d i < x i) : BargainingGame N where
  alternatives := G.alternatives ∩ Set.Ici d
  disagreement := d
  isCompact := G.isCompact.inter_right isClosed_Ici
  convex := G.convex.inter fun x hx y hy a b ha hb hab i => by
    have h₁ := mul_le_mul_of_nonneg_left (hx i) ha
    have h₂ := mul_le_mul_of_nonneg_left (hy i) hb
    have h₃ : d i = a * d i + b * d i := by rw [← add_mul, hab, one_mul]
    exact h₃.trans_le (add_le_add h₁ h₂)
  disagreement_mem := ⟨hd, Set.mem_Ici.2 le_rfl⟩
  exists_lt := h.imp fun _ hx => ⟨⟨hx.1, fun i => (hx.2 i).le⟩, hx.2⟩

variable {G : BargainingGame N} {d : N → ℝ} {hd : d ∈ G.alternatives}
  {h : ∃ x ∈ G.alternatives, ∀ i, d i < x i}

/-- If the players can give up a part of their gains, then they can still do so. -/
theorem IsComprehensive.moveDisagreement (hG : G.IsComprehensive) :
    (G.moveDisagreement d hd h).IsComprehensive := fun x hx =>
  ⟨hx.2, fun y hy hyx => ⟨(hG x hx.1).2 y ((hG d hd).1.trans hy) hyx, hy⟩⟩

/-! ### One player gets a better fallback position -/

/-- **The Nash solution.** A player with a better disagreement payoff does not lose.

Reference: Thomson, *Cooperative models of bargaining* (1994), §5.1, disagreement point
monotonicity. -/
theorem nashSolution_le_moveDisagreement [Fintype N] {i : N} (hi : G.disagreement i ≤ d i)
    (hj : ∀ j ≠ i, d j = G.disagreement j) :
    G.nashSolution i ≤ (G.moveDisagreement d hd h).nashSolution i := by
  classical
  set H := G.moveDisagreement d hd h with hH
  have hx := G.isNashSolution_nashSolution
  have hy := H.isNashSolution_nashSolution
  set x := G.nashSolution
  set y := H.nashSolution
  by_contra! hlt
  rcases hi.eq_or_lt with hi | hi
  · have hd' : d = G.disagreement := funext fun j => by
      rcases eq_or_ne j i with rfl | hji
      exacts [hi.symm, hj j hji]
    have hxH : H.IsNashSolution x := by
      subst hd'
      exact ⟨⟨hx.1, fun j => (hx.lt j).le⟩, fun j => (hx.lt j).le, fun z hz => hx.2.2 z hz.1⟩
    exact hlt.ne (congrFun (hy.unique hxH) i)
  have hdy (j : N) : d j < y j := hy.lt j
  have hdx (j : N) : d j < x j := by
    rcases eq_or_ne j i with rfl | hji
    · exact (hdy j).trans hlt
    · exact hj j hji ▸ hx.lt j
  -- Both agreements are possible in both games, so we can compare the products of the gains.
  have h₁ := hx.2.2 y hy.1.1 fun j => by
    rcases eq_or_ne j i with rfl | hji
    · exact (hi.trans (hdy j)).le
    · exact hj j hji ▸ (hdy j).le
  have h₂ := hy.2.2 x ⟨hx.1, fun j => (hdx j).le⟩ fun j => (hdx j).le
  have hprod (z : N → ℝ) : ∏ j ∈ Finset.univ.erase i, (z j - G.disagreement j) =
      ∏ j ∈ Finset.univ.erase i, (z j - d j) :=
    Finset.prod_congr rfl fun j hji => by rw [hj j (Finset.ne_of_mem_erase hji)]
  simp only [nashProduct] at h₁ h₂
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), hprod, hprod] at h₁
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)] at h₂
  change (x i - d i) * _ ≤ (y i - d i) * _ at h₂
  have hP : 0 < ∏ j ∈ Finset.univ.erase i, (x j - d j) :=
    Finset.prod_pos fun j _ => sub_pos.2 (hdx j)
  have hQ : 0 < ∏ j ∈ Finset.univ.erase i, (y j - d j) :=
    Finset.prod_pos fun j _ => sub_pos.2 (hdy j)
  change (y i - G.disagreement i) * ∏ j ∈ Finset.univ.erase i, (y j - d j) ≤ _ at h₁
  set P := ∏ j ∈ Finset.univ.erase i, (x j - d j)
  set Q := ∏ j ∈ Finset.univ.erase i, (y j - d j)
  have h₃ : P < Q := by
    by_contra! hQP
    have h₄ : (y i - d i) * Q < (x i - d i) * P :=
      mul_lt_mul (sub_lt_sub_right hlt _) hQP hQ (sub_pos.2 (hdx i)).le
    exact h₂.not_gt h₄
  change (x i - d i) * P ≤ (y i - d i) * Q at h₂
  linarith [mul_pos (sub_pos.2 hi) (sub_pos.2 h₃)]

/-- **The Kalai–Smorodinsky solution.** A player with a better disagreement payoff does not lose.

Reference: Thomson, *Cooperative models of bargaining* (1994), §5.1, disagreement point
monotonicity. -/
theorem kalaiSmorodinsky_le_moveDisagreement [Finite N] [Nonempty N] (hG : G.IsComprehensive)
    {i : N} (hi : G.disagreement i ≤ d i) (hj : ∀ j ≠ i, d j = G.disagreement j) :
    G.kalaiSmorodinsky i ≤ (G.moveDisagreement d hd h).kalaiSmorodinsky i := by
  classical
  set H := G.moveDisagreement d hd h
  by_contra! hlt
  have hdH : H.disagreement = d := rfl
  -- The player `i` can still reach the same payoff, and nobody can reach more than before.
  have hu (j : N) : H.utopia j ≤ G.utopia j := by
    obtain ⟨z, hz, hzj⟩ := H.exists_eq_utopia j
    exact hzj ▸ le_utopia hz.1 j
  have hui : H.utopia i = G.utopia i := by
    refine (hu i).antisymm ?_
    obtain ⟨z, hz, hzi⟩ := G.exists_eq_utopia i
    have hz₀ := (hG z hz).1
    have hdz : d i ≤ z i := hzi ▸ le_utopia hd i
    have hmem : Function.update d i (z i) ∈ H.alternatives := by
      refine ⟨(hG z hz).2 _ (fun j => ?_) fun j => ?_, fun j => ?_⟩ <;>
        rcases eq_or_ne j i with rfl | hji
      · simpa using hz₀ j
      · simp [hji, hj j hji]
      · simp
      · simpa [hji, hj j hji] using hz₀ j
      · simpa using hdz
      · simp [hji]
    simpa [hzi] using le_utopia hmem i
  have hpos := sub_pos.2 (G.disagreement_lt_utopia i)
  have hlt' := hlt
  rw [kalaiSmorodinsky, kalaiSmorodinsky, shareOfUtopia_apply, shareOfUtopia_apply, hui,
    hdH] at hlt'
  have hposH : 0 < G.utopia i - d i := hui ▸ sub_pos.2 (H.disagreement_lt_utopia i)
  have ht : H.maxShare < G.maxShare := by
    by_contra! hle
    nlinarith [mul_le_mul_of_nonneg_right hle hposH.le,
      mul_nonneg (sub_nonneg.2 G.maxShare_le_one) (sub_nonneg.2 hi)]
  -- So the old solution is better for everybody than the new one.
  have hall (j : N) : H.kalaiSmorodinsky j < G.kalaiSmorodinsky j := by
    rcases eq_or_ne j i with rfl | hji
    · exact hlt
    · have h₁ := sub_pos.2 (G.disagreement_lt_utopia j)
      rw [kalaiSmorodinsky, kalaiSmorodinsky, shareOfUtopia_apply, shareOfUtopia_apply, hdH,
        hj j hji]
      have h₂ := mul_le_mul_of_nonneg_left (sub_le_sub_right (hu j) (G.disagreement j))
        H.maxShare_nonneg
      have h₃ := mul_lt_mul_of_pos_right ht h₁
      linarith
  exact isWeaklyEfficient_kalaiSmorodinsky hG.moveDisagreement _
    ⟨G.kalaiSmorodinsky_mem, fun j => (H.kalaiSmorodinsky_mem.2 j).trans (hall j).le⟩ hall

/-- **The proportional solutions.** A player with a better disagreement payoff does not lose, and no
other player gains.

Reference: Thomson, *Cooperative models of bargaining* (1994), §5.1, the stronger condition. -/
theorem proportional_moveDisagreement [Finite N] [Nonempty N] (hG : G.IsComprehensive)
    {p : N → ℝ} (hp : ∀ i, 0 < p i) {i : N} (hi : G.disagreement i ≤ d i)
    (hj : ∀ j ≠ i, d j = G.disagreement j) :
    G.proportional p i ≤ (G.moveDisagreement d hd h).proportional p i ∧
      ∀ j ≠ i, (G.moveDisagreement d hd h).proportional p j ≤ G.proportional p j := by
  set H := G.moveDisagreement d hd h
  have hdH : H.disagreement = d := rfl
  have hle : G.disagreement ≤ d := fun j => by
    rcases eq_or_ne j i with rfl | hji
    exacts [hi, (hj j hji).ge]
  have ht : H.maxGain p ≤ G.maxGain p := by
    refine (G.maxGain_isGreatest hp).2 ((hG _ (H.proportional_mem hp).1).2 _ (fun j => ?_)
      fun j => ?_)
    · exact le_add_of_nonneg_right (mul_nonneg (maxGain_pos hG.moveDisagreement hp).le (hp j).le)
    · exact add_le_add_left (hle j) _
  have hother (j : N) (hji : j ≠ i) : H.proportional p j ≤ G.proportional p j := by
    rw [proportional_apply, proportional_apply, hdH, hj j hji]
    have := mul_le_mul_of_nonneg_right ht (hp j).le
    linarith
  refine ⟨?_, hother⟩
  by_contra! hlt
  have ht' : H.maxGain p < G.maxGain p := by
    refine lt_of_le_of_ne ht fun heq => hlt.not_ge ?_
    rw [proportional_apply, proportional_apply, hdH, heq]
    linarith
  have hall (j : N) : H.proportional p j < G.proportional p j := by
    rcases eq_or_ne j i with rfl | hji
    · exact hlt
    · rw [proportional_apply, proportional_apply, hdH, hj j hji]
      have := mul_lt_mul_of_pos_right ht' (hp j)
      linarith
  exact isWeaklyEfficient_proportional hG.moveDisagreement hp _
    ⟨G.proportional_mem hp, fun j => ((H.proportional_mem hp).2 j).trans (hall j).le⟩ hall

/-! ### An uncertain disagreement point -/

/-- **It is better to agree now.** The disagreement point will be `d₁` or `d₂`. At a proportional
solution, each player gets at least as much with the mean `d` of both points as the mean of the
payoffs after waiting.

Reference: Thomson, *Cooperative models of bargaining* (1994), §5.2, disagreement point
concavity. -/
theorem le_proportional_mix [Nonempty N] {p : N → ℝ} (hp : ∀ i, 0 < p i) {d₁ d₂ : N → ℝ}
    {hd₁ : d₁ ∈ G.alternatives} {h₁ : ∃ x ∈ G.alternatives, ∀ i, d₁ i < x i}
    {hd₂ : d₂ ∈ G.alternatives} {h₂ : ∃ x ∈ G.alternatives, ∀ i, d₂ i < x i} {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (hmix : d = a • d₁ + b • d₂) :
    a • (G.moveDisagreement d₁ hd₁ h₁).proportional p +
      b • (G.moveDisagreement d₂ hd₂ h₂).proportional p ≤
        (G.moveDisagreement d hd h).proportional p := by
  set G₁ := G.moveDisagreement d₁ hd₁ h₁
  set G₂ := G.moveDisagreement d₂ hd₂ h₂
  set H := G.moveDisagreement d hd h
  have heq : H.disagreement + (a * G₁.maxGain p + b * G₂.maxGain p) • p =
      a • G₁.proportional p + b • G₂.proportional p := by
    funext i
    change d i + _ = a * (d₁ i + _) + b * (d₂ i + _)
    rw [hmix]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hm₁ := G₁.proportional_mem hp
  have hm₂ := G₂.proportional_mem hp
  have hle : a * G₁.maxGain p + b * G₂.maxGain p ≤ H.maxGain p := by
    refine (H.maxGain_isGreatest hp).2 (?_ : _ ∈ H.alternatives)
    rw [heq]
    refine ⟨G.convex hm₁.1 hm₂.1 ha hb hab, ?_⟩
    rw [Set.mem_Ici, hmix]
    exact fun i => add_le_add (mul_le_mul_of_nonneg_left (hm₁.2 i) ha)
      (mul_le_mul_of_nonneg_left (hm₂.2 i) hb)
  rw [← heq]
  intro i
  have := mul_le_mul_of_nonneg_right hle (hp i).le
  simp only [proportional_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linarith

/-! ### A move towards the agreement -/

/-- **The Nash solution does not change** if the disagreement point moves towards it.

Reference: Thomson, *Cooperative models of bargaining* (1994), §5.2, star-shaped inverse. -/
theorem nashSolution_moveDisagreement_eq [Fintype N] {t : ℝ} (ht : 0 < t)
    (hmix : d = t • G.disagreement + (1 - t) • G.nashSolution) :
    (G.moveDisagreement d hd h).nashSolution = G.nashSolution := by
  have hx := G.isNashSolution_nashSolution
  set x := G.nashSolution
  have hgain (i : N) : x i - d i = t * (x i - G.disagreement i) := by
    rw [hmix]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hlt (i : N) : d i < x i :=
    sub_pos.1 (hgain i ▸ mul_pos ht (sub_pos.2 (hx.lt i)))
  have hxH : x ∈ (G.moveDisagreement d hd h).alternatives := ⟨hx.1, fun i => (hlt i).le⟩
  refine (isNashSolution_iff_eq.1 ((isNashSolution_iff_sum_div_le hxH hlt).2 fun y hy => ?_)).symm
  have hsum := hx.sum_div_le hy.1
  have heq (i : N) : (y i - d i) / (x i - d i) =
      t⁻¹ * ((y i - G.disagreement i) / (x i - G.disagreement i)) + (1 - t⁻¹) := by
    have h₁ := (sub_pos.2 (hx.lt i)).ne'
    have h₂ : y i - d i = (y i - G.disagreement i) - (1 - t) * (x i - G.disagreement i) := by
      linarith [hgain i]
    rw [hgain, h₂]
    field_simp
    ring
  change ∑ i, (y i - d i) / (x i - d i) ≤ _
  simp only [heq, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  have := mul_le_mul_of_nonneg_left hsum (inv_pos.2 ht).le
  linarith

/-- **A proportional solution does not change** if the disagreement point moves towards it.

Reference: Thomson, *Cooperative models of bargaining* (1994), §5.2, star-shaped inverse. -/
theorem proportional_moveDisagreement_eq [Nonempty N] {p : N → ℝ} (hp : ∀ i, 0 < p i) {t : ℝ}
    (hmix : d = t • G.disagreement + (1 - t) • G.proportional p) :
    (G.moveDisagreement d hd h).proportional p = G.proportional p := by
  have hd' : d = G.disagreement + ((1 - t) * G.maxGain p) • p := by
    rw [hmix, proportional]
    module
  have hpoint (s : ℝ) : d + s • p = G.disagreement + ((1 - t) * G.maxGain p + s) • p := by
    rw [hd']
    module
  have hx : d + (t * G.maxGain p) • p = G.proportional p := by
    rw [hpoint, proportional]
    congr 2
    ring
  have ht : 0 ≤ t * G.maxGain p := by
    have := (G.maxGain_isGreatest hp).2 (hd' ▸ hd : _ ∈ G.alternatives)
    linarith
  have hmax : (G.moveDisagreement d hd h).maxGain p = t * G.maxGain p := by
    refine maxGain_eq hp ⟨hx ▸ G.proportional_mem hp, ?_⟩ fun s hs => ?_
    · exact fun i => le_add_of_nonneg_right (mul_nonneg ht (hp i).le)
    · have := (G.maxGain_isGreatest hp).2 (hpoint s ▸ hs.1 : _ ∈ G.alternatives)
      linarith
  rw [proportional, hmax]
  exact hx

end

end BargainingGame

end GameTheoryLib
