module

public import GameTheoryLib.Examples.NormalForm.ParallelChannels
public import GameTheoryLib.MathlibExtras.ClampedAffine

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Two users and two bands

Two users split their power budgets over two bands, and the receiver of each user also hears the
other user. The users are called `true` and `false`, and so are the bands. An allocation is given by
the power of each user on the band `true`, since each user spends the whole budget.

The best power of a user is an affine function of the power of the other user, cut off at zero and
at the budget. So the equilibria are the fixed points of such a function. We show:

- There is only one equilibrium if the product of the two slopes is below one. This means that the
  interference is weak.
- In general, there are one, two, three or infinitely many equilibria, and each case occurs.
- If the users take turns and always choose the best power, then the powers converge to an
  equilibrium.
-/

namespace GameTheoryLib.Examples.ParallelChannels

@[expose] public section

open Filter Function MathlibExtras Set Topology

variable (h : Bool → Bool → Bool → ℝ) (s : Bool → Bool → ℝ) (P : Bool → ℝ)

/-- The best power of user `i` on the band `true` if the other user does not use this band, before
the cut-off. -/
noncomputable def level (i : Bool) : ℝ :=
  (P i + (s i false + h (!i) i false * P (!i)) / h i i false - s i true / h i i true) / 2

/-- User `i` reduces the power on the band `true` by this amount if the other user moves one unit of
power to this band. -/
noncomputable def slope (i : Bool) : ℝ :=
  (h (!i) i true / h i i true + h (!i) i false / h i i false) / 2

/-- The best power of user `i` on the band `true` if the other user has the power `x` there. -/
noncomputable def reply (i : Bool) (x : ℝ) : ℝ :=
  max 0 (min (P i) (level h s P i - slope h i * x))

variable {h s P}

/-- Water-filling over two channels. -/
private theorem waterFill_two_iff {α x : Bool → ℝ} {p : ℝ} (hp : 0 ≤ p) :
    (∃ ν, x = waterFill α ν ∧ ∑ q, x q = p) ↔
      x true = max 0 (min p ((p + α false - α true) / 2)) ∧ x true + x false = p := by
  have key {ν : ℝ} (hν : ∑ q, waterFill α ν q = p) :
      waterFill α ν true = max 0 (min p ((p + α false - α true) / 2)) := by
    rw [Fintype.sum_bool] at hν
    unfold waterFill at hν ⊢
    rcases le_total (ν - α true) 0 with h₁ | h₁ <;> rcases le_total (ν - α false) 0 with h₂ | h₂
    · rw [max_eq_right h₁, max_eq_right h₂] at hν
      rw [max_eq_right h₁, ← hν, add_zero]
      exact (max_eq_left (min_le_left _ _)).symm
    · rw [max_eq_right h₁, max_eq_left h₂] at hν
      rw [max_eq_right h₁, max_eq_left ((min_le_right _ _).trans (by linarith))]
    · rw [max_eq_left h₁, max_eq_right h₂] at hν
      rw [max_eq_left h₁, min_eq_left (by linarith), max_eq_right hp]
      linarith
    · rw [max_eq_left h₁, max_eq_left h₂] at hν
      rw [max_eq_left h₁, min_eq_right (by linarith), max_eq_right (by linarith)]
      linarith
  constructor
  · rintro ⟨ν, rfl, hν⟩
    exact ⟨key hν, by rwa [Fintype.sum_bool] at hν⟩
  · rintro ⟨h₁, h₂⟩
    obtain ⟨ν, hν⟩ := exists_sum_waterFill_eq α hp
    refine ⟨ν, funext fun q => ?_, by rwa [Fintype.sum_bool]⟩
    have h₃ := key hν
    rw [Fintype.sum_bool] at hν
    cases q <;> linarith

/-- **The equilibria for two bands.** Both users use the whole budget, and the power of each user on
the band `true` is the best reply to the power of the other user there.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), §8.4.3,
pages 233–234. -/
theorem isNashEquilibrium_iff_reply (hh : ∀ i j q, 0 ≤ h i j q) (hd : ∀ i q, 0 < h i i q)
    (hs : ∀ i q, 0 < s i q) (hP : ∀ i, 0 < P i)
    (σ : (game P (interferenceRate h s)).toStrategicGame.Profile) :
    (game P (interferenceRate h s)).toStrategicGame.IsNashEquilibrium σ ↔
      ∀ i, (σ i).val true = reply h s P i ((σ !i).val true) ∧
        (σ i).val true + (σ i).val false = P i := by
  rw [isNashEquilibrium_iff_waterFill hh hd hs hP]
  simp only [waterFill_two_iff (hP _).le, forall_and]
  refine and_congr_left fun hb => forall_congr' fun i => ?_
  have hI (q : Bool) (x : Bool → ℝ) : interference h s i q x = s i q + h (!i) i q * x (!i) := by
    unfold interference
    congr 1
    have : Finset.univ.erase i = {!i} := by cases i <;> rfl
    rw [this, Finset.sum_singleton]
  have hb' : (σ !i).val false = P (!i) - (σ !i).val true := by linarith [hb !i]
  rw [hI, hI, reply, level, slope, hb']
  have h₁ := (hd i true).ne'
  have h₂ := (hd i false).ne'
  have : (P i + (s i false + h (!i) i false * (P (!i) - (σ !i).val true)) / h i i false -
      (s i true + h (!i) i true * (σ !i).val true) / h i i true) / 2 =
      (P i + (s i false + h (!i) i false * P (!i)) / h i i false - s i true / h i i true) / 2 -
        (h (!i) i true / h i i true + h (!i) i false / h i i false) / 2 * (σ !i).val true := by
    field_simp
    ring
  rw [this]

/-- The slopes are nonnegative. -/
theorem slope_nonneg (hh : ∀ i j q, 0 ≤ h i j q) (i : Bool) : 0 ≤ slope h i :=
  div_nonneg (add_nonneg (div_nonneg (hh _ _ _) (hh _ _ _)) (div_nonneg (hh _ _ _) (hh _ _ _)))
    zero_le_two

/-- A best reply is between zero and the budget. -/
theorem reply_mem_Icc (hP : ∀ i, 0 ≤ P i) (i : Bool) (x : ℝ) : reply h s P i x ∈ Icc 0 (P i) :=
  ⟨le_max_left _ _, max_le (hP i) (min_le_left _ _)⟩

/-- A best reply is antitone in the power of the other user. -/
theorem antitone_reply (hh : ∀ i j q, 0 ≤ h i j q) (i : Bool) : Antitone (reply h s P i) :=
  fun _ _ hxy => max_le_max_left 0 (min_le_min_left _
    (sub_le_sub_left (mul_le_mul_of_nonneg_left hxy (slope_nonneg hh i)) _))

/-- Two best replies after each other are an increasing affine function with bounds. -/
theorem reply_reply (hh : ∀ i j q, 0 ≤ h i j q) (hP : ∀ i, 0 ≤ P i) (x : ℝ) :
    reply h s P true (reply h s P false x) =
      clampedAffine (reply h s P true (P false)) (reply h s P true 0)
        (level h s P true - slope h true * level h s P false) (slope h true * slope h false) x := by
  have ha := slope_nonneg hh true
  have h₀ := hP false
  have h₁ := hP true
  simp only [reply, clampedAffine]
  generalize slope h true = a at *
  generalize slope h false = b at *
  generalize level h s P true = u at *
  generalize level h s P false = v at *
  rw [show u - a * v + a * b * x = u - a * (v - b * x) by ring]
  generalize v - b * x = y
  rcases le_total y 0 with hy | hy
  · have h₂ : a * y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ha hy
    have h₃ := mul_nonneg ha h₀
    rw [max_eq_left ((min_le_right _ _).trans hy), mul_zero, sub_zero]
    grind
  · rcases le_total y (P false) with hy' | hy'
    · have h₂ := mul_nonneg ha hy
      have h₃ := mul_le_mul_of_nonneg_left hy' ha
      rw [min_eq_right hy', max_eq_right hy]
      grind
    · have h₂ := mul_nonneg ha h₀
      have h₃ := mul_le_mul_of_nonneg_left hy' ha
      rw [min_eq_left hy', max_eq_right h₀]
      grind

/-- **The equilibria are the fixed points of an increasing affine function with bounds.** The fixed
point is the power of the user `true` on the band `true`. -/
theorem bijOn_fixedPoints (hh : ∀ i j q, 0 ≤ h i j q) (hd : ∀ i q, 0 < h i i q)
    (hs : ∀ i q, 0 < s i q) (hP : ∀ i, 0 < P i) :
    BijOn (fun σ : (game P (interferenceRate h s)).toStrategicGame.Profile => (σ true).val true)
      {σ | (game P (interferenceRate h s)).toStrategicGame.IsNashEquilibrium σ}
      (fixedPoints (clampedAffine (reply h s P true (P false)) (reply h s P true 0)
        (level h s P true - slope h true * level h s P false) (slope h true * slope h false))) := by
  have hfix (x : ℝ) : x ∈ fixedPoints (clampedAffine (reply h s P true (P false))
      (reply h s P true 0) (level h s P true - slope h true * level h s P false)
      (slope h true * slope h false)) ↔ reply h s P true (reply h s P false x) = x := by
    rw [mem_fixedPoints, IsFixedPt, reply_reply hh fun i => (hP i).le]
  refine ⟨fun σ hσ => ?_, fun σ hσ τ hτ hστ => ?_, fun x hx => ?_⟩
  · rw [mem_ofPred_eq, isNashEquilibrium_iff_reply hh hd hs hP] at hσ
    rw [hfix]
    exact ((hσ true).1.trans (congrArg _ (hσ false).1)).symm
  · rw [mem_ofPred_eq, isNashEquilibrium_iff_reply hh hd hs hP] at hσ hτ
    have h₁ : (σ true).val true = (τ true).val true := hστ
    have h₂ : (σ false).val true = (τ false).val true :=
      (hσ false).1.trans ((congrArg _ h₁).trans (hτ false).1.symm)
    refine funext fun i => Subtype.ext (funext fun q => ?_)
    have h₃ := (hσ i).2
    have h₄ := (hτ i).2
    cases i <;> cases q <;> linarith
  · rw [hfix] at hx
    let y : Bool → ℝ := fun i => if i then x else reply h s P false x
    have hy (i : Bool) : y i = reply h s P i (y !i) := by
      cases i
      · rfl
      · exact hx.symm
    have hy' (i : Bool) : y i ∈ Icc 0 (P i) := hy i ▸ reply_mem_Icc (fun i => (hP i).le) i _
    refine ⟨fun i => ⟨fun q => if q then y i else P i - y i, fun q => ?_, ?_⟩, ?_, rfl⟩
    · cases q
      · exact sub_nonneg.2 (hy' i).2
      · exact (hy' i).1
    · simp
    · exact (isNashEquilibrium_iff_reply hh hd hs hP _).2 fun i => ⟨hy i, by simp⟩

private theorem reply_budget_le (hh : ∀ i j q, 0 ≤ h i j q) (hP : ∀ i, 0 < P i) :
    reply h s P true (P false) ≤ reply h s P true 0 :=
  antitone_reply hh true (hP false).le

/-- **For weak interference there is only one equilibrium.** It is enough that the product of the
slopes is below one. -/
theorem existsUnique_isNashEquilibrium (hh : ∀ i j q, 0 ≤ h i j q) (hd : ∀ i q, 0 < h i i q)
    (hs : ∀ i q, 0 < s i q) (hP : ∀ i, 0 < P i) (hw : slope h true * slope h false < 1) :
    ∃! σ, (game P (interferenceRate h s)).toStrategicGame.IsNashEquilibrium σ := by
  obtain ⟨σ, hσ⟩ := exists_isNashEquilibrium_interferenceRate hh hs fun i => (hP i).le
  have hb := bijOn_fixedPoints hh hd hs hP
  exact ⟨σ, hσ, fun τ hτ => hb.injOn hτ hσ
    (fixedPoints_clampedAffine_subsingleton (reply_budget_le hh hP) hw (hb.mapsTo hτ)
      (hb.mapsTo hσ))⟩

/-- **The number of equilibria.** For two users and two bands, there are one, two, three or
infinitely many equilibria.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), §8.4.3,
pages 233–234, where the relays amplify by constant factors. The source refers to Belmega et al.
(2011) for the proof. -/
theorem equilibria_infinite_or (hh : ∀ i j q, 0 ≤ h i j q) (hd : ∀ i q, 0 < h i i q)
    (hs : ∀ i q, 0 < s i q) (hP : ∀ i, 0 < P i) :
    {σ | (game P (interferenceRate h s)).toStrategicGame.IsNashEquilibrium σ}.Infinite ∨
      {σ | (game P (interferenceRate h s)).toStrategicGame.IsNashEquilibrium σ}.ncard ∈
        ({1, 2, 3} : Set ℕ) := by
  have hb := bijOn_fixedPoints hh hd hs hP
  rw [← infinite_image_iff hb.injOn, hb.image_eq, hb.ncard_eq]
  exact fixedPoints_clampedAffine_infinite_or (reply_budget_le hh hP)
    (mul_nonneg (slope_nonneg hh true) (slope_nonneg hh false))

/-- **If the users take turns, then the powers converge to an equilibrium.** The user `true` starts
with any power `x` on the band `true`. Then the two users take turns, and each of them always
chooses the best reply.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), §8.4.3,
page 234. -/
theorem exists_tendsto_reply (hh : ∀ i j q, 0 ≤ h i j q) (hd : ∀ i q, 0 < h i i q)
    (hs : ∀ i q, 0 < s i q) (hP : ∀ i, 0 < P i) (x : ℝ) :
    ∃ σ, (game P (interferenceRate h s)).toStrategicGame.IsNashEquilibrium σ ∧
      Tendsto (fun n => (reply h s P true ∘ reply h s P false)^[n] x) atTop
        (𝓝 ((σ true).val true)) ∧
      Tendsto (fun n => reply h s P false ((reply h s P true ∘ reply h s P false)^[n] x)) atTop
        (𝓝 ((σ false).val true)) := by
  obtain ⟨y, hy, hlim⟩ := exists_tendsto_iterate_clampedAffine
    (w := level h s P true - slope h true * level h s P false) (reply_budget_le (s := s) hh hP)
    (mul_nonneg (slope_nonneg hh true) (slope_nonneg hh false)) x
  obtain ⟨σ, hσ, rfl⟩ := (bijOn_fixedPoints hh hd hs hP).surjOn hy
  have hf : reply h s P true ∘ reply h s P false = clampedAffine _ _ _ _ :=
    funext (reply_reply hh fun i => (hP i).le)
  rw [← hf] at hlim
  refine ⟨σ, hσ, hlim, ?_⟩
  rw [((isNashEquilibrium_iff_reply hh hd hs hP σ).1 hσ false).1]
  have hc : Continuous (reply h s P false) := by unfold reply; fun_prop
  exact (hc.tendsto _).comp hlim

/-- The own gains are one, and the gains between the users are `g`. -/
def crossGain (g : ℝ) (i j _q : Bool) : ℝ :=
  if i = j then 1 else g

/-- The noise is `n i` on the band `true` and one on the band `false`. -/
def bandNoise (n : Bool → ℝ) (i q : Bool) : ℝ :=
  if q then n i else 1

/-- The equilibria for cross gains `g`, budgets one, and noise `n` on the band `true`. -/
def equilibria (g : ℝ) (n : Bool → ℝ) :
    Set (game (fun _ => 1)
      (interferenceRate (crossGain g) (bandNoise n))).toStrategicGame.Profile :=
  {σ | (game (fun _ => 1) (interferenceRate (crossGain g)
    (bandNoise n))).toStrategicGame.IsNashEquilibrium σ}

private theorem crossGain_nonneg {g : ℝ} (hg : 0 ≤ g) (i j q : Bool) : 0 ≤ crossGain g i j q := by
  unfold crossGain
  split_ifs
  exacts [zero_le_one, hg]

private theorem crossGain_pos (g : ℝ) (i q : Bool) : 0 < crossGain g i i q := by simp [crossGain]

private theorem bandNoise_pos {n : Bool → ℝ} (hn : ∀ i, 0 < n i) (i q : Bool) :
    0 < bandNoise n i q := by
  cases q
  exacts [one_pos, hn i]

private theorem slope_crossGain (g : ℝ) (i : Bool) : slope (crossGain g) i = g := by
  simp [slope, crossGain]

private theorem level_crossGain (g : ℝ) (n : Bool → ℝ) (i : Bool) :
    level (crossGain g) (bandNoise n) (fun _ => 1) i = (2 + g - n i) / 2 := by
  simp only [level, crossGain, bandNoise]
  simp
  ring

/-- For cross gains below one there is one equilibrium. -/
theorem ncard_equilibria_of_lt {g : ℝ} (hg : 0 ≤ g) (hg' : g < 1) {n : Bool → ℝ}
    (hn : ∀ i, 0 < n i) : (equilibria g n).ncard = 1 := by
  obtain ⟨σ, hσ, h⟩ := existsUnique_isNashEquilibrium (crossGain_nonneg hg) (crossGain_pos g)
    (bandNoise_pos hn) (fun _ => one_pos) (by simp only [slope_crossGain]; nlinarith)
  exact ncard_eq_one.2 ⟨σ, Set.eq_singleton_iff_unique_mem.2 ⟨hσ, h⟩⟩

/-- For cross gains one and equal noise, there are infinitely many equilibria. The user `true` can
have any power on the band `true`. -/
theorem infinite_equilibria : (equilibria 1 fun _ => 1).Infinite := by
  have hb := bijOn_fixedPoints (crossGain_nonneg zero_le_one) (crossGain_pos 1)
    (bandNoise_pos fun _ => one_pos) (P := fun _ => 1) (fun _ => one_pos)
  rw [equilibria, ← infinite_image_iff hb.injOn, hb.image_eq]
  simp only [reply, slope_crossGain, level_crossGain]
  norm_num
  rw [fixedPoints_clampedAffine_zero_one zero_le_one]
  exact Icc_infinite zero_lt_one

/-- For cross gains two and equal noise, there are three equilibria. The user `true` has the power
zero, one half or one on the band `true`. -/
theorem ncard_equilibria_eq_three :
    (fun σ => (σ true).val true) '' equilibria 2 (fun _ => 1) = {0, 1 / 2, 1} ∧
      (equilibria 2 fun _ => 1).ncard = 3 := by
  have hb := bijOn_fixedPoints (crossGain_nonneg zero_le_two) (crossGain_pos 2)
    (bandNoise_pos fun _ => one_pos) (P := fun _ => 1) (fun _ => one_pos)
  have h₁ : (fun σ => (σ true).val true) '' equilibria 2 (fun _ => 1) = {0, 1 / 2, 1} := by
    refine hb.image_eq.trans ?_
    simp only [reply, slope_crossGain, level_crossGain]
    norm_num
    exact fixedPoints_clampedAffine_of_one_lt (by norm_num) (by norm_num) (by norm_num)
  refine ⟨h₁, ?_⟩
  rw [← InjOn.ncard_image (s := equilibria 2 fun _ => 1) hb.injOn]
  exact (congrArg _ h₁).trans
    (ncard_eq_three.2 ⟨_, _, _, by norm_num, by norm_num, by norm_num, rfl⟩)

/-- For cross gains two and special noise levels, there are two equilibria. -/
theorem ncard_equilibria_eq_two : (equilibria 2 fun i => if i then 3 else 7 / 2).ncard = 2 := by
  have hb := bijOn_fixedPoints (crossGain_nonneg zero_le_two) (crossGain_pos 2)
    (bandNoise_pos (n := fun i => if i then 3 else 7 / 2) fun i => by cases i <;> norm_num)
    (P := fun _ => 1) (fun _ => one_pos)
  rw [equilibria, hb.ncard_eq]
  simp only [reply, slope_crossGain, level_crossGain]
  norm_num
  rw [fixedPoints_clampedAffine_of_one_lt (z := 0) (by norm_num) (by norm_num) (by norm_num),
    insert_eq_of_mem (mem_insert _ _)]
  exact ncard_pair (by norm_num)

end

end GameTheoryLib.Examples.ParallelChannels
