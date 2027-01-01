module

public import GameTheoryLib.Coalitional.Bargaining.KalaiSmorodinsky
public import GameTheoryLib.Coalitional.Bargaining.Nash
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Convex.Hull

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Convex.Slope
import Mathlib.Tactic.Linarith

/-!
# Bargaining with a cautious player

Is it good to bargain with somebody who avoids risk? The payoffs are utilities from sure outcomes
and from lotteries. One player becomes more cautious: the new utility of a sure outcome is an
increasing and concave function `k` of the old one. Nothing else changes.

We only look at *basic* games, where each agreement can be replaced by a sure outcome that is at
least as good for everybody (`IsBasic`). They stay basic if a player becomes more cautious
(`IsMoreCautious.isBasic`).

* At the Nash solution, the cautious player gets an outcome that is not better for the old utility
  (`IsMoreCautious.exists_nashSolution_le`). So a single opponent gets at least as much as before
  (`IsMoreCautious.nashSolution_le_of_two`).
* At the Kalai–Smorodinsky solution, all other players get at least as much as before
  (`IsMoreCautious.kalaiSmorodinsky_le`).

With three players, somebody else can also lose at the Nash solution, see the example
`CautiousPartner`.

Reference: Thomson, *Cooperative Models of Bargaining*, in: *Handbook of Game Theory* 2 (1994),
ch. 35, §5.3, Theorem 15, after Kihlstrom, Roth and Schmeidler (1981), and Nielsen (1984).
-/

namespace GameTheoryLib

namespace BargainingGame

variable {N : Type*}

public section

open Finset

/-- `K` contains the payoffs from sure outcomes. Each agreement can be replaced by a sure outcome
that is at least as good for everybody.

Reference: Thomson, *Cooperative Models of Bargaining* (1994), §5.3. -/
@[expose] def IsBasic (G : BargainingGame N) (K : Set (N → ℝ)) : Prop :=
  K ⊆ G.alternatives ∧ ∀ x ∈ G.alternatives, ∃ y ∈ K, x ≤ y

/-- An efficient agreement of a basic game is a sure outcome. -/
theorem IsBasic.mem_of_isEfficient {G : BargainingGame N} {K : Set (N → ℝ)} (h : G.IsBasic K)
    {x : N → ℝ} (hx : x ∈ G.alternatives) (hx' : G.IsEfficient x) : x ∈ K := by
  obtain ⟨y, hy, hxy⟩ := h.2 x hx
  rwa [← hx' y (h.1 hy) hxy]

/-- A game is basic if and only if all efficient agreements are sure outcomes.

Reference: Thomson, *Cooperative Models of Bargaining* (1994), §5.3, where this is the
definition. -/
theorem isBasic_iff [Finite N] {G : BargainingGame N} {K : Set (N → ℝ)}
    (hK : K ⊆ G.alternatives) :
    G.IsBasic K ↔ ∀ x ∈ G.alternatives, G.IsEfficient x → x ∈ K := by
  have := Fintype.ofFinite N
  refine ⟨fun h x hx hx' => h.mem_of_isEfficient hx hx', fun h => ⟨hK, fun x hx => ?_⟩⟩
  -- Maximize the sum of all payoffs above `x`.
  obtain ⟨y, ⟨hy, hxy⟩, hmax⟩ := (G.isCompact.inter_right (isClosed_Ici (a := x))).exists_isMaxOn
    ⟨x, hx, Set.mem_Ici.2 le_rfl⟩ (f := fun y => ∑ i, y i) (by fun_prop)
  refine ⟨y, h y hy fun z hz hyz => ?_, hxy⟩
  have h₁ : ∑ i, z i ≤ ∑ i, y i := hmax ⟨hz, le_trans hxy hyz⟩
  have h₂ := (sum_eq_sum_iff_of_le fun i _ => hyz i).1
    ((sum_le_sum fun i _ => hyz i).antisymm h₁)
  exact funext fun i => (h₂ i (mem_univ i)).symm

variable [DecidableEq N]

/-- Apply the function `k` to the payoff of the player `i`. -/
@[expose] def changeUtility (i : N) (k : ℝ → ℝ) (x : N → ℝ) : N → ℝ :=
  Function.update x i (k (x i))

@[simp]
theorem changeUtility_self (i : N) (k : ℝ → ℝ) (x : N → ℝ) : changeUtility i k x i = k (x i) :=
  Function.update_self ..

theorem changeUtility_of_ne {i j : N} (h : j ≠ i) (k : ℝ → ℝ) (x : N → ℝ) :
    changeUtility i k x j = x j :=
  Function.update_of_ne h ..

/-- In the game `H`, the player `i` is more cautious than in the game `G`. The new utility of each
sure outcome in `K` is `k` of the old utility, where `k` is increasing and concave.

Reference: Thomson, *Cooperative Models of Bargaining* (1994), §5.3. -/
structure IsMoreCautious (G H : BargainingGame N) (K : Set (N → ℝ)) (i : N) (k : ℝ → ℝ) :
    Prop where
  /-- The player becomes more cautious. -/
  concaveOn : ConcaveOn ℝ ((fun x => x i) '' G.alternatives) k
  /-- The player has the same ranking of the sure outcomes. -/
  strictMonoOn : StrictMonoOn k ((fun x => x i) '' G.alternatives)
  /-- The outcome without an agreement is the same. -/
  disagreement_eq : H.disagreement = changeUtility i k G.disagreement
  /-- All sure outcomes are still possible. -/
  mem : ∀ y ∈ K, changeUtility i k y ∈ H.alternatives
  /-- All agreements come from lotteries over the sure outcomes, or are worse. -/
  exists_le : ∀ x ∈ H.alternatives, ∃ y ∈ convexHull ℝ (changeUtility i k '' K), x ≤ y

namespace IsMoreCautious

variable {G H : BargainingGame N} {K : Set (N → ℝ)} {i : N} {k : ℝ → ℝ}

/-- The larger of two agreements stays larger for the new utility. -/
private theorem mono (h : IsMoreCautious G H K i k) {x y : N → ℝ} (hx : x ∈ G.alternatives)
    (hy : y ∈ G.alternatives) (hxy : x ≤ y) : changeUtility i k x ≤ changeUtility i k y := by
  intro j
  rcases eq_or_ne j i with rfl | hj
  · simpa using h.strictMonoOn.monotoneOn ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ (hxy j)
  · simpa [changeUtility_of_ne hj] using hxy j

/-- The utility of a mixture is at least the mixture of the utilities. -/
private theorem combo_le (h : IsMoreCautious G H K i k) {x y : N → ℝ} (hx : x ∈ G.alternatives)
    (hy : y ∈ G.alternatives) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a • changeUtility i k x + b • changeUtility i k y ≤ changeUtility i k (a • x + b • y) := by
  intro j
  rcases eq_or_ne j i with rfl | hj
  · simpa using h.concaveOn.2 ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ ha hb hab
  · simp [changeUtility_of_ne hj]

/-- **A basic game stays basic** if a player becomes more cautious.

Reference: Thomson, *Cooperative Models of Bargaining* (1994), §5.3. -/
theorem isBasic (h : IsMoreCautious G H K i k) (hG : G.IsBasic K) :
    H.IsBasic (changeUtility i k '' K) := by
  refine ⟨Set.image_subset_iff.2 h.mem, fun x hx => ?_⟩
  obtain ⟨y, hy, hxy⟩ := h.exists_le x hx
  have hconv : Convex ℝ {x : N → ℝ | ∃ y ∈ K, x ≤ changeUtility i k y} := by
    rintro x ⟨y, hy, hxy⟩ x' ⟨y', hy', hxy'⟩ a b ha hb hab
    obtain ⟨z, hz, hle⟩ := hG.2 _ (G.convex (hG.1 hy) (hG.1 hy') ha hb hab)
    refine ⟨z, hz, ?_⟩
    calc a • x + b • x' ≤ a • changeUtility i k y + b • changeUtility i k y' :=
          fun j => add_le_add (mul_le_mul_of_nonneg_left (hxy j) ha)
            (mul_le_mul_of_nonneg_left (hxy' j) hb)
      _ ≤ changeUtility i k (a • y + b • y') := h.combo_le (hG.1 hy) (hG.1 hy') ha hb hab
      _ ≤ changeUtility i k z := h.mono (G.convex (hG.1 hy) (hG.1 hy') ha hb hab) (hG.1 hz) hle
  have hsub : changeUtility i k '' K ⊆ {x : N → ℝ | ∃ y ∈ K, x ≤ changeUtility i k y} := by
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨y, hy, le_rfl⟩
  obtain ⟨z, hz, hyz⟩ := convexHull_min hsub hconv hy
  exact ⟨_, Set.mem_image_of_mem _ hz, hxy.trans hyz⟩

/-- **The Nash solution is not good for a cautious player.** The new solution is a sure outcome.
For the old utility, it is not better than the old solution.

Reference: Thomson, *Cooperative Models of Bargaining* (1994), Theorem 15. -/
theorem exists_nashSolution_le [Fintype N] (h : IsMoreCautious G H K i k) (hG : G.IsBasic K) :
    ∃ y ∈ K, H.nashSolution = changeUtility i k y ∧ y i ≤ G.nashSolution i := by
  have hH := H.isNashSolution_nashSolution
  obtain ⟨y, hy, hyH⟩ := (h.isBasic hG).mem_of_isEfficient hH.1 H.isEfficient_nashSolution
  refine ⟨y, hy, hyH.symm, ?_⟩
  by_contra! hlt
  set x := G.nashSolution
  have hx : G.IsNashSolution x := G.isNashSolution_nashSolution
  have hxK : x ∈ K := hG.mem_of_isEfficient hx.1 G.isEfficient_nashSolution
  rw [← hyH] at hH
  have hyG := hG.1 hy
  have hd := G.disagreement_mem
  -- Everybody gains at `y`.
  have hdy (j : N) : G.disagreement j < y j := by
    have h₁ := hH.lt j
    rw [h.disagreement_eq] at h₁
    rcases eq_or_ne j i with rfl | hj
    · rw [changeUtility_self, changeUtility_self] at h₁
      exact (h.strictMonoOn.lt_iff_lt ⟨_, hd, rfl⟩ ⟨_, hyG, rfl⟩).1 h₁
    · rwa [changeUtility_of_ne hj, changeUtility_of_ne hj] at h₁
  have hdx := hx.lt
  let P (z : N → ℝ) : ℝ := ∏ j ∈ univ.erase i, (z j - G.disagreement j)
  have hP (z : N → ℝ) : G.nashProduct z = (z i - G.disagreement i) * P z :=
    (mul_prod_erase univ (fun j => z j - G.disagreement j) (mem_univ i)).symm
  have hP' (z : N → ℝ) : H.nashProduct (changeUtility i k z) =
      (k (z i) - k (G.disagreement i)) * P z := by
    unfold nashProduct
    rw [← mul_prod_erase univ _ (mem_univ i), h.disagreement_eq, changeUtility_self,
      changeUtility_self]
    refine congrArg _ (prod_congr rfl fun j hj => ?_)
    rw [changeUtility_of_ne (ne_of_mem_erase hj), changeUtility_of_ne (ne_of_mem_erase hj)]
  have hPy : 0 ≤ P y := prod_nonneg fun j _ => (sub_pos.2 (hdy j)).le
  have h₁ := hH.2.2 _ (h.mem x hxK) (by
    rw [h.disagreement_eq]
    exact h.mono hd hx.1 hx.2.1)
  rw [hP', hP'] at h₁
  -- The mean slope of a concave function decreases.
  have h₂ : (k (y i) - k (G.disagreement i)) * (x i - G.disagreement i) ≤
      (k (x i) - k (G.disagreement i)) * (y i - G.disagreement i) := by
    have h₃ := h.concaveOn.slope_anti_adjacent (x := G.disagreement i) (y := x i) (z := y i)
      ⟨_, hd, rfl⟩ ⟨_, hyG, rfl⟩ (hdx i) hlt
    rw [div_le_div_iff₀ (sub_pos.2 hlt) (sub_pos.2 (hdx i))] at h₃
    linarith
  have hk : 0 < k (x i) - k (G.disagreement i) :=
    sub_pos.2 (h.strictMonoOn ⟨_, hd, rfl⟩ ⟨_, hx.1, rfl⟩ (hdx i))
  have h₄ : G.nashProduct x ≤ G.nashProduct y := by
    rw [hP, hP]
    refine le_of_mul_le_mul_left ?_ hk
    have h₅ := mul_le_mul_of_nonneg_right h₁ (sub_pos.2 (hdx i)).le
    have h₆ := mul_le_mul_of_nonneg_right h₂ hPy
    linarith
  have hyN : G.IsNashSolution y :=
    ⟨hyG, fun j => (hdy j).le, fun z hz hz' => (hx.2.2 z hz hz').trans h₄⟩
  rw [hx.unique hyN] at hlt
  exact hlt.false

/-- **A single opponent gains.** With two players, the opponent of the cautious player gets at least
as much as before at the Nash solution.

Reference: Thomson, *Cooperative Models of Bargaining* (1994), Theorem 15, for two players. -/
theorem nashSolution_le_of_two [Fintype N] (h : IsMoreCautious G H K i k) (hG : G.IsBasic K)
    {j : N} (hij : ∀ l, l = i ∨ l = j) (hj : j ≠ i) : G.nashSolution j ≤ H.nashSolution j := by
  obtain ⟨y, hy, hyH, hle⟩ := h.exists_nashSolution_le hG
  rw [hyH, changeUtility_of_ne hj]
  by_contra! hlt
  have hx := G.isNashSolution_nashSolution.1
  have h₁ : y ≤ G.nashSolution := fun l => by
    rcases hij l with rfl | rfl
    exacts [hle, hlt.le]
  have h₂ := H.isEfficient_nashSolution (changeUtility i k G.nashSolution)
    (h.mem _ (hG.mem_of_isEfficient hx G.isEfficient_nashSolution))
    (hyH ▸ h.mono (hG.1 hy) hx h₁)
  have h₃ := congrFun h₂ j
  rw [hyH, changeUtility_of_ne hj, changeUtility_of_ne hj] at h₃
  exact hlt.ne' h₃

/-- The largest payoffs change like all other payoffs. -/
theorem utopia_eq (h : IsMoreCautious G H K i k) (hG : G.IsBasic K) :
    H.utopia = changeUtility i k G.utopia := by
  funext j
  obtain ⟨x, hx, hxj⟩ := G.exists_eq_utopia j
  obtain ⟨y, hy, hxy⟩ := hG.2 x hx
  have hyj : y j = G.utopia j := (le_utopia (hG.1 hy) j).antisymm (hxj ▸ hxy j)
  have hval : changeUtility i k y j = changeUtility i k G.utopia j := by
    rcases eq_or_ne j i with rfl | hj
    · rw [changeUtility_self, changeUtility_self, hyj]
    · rw [changeUtility_of_ne hj, changeUtility_of_ne hj, hyj]
  refine BargainingGame.utopia_eq (fun z hz => ?_) ⟨_, h.mem y hy, hval⟩
  obtain ⟨_, ⟨z', hz', rfl⟩, hzz'⟩ := (h.isBasic hG).2 z hz
  refine (hzz' j).trans ?_
  rw [← hval]
  rcases eq_or_ne j i with rfl | hj
  · rw [changeUtility_self, changeUtility_self]
    refine h.strictMonoOn.monotoneOn ⟨_, hG.1 hz', rfl⟩ ⟨_, hG.1 hy, rfl⟩ ?_
    exact hyj ▸ le_utopia (hG.1 hz') j
  · rw [changeUtility_of_ne hj, changeUtility_of_ne hj, hyj]
    exact le_utopia (hG.1 hz') j

/-- At the Kalai–Smorodinsky solution, each player gets at least the same share of the largest
possible gain as before. -/
theorem maxShare_le [Nonempty N] (h : IsMoreCautious G H K i k) (hG : G.IsBasic K)
    (hH : H.IsComprehensive) : G.maxShare ≤ H.maxShare := by
  have ht₀ := G.maxShare_nonneg
  have ht₁ := G.maxShare_le_one
  obtain ⟨z, hz, hxz⟩ := hG.2 _ G.kalaiSmorodinsky_mem
  refine H.maxShare_isGreatest.2 ((hH _ (h.mem z hz)).2 _ (fun j => ?_) fun j => ?_)
  · rw [shareOfUtopia_apply]
    exact le_add_of_nonneg_right
      (mul_nonneg ht₀ (sub_pos.2 (H.disagreement_lt_utopia j)).le)
  · rw [shareOfUtopia_apply, h.utopia_eq hG, h.disagreement_eq]
    have hzj := hxz j
    rw [kalaiSmorodinsky, shareOfUtopia_apply] at hzj
    rcases eq_or_ne j i with rfl | hj
    · simp only [changeUtility_self]
      obtain ⟨w, hw, hwj⟩ := G.exists_eq_utopia j
      have h₁ := h.concaveOn.2 (x := G.disagreement j) (y := G.utopia j)
        ⟨_, G.disagreement_mem, rfl⟩ ⟨w, hw, hwj⟩ (sub_nonneg.2 ht₁) ht₀ (by ring)
      have h₂ : k ((1 - G.maxShare) • G.disagreement j + G.maxShare • G.utopia j) ≤ k (z j) :=
        h.strictMonoOn.monotoneOn
          (h.concaveOn.1 ⟨_, G.disagreement_mem, rfl⟩ ⟨w, hw, hwj⟩ (sub_nonneg.2 ht₁) ht₀ (by ring))
          ⟨_, hG.1 hz, rfl⟩ (by simp only [smul_eq_mul]; linarith)
      simp only [smul_eq_mul] at h₁ h₂
      linarith
    · simpa only [changeUtility_of_ne hj] using hzj

/-- **All other players gain at the Kalai–Smorodinsky solution** if a player becomes more cautious.

Reference: Thomson, *Cooperative Models of Bargaining* (1994), Theorem 15. -/
theorem kalaiSmorodinsky_le [Nonempty N] (h : IsMoreCautious G H K i k) (hG : G.IsBasic K)
    (hH : H.IsComprehensive) {j : N} (hj : j ≠ i) :
    G.kalaiSmorodinsky j ≤ H.kalaiSmorodinsky j := by
  have h₁ := mul_le_mul_of_nonneg_right (h.maxShare_le hG hH)
    (sub_pos.2 (G.disagreement_lt_utopia j)).le
  rw [kalaiSmorodinsky, kalaiSmorodinsky, shareOfUtopia_apply, shareOfUtopia_apply,
    h.utopia_eq hG, h.disagreement_eq, changeUtility_of_ne hj, changeUtility_of_ne hj]
  linarith

end IsMoreCautious

end

end BargainingGame

end GameTheoryLib
