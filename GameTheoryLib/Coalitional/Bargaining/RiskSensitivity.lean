module

public import GameTheoryLib.Coalitional.Bargaining.RiskAversion

import GameTheoryLib.Coalitional.Bargaining.NewPlayers
import Mathlib.Data.Finset.Insert
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Risk sensitivity and the units of the utilities

A solution is sensitive to risk if a player who becomes more cautious does not gain
(`IsRiskSensitive`). It is strongly sensitive if, in addition, no other player loses
(`IsStronglyRiskSensitive`).

Such a solution cannot depend on the units and the origins of the utilities, if it always chooses an
efficient agreement (`IsRiskSensitive.rescale`, `IsStronglyRiskSensitive.rescale`). The reason is
simple. A change of the unit is a concave change of the utility, and so is the way back.

The Nash solution is sensitive to risk (`isRiskSensitive_nashSolution`), and the Kalai–Smorodinsky
solution is strongly sensitive (`isStronglyRiskSensitive_kalaiSmorodinsky`).

Reference: Thomson, *Cooperative models of bargaining*, in: *Handbook of Game Theory* 2 (1994),
ch. 35, §5.3, Theorems 15 and 16, after Kihlstrom, Roth and Schmeidler (1981). The chapter does not
print the proofs, and the proofs here are our own.
-/

namespace GameTheoryLib

namespace BargainingGame

public section

variable {N : Type*}

/-- The solution concept `φ` always chooses an efficient agreement. The players can give up a part
of their gains.

Reference: Thomson, *Cooperative models of bargaining* (1994), §3.1, Pareto-optimality. -/
@[expose] def SelectsEfficient (φ : BargainingGame N → N → ℝ) : Prop :=
  ∀ G : BargainingGame N, G.IsComprehensive → φ G ∈ G.alternatives ∧ G.IsEfficient (φ G)

/-- A player who becomes more cautious does not gain. Here `k` is the new utility as a function of
the old one.

Reference: Thomson, *Cooperative models of bargaining* (1994), §5.3, risk-sensitivity. -/
@[expose] def IsRiskSensitive [DecidableEq N] (φ : BargainingGame N → N → ℝ) : Prop :=
  ∀ (G H : BargainingGame N) (K : Set (N → ℝ)) (i : N) (k : ℝ → ℝ), G.IsComprehensive →
    H.IsComprehensive → G.IsBasic K → IsMoreCautious G H K i k → φ H i ≤ k (φ G i)

/-- A player who becomes more cautious does not gain, and no other player loses.

Reference: Thomson, *Cooperative models of bargaining* (1994), §5.3, strong risk-sensitivity. -/
@[expose] def IsStronglyRiskSensitive [DecidableEq N] (φ : BargainingGame N → N → ℝ) : Prop :=
  IsRiskSensitive φ ∧
    ∀ (G H : BargainingGame N) (K : Set (N → ℝ)) (i : N) (k : ℝ → ℝ), G.IsComprehensive →
      H.IsComprehensive → G.IsBasic K → IsMoreCautious G H K i k → ∀ j ≠ i, φ G j ≤ φ H j

private theorem eq_of_eq {G H : BargainingGame N} (h : G.alternatives = H.alternatives)
    (h' : G.disagreement = H.disagreement) : G = H := by
  cases G; cases H; congr

private theorem rescale_rescale (G : BargainingGame N) {a b a' b' a₀ b₀ : N → ℝ}
    (ha : ∀ i, 0 < a i) (ha' : ∀ i, 0 < a' i) (ha₀ : ∀ i, 0 < a₀ i) (h : a' * a = a₀)
    (h' : a' * b + b' = b₀) : (G.rescale a b ha).rescale a' b' ha' = G.rescale a₀ b₀ ha₀ := by
  subst h h'
  refine eq_of_eq ?_ ?_
  · simp only [rescale, Set.image_image]
    exact Set.image_congr fun x _ => by ring
  · simp only [rescale]
    ring

private theorem rescale_one (G : BargainingGame N) : G.rescale 1 0 (fun _ => one_pos) = G :=
  eq_of_eq (by simp [rescale])
    (by change 1 * G.disagreement + 0 = G.disagreement; rw [one_mul, add_zero])

private theorem isBasic_self (G : BargainingGame N) : G.IsBasic G.alternatives :=
  ⟨subset_rfl, fun x hx => ⟨x, hx, le_rfl⟩⟩

variable [DecidableEq N]

/-- A new unit and a new origin for one player are a special case of a more cautious player. -/
private theorem isMoreCautious_rescale (G : BargainingGame N) {a b : N → ℝ} (ha : ∀ i, 0 < a i)
    {i : N} (h : ∀ j ≠ i, a j = 1 ∧ b j = 0) :
    IsMoreCautious G (G.rescale a b ha) G.alternatives i fun t => a i * t + b i := by
  have hpoint (x : N → ℝ) : changeUtility i (fun t => a i * t + b i) x = a * x + b := by
    funext j
    rcases eq_or_ne j i with rfl | hj
    · simp
    · simp [changeUtility_of_ne hj, h j hj]
  refine ⟨⟨G.convex.is_linear_image ⟨fun _ _ => rfl, fun _ _ => rfl⟩,
      fun x _ y _ s t _ _ hst => ?_⟩,
    fun x _ y _ hxy => by have := mul_lt_mul_of_pos_left hxy (ha i); linarith,
    (hpoint _).symm, fun y hy => hpoint y ▸ ⟨y, hy, rfl⟩, ?_⟩
  · simp only [smul_eq_mul]
    linear_combination (b i) * hst
  · rintro _ ⟨y, hy, rfl⟩
    exact ⟨_, subset_convexHull ℝ _ ⟨y, hy, rfl⟩, (hpoint y).ge⟩

omit [DecidableEq N] in
/-- The way back to the old unit. -/
private theorem rescale_back (G : BargainingGame N) {a b : N → ℝ} (ha : ∀ i, 0 < a i) :
    (G.rescale a b ha).rescale a⁻¹ (-(a⁻¹ * b)) (fun i => inv_pos.2 (ha i)) = G := by
  have h : (a⁻¹ : N → ℝ) * a = 1 := funext fun i => inv_mul_cancel₀ (ha i).ne'
  exact (rescale_rescale G ha (fun i => inv_pos.2 (ha i)) (fun _ => one_pos) h
    (add_neg_cancel (a⁻¹ * b))).trans
    G.rescale_one

private theorem IsRiskSensitive.rescale_apply {φ : BargainingGame N → N → ℝ}
    (h : IsRiskSensitive φ) {G : BargainingGame N} (hG : G.IsComprehensive) {a b : N → ℝ}
    (ha : ∀ i, 0 < a i) {i : N} (hi : ∀ j ≠ i, a j = 1 ∧ b j = 0) :
    φ (G.rescale a b ha) i = a i * φ G i + b i := by
  refine (h G _ _ i _ hG (hG.rescale a b ha) G.isBasic_self
    (G.isMoreCautious_rescale ha hi)).antisymm ?_
  have h₁ := h _ _ _ i _ (hG.rescale a b ha) ((hG.rescale a b ha).rescale _ _ _)
    (isBasic_self _) ((G.rescale a b ha).isMoreCautious_rescale (a := a⁻¹) (b := -(a⁻¹ * b))
      (fun i => inv_pos.2 (ha i)) (i := i) fun j hj => by simp [hi j hj])
  rw [rescale_back] at h₁
  have h₂ := mul_le_mul_of_nonneg_left h₁ (ha i).le
  have h₃ := (ha i).ne'
  simp only [Pi.inv_apply, Pi.neg_apply, Pi.mul_apply] at h₂
  have h₄ : a i * ((a i)⁻¹ * φ (G.rescale a b ha) i + -((a i)⁻¹ * b i)) =
      φ (G.rescale a b ha) i - b i := by
    field_simp
    ring
  linarith

omit [DecidableEq N] in
/-- If a solution respects new units for one player, then it respects new units for all players. -/
private theorem rescale_of_single [Finite N] {φ : BargainingGame N → N → ℝ}
    (h : ∀ G : BargainingGame N, G.IsComprehensive → ∀ (a b : N → ℝ) (ha : ∀ i, 0 < a i) (i : N),
      (∀ j ≠ i, a j = 1 ∧ b j = 0) → φ (G.rescale a b ha) = a * φ G + b)
    {G : BargainingGame N} (hG : G.IsComprehensive) (a b : N → ℝ) (ha : ∀ i, 0 < a i) :
    φ (G.rescale a b ha) = a * φ G + b := by
  classical
  have := Fintype.ofFinite N
  suffices hs : ∀ (s : Finset N) (a b : N → ℝ) (ha : ∀ i, 0 < a i),
      (∀ j ∉ s, a j = 1 ∧ b j = 0) → φ (G.rescale a b ha) = a * φ G + b from
    hs Finset.univ a b ha (by simp)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro a b ha hab
    obtain rfl : a = 1 := funext fun j => (hab j (by simp)).1
    obtain rfl : b = 0 := funext fun j => (hab j (by simp)).2
    rw [rescale_one, one_mul, add_zero]
  | insert i s _ ih =>
    intro a b ha hab
    have ha₁ (j : N) : 0 < Function.update a i 1 j := by
      rcases eq_or_ne j i with rfl | hj <;> simp [*]
    have ha₂ (j : N) : 0 < Function.update (1 : N → ℝ) i (a i) j := by
      rcases eq_or_ne j i with rfl | hj <;> simp [*]
    have h₁ : Function.update (1 : N → ℝ) i (a i) * Function.update a i 1 = a := by
      funext j
      rcases eq_or_ne j i with rfl | hj <;> simp [*]
    have h₂ : Function.update (1 : N → ℝ) i (a i) * Function.update b i 0 +
        Function.update (0 : N → ℝ) i (b i) = b := by
      funext j
      rcases eq_or_ne j i with rfl | hj <;> simp [*]
    rw [← rescale_rescale G ha₁ ha₂ ha h₁ h₂, h _ (hG.rescale _ _ _) _ _ ha₂ i
      fun j hj => by simp [hj], ih _ _ ha₁ fun j hj => ?_]
    · rw [mul_add, ← mul_assoc, h₁, add_assoc, h₂]
    · rcases eq_or_ne j i with rfl | hji
      · simp
      · simpa [hji] using hab j (by simp [hji, hj])

/-- **Risk sensitivity implies scale invariance**, for two players.

Reference: Thomson, *Cooperative models of bargaining* (1994), Theorem 16, the first part. -/
theorem IsRiskSensitive.rescale {φ : BargainingGame (Fin 2) → Fin 2 → ℝ} (h : IsRiskSensitive φ)
    (h' : SelectsEfficient φ) {G : BargainingGame (Fin 2)} (hG : G.IsComprehensive)
    (a b : Fin 2 → ℝ) (ha : ∀ i, 0 < a i) : φ (G.rescale a b ha) = a * φ G + b := by
  refine rescale_of_single (fun G hG a b ha i hi => ?_) hG a b ha
  have hx := h' G hG
  have hy := h' _ (hG.rescale a b ha)
  have hi' : φ (G.rescale a b ha) i = (a * φ G + b) i := h.rescale_apply hG ha hi
  have hmem : a * φ G + b ∈ (G.rescale a b ha).alternatives := ⟨_, hx.1, rfl⟩
  -- Both agreements are efficient and equal for the player `i`.
  rcases le_total (φ (G.rescale a b ha) (i + 1)) ((a * φ G + b) (i + 1)) with hle | hle
  · refine (hy.2 _ hmem fun j => ?_).symm
    obtain rfl | rfl : j = i ∨ j = i + 1 := by omega
    exacts [hi'.le, hle]
  · obtain ⟨z, hz, hzy⟩ := hy.1
    have hzy' (j : Fin 2) : a j * z j + b j = φ (G.rescale a b ha) j := congrFun hzy j
    have := hx.2 z hz fun j => by
      have hj : (a * φ G + b) j ≤ φ (G.rescale a b ha) j := by
        obtain rfl | rfl : j = i ∨ j = i + 1 := by omega
        exacts [hi'.ge, hle]
      rw [← hzy' j] at hj
      exact le_of_mul_le_mul_left (le_of_add_le_add_right hj) (ha j)
    rw [← hzy, this]

/-- **Strong risk sensitivity implies scale invariance**, for any number of players.

Reference: Thomson, *Cooperative models of bargaining* (1994), Theorem 16, the second part. The
chapter also asks for efficient agreements, but this is not needed. -/
theorem IsStronglyRiskSensitive.rescale [Finite N] {φ : BargainingGame N → N → ℝ}
    (h : IsStronglyRiskSensitive φ) {G : BargainingGame N} (hG : G.IsComprehensive)
    (a b : N → ℝ) (ha : ∀ i, 0 < a i) : φ (G.rescale a b ha) = a * φ G + b := by
  refine rescale_of_single (fun G hG a b ha i hi => funext fun j => ?_) hG a b ha
  rcases eq_or_ne j i with rfl | hj
  · exact h.1.rescale_apply hG ha hi
  · have h₁ := h.2 G _ _ i _ hG (hG.rescale a b ha) G.isBasic_self
      (G.isMoreCautious_rescale ha hi) j hj
    have h₂ := h.2 _ _ _ i _ (hG.rescale a b ha) ((hG.rescale a b ha).rescale _ _ _)
      (isBasic_self _) ((G.rescale a b ha).isMoreCautious_rescale (a := a⁻¹) (b := -(a⁻¹ * b))
        (fun i => inv_pos.2 (ha i)) (i := i) fun j hj => by simp [hi j hj]) j hj
    rw [rescale_back] at h₂
    simpa [hi j hj] using h₂.antisymm h₁

/-! ### The two solutions -/

/-- The Nash solution is sensitive to risk.

Reference: Thomson, *Cooperative models of bargaining* (1994), Theorem 15. -/
theorem isRiskSensitive_nashSolution [Fintype N] : IsRiskSensitive (nashSolution (N := N)) := by
  intro G H K i k _ _ hK h
  obtain ⟨y, hy, hyH, hle⟩ := h.exists_nashSolution_le hK
  rw [hyH, changeUtility_self]
  exact h.strictMonoOn.monotoneOn ⟨y, hK.1 hy, rfl⟩
    ⟨_, G.isNashSolution_nashSolution.1, rfl⟩ hle

/-- The Kalai–Smorodinsky solution is strongly sensitive to risk.

Reference: Thomson, *Cooperative models of bargaining* (1994), Theorem 15. -/
theorem isStronglyRiskSensitive_kalaiSmorodinsky [Finite N] [Nonempty N] :
    IsStronglyRiskSensitive (kalaiSmorodinsky (N := N)) := by
  refine ⟨fun G H K i k hG hH hK h => ?_, fun G H K i k _ hH hK h j hj =>
    h.kalaiSmorodinsky_le hK hH hj⟩
  by_contra! hlt
  have hx := G.kalaiSmorodinsky_mem
  have hGi : G.kalaiSmorodinsky i = (1 - G.maxShare) * G.disagreement i +
      G.maxShare * G.utopia i := by
    rw [kalaiSmorodinsky, shareOfUtopia_apply]
    ring
  have hHi : H.kalaiSmorodinsky i = (1 - H.maxShare) * k (G.disagreement i) +
      H.maxShare * k (G.utopia i) := by
    rw [kalaiSmorodinsky, shareOfUtopia_apply, h.utopia_eq hK, h.disagreement_eq,
      changeUtility_self, changeUtility_self]
    ring
  -- With the same share, the cautious player would not gain.
  have hshare : G.maxShare < H.maxShare := by
    refine lt_of_le_of_ne (h.maxShare_le hK hH) fun heq => hlt.not_ge ?_
    obtain ⟨w, hw, hwi⟩ := G.exists_eq_utopia i
    have := h.concaveOn.2 ⟨_, G.disagreement_mem, rfl⟩ ⟨w, hw, hwi⟩
      (sub_nonneg.2 G.maxShare_le_one) G.maxShare_nonneg (by ring)
    rw [hHi, hGi, ← heq]
    simpa only [smul_eq_mul] using this
  -- So some old agreement would be better for everybody.
  obtain ⟨_, ⟨z, hz, rfl⟩, hzy⟩ := (h.isBasic hK).2 _ H.kalaiSmorodinsky_mem
  refine isWeaklyEfficient_kalaiSmorodinsky hG z (hK.1 hz) fun j => ?_
  rcases eq_or_ne j i with rfl | hj
  · have hlt' := hlt.trans_le (hzy j)
    rw [changeUtility_self] at hlt'
    exact (h.strictMonoOn.lt_iff_lt ⟨_, hx, rfl⟩ ⟨z, hK.1 hz, rfl⟩).1 hlt'
  · have hzj := hzy j
    rw [changeUtility_of_ne hj] at hzj
    refine lt_of_lt_of_le ?_ hzj
    have := mul_lt_mul_of_pos_right hshare (sub_pos.2 (G.disagreement_lt_utopia j))
    rw [kalaiSmorodinsky, kalaiSmorodinsky, shareOfUtopia_apply, shareOfUtopia_apply,
      h.utopia_eq hK, h.disagreement_eq, changeUtility_of_ne hj, changeUtility_of_ne hj]
    linarith

end

end BargainingGame

end GameTheoryLib
