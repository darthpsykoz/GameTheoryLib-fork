module

public import GameTheoryLib.Coalitional.Bargaining.Defs

import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The Kalai–Smorodinsky bargaining solution

The utopia point gives each player the largest payoff that the player can get in any agreement. The
Kalai–Smorodinsky solution is the best agreement on the line from the disagreement point to the
utopia point, so that all players get the same share of their largest possible gain.

For two players who can always give up a part of their gains, it is the only solution concept that
is symmetric, efficient, covariant under positive affine transformations, and monotone: more
alternatives with the same utopia point hurt nobody. The Nash solution is not monotone in this
sense.
-/

open Set

namespace GameTheoryLib

namespace BargainingGame

variable {N : Type*}

@[expose] public section

/-- No agreement is worse than the disagreement point for any player, and the players can give up a
part of their gains.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed., 2020), §16.8, where the family of these
games with disagreement point zero is called `F₀`. -/
def IsComprehensive (G : BargainingGame N) : Prop :=
  ∀ x ∈ G.alternatives, G.disagreement ≤ x ∧
    ∀ y, G.disagreement ≤ y → y ≤ x → y ∈ G.alternatives

/-- The largest payoff that each player can get in an agreement.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed., 2020), equations (16.40) and
(16.41). -/
noncomputable def utopia (G : BargainingGame N) (i : N) : ℝ :=
  sSup ((fun x => x i) '' G.alternatives)

theorem exists_eq_utopia (G : BargainingGame N) (i : N) :
    ∃ x ∈ G.alternatives, x i = G.utopia i :=
  (G.isCompact.image (continuous_apply i)).sSup_mem ⟨_, mem_image_of_mem _ G.disagreement_mem⟩

variable {G : BargainingGame N} {x : N → ℝ}

theorem le_utopia (hx : x ∈ G.alternatives) (i : N) : x i ≤ G.utopia i :=
  le_csSup (G.isCompact.image (continuous_apply i)).bddAbove (mem_image_of_mem _ hx)

theorem utopia_eq {c : ℝ} {i : N} (h : ∀ x ∈ G.alternatives, x i ≤ c)
    (h' : ∃ x ∈ G.alternatives, x i = c) : G.utopia i = c := by
  obtain ⟨x, hx, rfl⟩ := h'
  exact IsGreatest.csSup_eq ⟨mem_image_of_mem _ hx, forall_mem_image.2 h⟩

theorem disagreement_lt_utopia (G : BargainingGame N) (i : N) :
    G.disagreement i < G.utopia i := by
  obtain ⟨x, hx, h⟩ := G.exists_lt
  exact (h i).trans_le (le_utopia hx i)

theorem utopia_rescale (G : BargainingGame N) (a b : N → ℝ) (ha : ∀ i, 0 < a i) :
    (G.rescale a b ha).utopia = a * G.utopia + b := by
  funext i
  refine utopia_eq ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact add_le_add_left (mul_le_mul_of_nonneg_left (le_utopia hx i) (ha i).le) _
  · obtain ⟨x, hx, h⟩ := G.exists_eq_utopia i
    exact ⟨_, ⟨x, hx, rfl⟩, by simp [h]⟩

theorem IsComprehensive.rescale (hG : G.IsComprehensive) (a b : N → ℝ) (ha : ∀ i, 0 < a i) :
    (G.rescale a b ha).IsComprehensive := by
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨hd, h⟩ := hG x hx
  refine ⟨fun i => add_le_add_left (mul_le_mul_of_nonneg_left (hd i) (ha i).le) _,
    fun y hdy hyx => ⟨fun i => (y i - b i) / a i, h _ (fun i => ?_) fun i => ?_,
      funext fun i => ?_⟩⟩
  · rw [le_div_iff₀ (ha i)]
    have := hdy i
    simp only [BargainingGame.rescale, Pi.add_apply, Pi.mul_apply] at this
    linarith
  · rw [div_le_iff₀ (ha i)]
    have := hyx i
    simp only [Pi.add_apply, Pi.mul_apply] at this
    linarith
  · have := (ha i).ne'
    simp only [Pi.add_apply, Pi.mul_apply]
    field_simp
    ring

/-- The point on the line from the disagreement point to the utopia point at which each player gets
the share `t` of the largest possible gain. -/
noncomputable def shareOfUtopia (G : BargainingGame N) (t : ℝ) : N → ℝ :=
  G.disagreement + t • (G.utopia - G.disagreement)

theorem shareOfUtopia_apply (G : BargainingGame N) (t : ℝ) (i : N) :
    G.shareOfUtopia t i = G.disagreement i + t * (G.utopia i - G.disagreement i) := rfl

/-- The largest share of the possible gains that all players can get at the same time. -/
noncomputable def maxShare (G : BargainingGame N) : ℝ :=
  sSup {t | t ≤ 1 ∧ G.shareOfUtopia t ∈ G.alternatives}

/-- The best agreement on the line from the disagreement point to the utopia point.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed., 2020), Theorem 16.32. -/
noncomputable def kalaiSmorodinsky (G : BargainingGame N) : N → ℝ := G.shareOfUtopia G.maxShare

theorem maxShare_isGreatest [Nonempty N] (G : BargainingGame N) :
    IsGreatest {t | G.shareOfUtopia t ∈ G.alternatives} G.maxShare := by
  have hset : {t | t ≤ 1 ∧ G.shareOfUtopia t ∈ G.alternatives} =
      {t | G.shareOfUtopia t ∈ G.alternatives} := by
    ext t
    refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
    have i := Classical.arbitrary N
    have := le_utopia h i
    rw [shareOfUtopia_apply] at this
    have hpos := sub_pos.2 (G.disagreement_lt_utopia i)
    exact le_of_mul_le_mul_right (by linarith) hpos
  have hclosed : IsClosed {t | t ≤ 1 ∧ G.shareOfUtopia t ∈ G.alternatives} :=
    isClosed_Iic.inter (G.isCompact.isClosed.preimage (by unfold shareOfUtopia; fun_prop))
  have hmem := hclosed.csSup_mem ⟨0, zero_le_one, by simp [shareOfUtopia, G.disagreement_mem]⟩
    ⟨1, fun _ h => h.1⟩
  rw [← hset]
  exact ⟨hmem, fun t ht => le_csSup ⟨1, fun _ h => h.1⟩ ht⟩

variable [Nonempty N]

theorem maxShare_nonneg (G : BargainingGame N) : 0 ≤ G.maxShare :=
  G.maxShare_isGreatest.2 (by simp [shareOfUtopia, G.disagreement_mem])

theorem kalaiSmorodinsky_mem (G : BargainingGame N) : G.kalaiSmorodinsky ∈ G.alternatives :=
  G.maxShare_isGreatest.1

theorem maxShare_le_one (G : BargainingGame N) : G.maxShare ≤ 1 := by
  have i := Classical.arbitrary N
  have := le_utopia G.kalaiSmorodinsky_mem i
  rw [kalaiSmorodinsky, shareOfUtopia_apply] at this
  have hpos := sub_pos.2 (G.disagreement_lt_utopia i)
  exact le_of_mul_le_mul_right (by linarith) hpos

theorem maxShare_eq {t : ℝ} (h : G.shareOfUtopia t ∈ G.alternatives)
    (h' : ∀ s, G.shareOfUtopia s ∈ G.alternatives → s ≤ t) : G.maxShare = t :=
  G.maxShare_isGreatest.unique ⟨h, h'⟩

omit [Nonempty N] in
theorem shareOfUtopia_rescale (G : BargainingGame N) (a b : N → ℝ) (ha : ∀ i, 0 < a i) (t : ℝ) :
    (G.rescale a b ha).shareOfUtopia t = a * G.shareOfUtopia t + b := by
  funext i
  simp only [shareOfUtopia_apply, utopia_rescale, Pi.add_apply, Pi.mul_apply]
  simp only [rescale, Pi.add_apply, Pi.mul_apply]
  ring

/-- The Kalai–Smorodinsky solution does not depend on the units and the origins of the utilities.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed., 2020), Theorem 16.32. -/
theorem kalaiSmorodinsky_rescale (G : BargainingGame N) (a b : N → ℝ) (ha : ∀ i, 0 < a i) :
    (G.rescale a b ha).kalaiSmorodinsky = a * G.kalaiSmorodinsky + b := by
  have hinj : Function.Injective fun x : N → ℝ => a * x + b := fun x y hxy => funext fun i =>
    mul_left_cancel₀ (ha i).ne' (add_right_cancel (congrFun hxy i))
  have : (G.rescale a b ha).maxShare = G.maxShare := by
    refine maxShare_eq ?_ fun s hs => G.maxShare_isGreatest.2 ?_
    · rw [shareOfUtopia_rescale]
      exact mem_image_of_mem _ G.maxShare_isGreatest.1
    · rw [shareOfUtopia_rescale] at hs
      exact hinj.mem_set_image.1 hs
  rw [kalaiSmorodinsky, this, shareOfUtopia_rescale, kalaiSmorodinsky]

/-- More alternatives with the same utopia point hurt nobody.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed., 2020), Definition 16.28 and Theorem
16.32. -/
theorem kalaiSmorodinsky_mono {H : BargainingGame N} (hd : G.disagreement = H.disagreement)
    (hu : G.utopia = H.utopia) (hsub : G.alternatives ⊆ H.alternatives) :
    G.kalaiSmorodinsky ≤ H.kalaiSmorodinsky := by
  have hshare (t : ℝ) : G.shareOfUtopia t = H.shareOfUtopia t := by
    rw [shareOfUtopia, shareOfUtopia, hd, hu]
  have hle : G.maxShare ≤ H.maxShare :=
    H.maxShare_isGreatest.2 (mem_ofPred_eq ▸ hshare G.maxShare ▸ hsub G.kalaiSmorodinsky_mem)
  intro i
  rw [kalaiSmorodinsky, hshare, kalaiSmorodinsky, shareOfUtopia_apply, shareOfUtopia_apply]
  have := (sub_pos.2 (H.disagreement_lt_utopia i)).le
  gcongr

omit [Nonempty N] in
/-- In a symmetric game everybody gets the same at the Kalai–Smorodinsky solution.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed., 2020), Theorem 16.32. -/
theorem kalaiSmorodinsky_apply_eq (hG : G.IsSymmetric) (i j : N) :
    G.kalaiSmorodinsky i = G.kalaiSmorodinsky j := by
  classical
  have hle (i j : N) : G.utopia i ≤ G.utopia j := by
    obtain ⟨x, hx, h⟩ := G.exists_eq_utopia i
    have := le_utopia (hG.2 x hx (Equiv.swap i j)) j
    rwa [Function.comp_apply, Equiv.swap_apply_right, h] at this
  rw [kalaiSmorodinsky, shareOfUtopia_apply, shareOfUtopia_apply, hG.1 i j,
    le_antisymm (hle i j) (hle j i)]

end

section TwoPlayers

variable {G : BargainingGame (Fin 2)}

/-- No agreement is better for both players. -/
private theorem not_forall_lt (hG : G.IsComprehensive) {w : Fin 2 → ℝ}
    (hw : w ∈ G.alternatives) : ¬ ∀ i, G.kalaiSmorodinsky i < w i := by
  intro h
  have hgain (i : Fin 2) := sub_pos.2 (G.disagreement_lt_utopia i)
  set e : Fin 2 → ℝ := fun i => (w i - G.kalaiSmorodinsky i) / (G.utopia i - G.disagreement i)
  have he (i : Fin 2) : 0 < e i := div_pos (sub_pos.2 (h i)) (hgain i)
  set δ := min (e 0) (e 1)
  have hδ : 0 < δ := lt_min (he 0) (he 1)
  have hδe (i : Fin 2) : δ ≤ e i := by
    fin_cases i
    exacts [min_le_left _ _, min_le_right _ _]
  have hmem : G.shareOfUtopia (G.maxShare + δ) ∈ G.alternatives := by
    refine (hG w hw).2 _ (fun i => ?_) fun i => ?_
    · rw [shareOfUtopia_apply]
      have := mul_nonneg (add_nonneg G.maxShare_nonneg hδ.le) (hgain i).le
      linarith
    · have h₁ := mul_le_mul_of_nonneg_right (hδe i) (hgain i).le
      rw [div_mul_cancel₀ _ (hgain i).ne', kalaiSmorodinsky, shareOfUtopia_apply] at h₁
      rw [shareOfUtopia_apply, add_mul]
      linarith
  linarith [G.maxShare_isGreatest.2 hmem]

/-- For two players who can give up a part of their gains, the Kalai–Smorodinsky solution is
efficient.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed., 2020), Theorem 16.32. -/
public theorem isEfficient_kalaiSmorodinsky (hG : G.IsComprehensive) :
    G.IsEfficient G.kalaiSmorodinsky := by
  intro y hy hle
  by_contra hne
  obtain ⟨i, hi⟩ : ∃ i, G.kalaiSmorodinsky i < y i := by
    by_contra! h
    exact hne (le_antisymm h hle)
  obtain ⟨j, hj⟩ : ∃ j, ∀ k, k = i ∨ k = j := by
    fin_cases i
    exacts [⟨1, by decide⟩, ⟨0, by decide⟩]
  have hgain (i : Fin 2) := sub_pos.2 (G.disagreement_lt_utopia i)
  have hshare : G.maxShare < 1 := by
    have h := hi.trans_le (le_utopia hy i)
    rw [kalaiSmorodinsky, shareOfUtopia_apply] at h
    exact lt_of_mul_lt_mul_right (by linarith) (hgain i).le
  obtain ⟨z, hz, hzj⟩ := G.exists_eq_utopia j
  have hxj : G.kalaiSmorodinsky j < z j := by
    rw [hzj, kalaiSmorodinsky, shareOfUtopia_apply]
    linarith [mul_lt_mul_of_pos_right hshare (hgain j)]
  have hdi : G.disagreement i ≤ G.kalaiSmorodinsky i := (hG _ G.kalaiSmorodinsky_mem).1 i
  have hdz : G.disagreement i ≤ z i := (hG z hz).1 i
  have hD : 0 < 2 * (y i - G.disagreement i) := by linarith
  set s := (y i - G.kalaiSmorodinsky i) / (2 * (y i - G.disagreement i)) with hs
  have hs0 : 0 < s := div_pos (sub_pos.2 hi) hD
  have hs1 : s < 1 := (div_lt_one hD).2 (by linarith)
  have hsD : s * (y i - G.disagreement i) = (y i - G.kalaiSmorodinsky i) / 2 := by
    have : y i - G.disagreement i ≠ 0 := by linarith
    rw [hs]
    field_simp
  refine not_forall_lt hG (G.convex hy hz (sub_nonneg.2 hs1.le) hs0.le (by ring)) fun k => ?_
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rcases hj k with rfl | rfl
  · linarith [mul_le_mul_of_nonneg_left hdz hs0.le]
  · linarith [mul_lt_mul_of_pos_left hxj hs0,
      mul_le_mul_of_nonneg_left (hle k) (sub_nonneg.2 hs1.le)]

/-- Both players can get half of their largest possible gain. -/
private theorem half_le_maxShare (hG : G.IsComprehensive) : 1 / 2 ≤ G.maxShare := by
  obtain ⟨y, hy, h₀⟩ := G.exists_eq_utopia 0
  obtain ⟨z, hz, h₁⟩ := G.exists_eq_utopia 1
  refine G.maxShare_isGreatest.2 ((hG _ (G.convex hy hz (a := 1 / 2) (b := 1 / 2) (by norm_num)
    (by norm_num) (by norm_num))).2 _ (fun i => ?_) fun i => ?_)
  · rw [shareOfUtopia_apply]
    linarith [G.disagreement_lt_utopia i]
  · have h₂ := (hG y hy).1 1
    have h₃ := (hG z hz).1 0
    simp only [shareOfUtopia_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    fin_cases i
    · change _ + 1 / 2 * (G.utopia 0 - G.disagreement 0) ≤ 1 / 2 * y 0 + 1 / 2 * z 0
      change G.disagreement 0 + _ ≤ _
      linarith
    · change G.disagreement 1 + 1 / 2 * (G.utopia 1 - G.disagreement 1) ≤
        1 / 2 * y 1 + 1 / 2 * z 1
      linarith

/-- The symmetric game with utopia point `(1, 1)` whose efficient symmetric agreement gives `t` to
both players. -/
private noncomputable def kite (t : ℝ) (ht : 1 / 2 ≤ t) (ht' : t ≤ 1) : BargainingGame (Fin 2) where
  alternatives := {y | (∀ i, 0 ≤ y i) ∧
    t * y 0 + (1 - t) * y 1 ≤ t ∧ (1 - t) * y 0 + t * y 1 ≤ t}
  disagreement := 0
  isCompact := by
    refine (isCompact_Icc (a := (0 : Fin 2 → ℝ)) (b := 1)).of_isClosed_subset ?_ ?_
    · simp only [ofPred_and, ofPred_forall]
      exact (isClosed_iInter fun i => isClosed_le (by fun_prop) (by fun_prop)).inter
        ((isClosed_le (by fun_prop) (by fun_prop)).inter
          (isClosed_le (by fun_prop) (by fun_prop)))
    · rintro y ⟨h, h₀, h₁⟩
      have hp : 0 < t := by linarith
      have := mul_nonneg (sub_nonneg.2 ht') (h 0)
      have := mul_nonneg (sub_nonneg.2 ht') (h 1)
      refine ⟨h, fun i => le_of_mul_le_mul_left ?_ hp⟩
      fin_cases i
      · change t * y 0 ≤ t * 1
        linarith
      · change t * y 1 ≤ t * 1
        linarith
  convex := by
    rintro y ⟨h, h₀, h₁⟩ z ⟨h', h₀', h₁'⟩ a b ha hb hab
    refine ⟨fun i => add_nonneg (mul_nonneg ha (h i)) (mul_nonneg hb (h' i)), ?_, ?_⟩ <;>
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    · have := add_le_add (mul_le_mul_of_nonneg_left h₀ ha) (mul_le_mul_of_nonneg_left h₀' hb)
      rw [← add_mul, hab] at this
      linarith
    · have := add_le_add (mul_le_mul_of_nonneg_left h₁ ha) (mul_le_mul_of_nonneg_left h₁' hb)
      rw [← add_mul, hab] at this
      linarith
  disagreement_mem := by
    have : 0 ≤ t := by linarith
    simpa using this
  exists_lt := ⟨fun _ => t, ⟨fun _ => by linarith, by linarith, by linarith⟩, fun _ => by
    change 0 < t
    linarith⟩

private theorem kite_isComprehensive {t : ℝ} (ht : 1 / 2 ≤ t) (ht' : t ≤ 1) :
    (kite t ht ht').IsComprehensive := by
  rintro y ⟨h, h₀, h₁⟩
  have hp : 0 ≤ t := by linarith
  have hq := sub_nonneg.2 ht'
  refine ⟨h, fun z hz hzy => ⟨hz, ?_, ?_⟩⟩
  · linarith [mul_le_mul_of_nonneg_left (hzy 0) hp, mul_le_mul_of_nonneg_left (hzy 1) hq]
  · linarith [mul_le_mul_of_nonneg_left (hzy 1) hp, mul_le_mul_of_nonneg_left (hzy 0) hq]

private theorem kite_isSymmetric {t : ℝ} (ht : 1 / 2 ≤ t) (ht' : t ≤ 1) :
    (kite t ht ht').IsSymmetric := by
  refine ⟨fun _ _ => rfl, ?_⟩
  rintro y ⟨h, h₀, h₁⟩ π
  refine ⟨fun i => h (π i), ?_⟩
  have hπ : (π 0 = 0 ∧ π 1 = 1) ∨ (π 0 = 1 ∧ π 1 = 0) := by
    revert π
    decide
  simp only [Function.comp_apply]
  rcases hπ with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> rw [h0, h1] <;> constructor <;> linarith

private theorem kite_utopia {t : ℝ} (ht : 1 / 2 ≤ t) (ht' : t ≤ 1) :
    (kite t ht ht').utopia = 1 := by
  have hp : 0 < t := by linarith
  funext i
  refine utopia_eq ?_ ⟨Pi.single i 1, ⟨fun j => ?_, ?_⟩, by simp⟩
  · rintro y ⟨h, h₀, h₁⟩
    have := mul_nonneg (sub_nonneg.2 ht') (h 0)
    have := mul_nonneg (sub_nonneg.2 ht') (h 1)
    refine le_of_mul_le_mul_left ?_ hp
    fin_cases i
    · change t * y 0 ≤ t * 1
      linarith
    · change t * y 1 ≤ t * 1
      linarith
  · rw [Pi.single_apply]
    split <;> norm_num
  · fin_cases i <;> simp <;> linarith

@[expose] public section

/-- Four properties of a solution concept `φ` on the two-player games in which the players can give
up a part of their gains: symmetry, efficiency, covariance under positive affine transformations,
and monotonicity for games with the same utopia point.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed., 2020), Definitions 16.6, 16.8, 16.13,
and 16.28. The book fixes the disagreement point zero and asks for covariance under changes of the
units. -/
structure SatisfiesKalaiSmorodinskyAxioms
    (φ : BargainingGame (Fin 2) → Fin 2 → ℝ) : Prop where
  mem (G : BargainingGame (Fin 2)) : G.IsComprehensive → φ G ∈ G.alternatives
  symmetric (G : BargainingGame (Fin 2)) : G.IsComprehensive → G.IsSymmetric → φ G 0 = φ G 1
  efficient (G : BargainingGame (Fin 2)) : G.IsComprehensive → G.IsEfficient (φ G)
  covariant (G : BargainingGame (Fin 2)) (a b : Fin 2 → ℝ) (ha : ∀ i, 0 < a i) :
    G.IsComprehensive → φ (G.rescale a b ha) = a * φ G + b
  monotone (G H : BargainingGame (Fin 2)) : G.IsComprehensive → H.IsComprehensive →
    G.disagreement = H.disagreement → G.utopia = H.utopia → G.alternatives ⊆ H.alternatives →
    φ G ≤ φ H

/-- **The Kalai–Smorodinsky theorem.** On the two-player games in which the players can give up a
part of their gains, the best agreement on the line to the utopia point is the only solution that is
symmetric, efficient, covariant under positive affine transformations, and monotone for games with
the same utopia point.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed., 2020), Theorem 16.32. -/
theorem satisfiesKalaiSmorodinskyAxioms_iff {φ : BargainingGame (Fin 2) → Fin 2 → ℝ} :
    SatisfiesKalaiSmorodinskyAxioms φ ↔ ∀ G, G.IsComprehensive → φ G = G.kalaiSmorodinsky := by
  constructor
  · intro h G hG
    have hgain (i : Fin 2) := sub_pos.2 (G.disagreement_lt_utopia i)
    set a : Fin 2 → ℝ := fun i => (G.utopia i - G.disagreement i)⁻¹
    set b : Fin 2 → ℝ := fun i => -(G.disagreement i / (G.utopia i - G.disagreement i))
    have ha (i : Fin 2) : 0 < a i := inv_pos.2 (hgain i)
    have hval (y : Fin 2 → ℝ) (i : Fin 2) :
        (a * y + b) i = (y i - G.disagreement i) / (G.utopia i - G.disagreement i) := by
      simp only [a, b, Pi.add_apply, Pi.mul_apply]
      ring
    set G' := G.rescale a b ha
    set t := G.maxShare
    have hG' : G'.IsComprehensive := hG.rescale a b ha
    have ht : 1 / 2 ≤ t := half_le_maxShare hG
    have ht' : t ≤ 1 := G.maxShare_le_one
    have hd' : G'.disagreement = 0 := funext fun i => (hval _ i).trans (by simp)
    have hu' : G'.utopia = 1 := (utopia_rescale G a b ha).trans
      (funext fun i => (hval _ i).trans (div_self (hgain i).ne'))
    have hks : a * G.kalaiSmorodinsky + b = fun _ => t := funext fun i => (hval _ i).trans (by
      rw [kalaiSmorodinsky, shareOfUtopia_apply, add_sub_cancel_left,
        mul_div_cancel_right₀ _ (hgain i).ne'])
    have hks' : G'.kalaiSmorodinsky = fun _ => t := (kalaiSmorodinsky_rescale G a b ha).trans hks
    have htmem : (fun _ => t) ∈ G'.alternatives := hks' ▸ G'.kalaiSmorodinsky_mem
    have hp : 0 < t := by linarith
    -- The symmetric game is contained in the normalized game.
    have hsub : (kite t ht ht').alternatives ⊆ G'.alternatives := by
      have key (i j : Fin 2) (hij : ∀ k, k = i ∨ k = j) (y : Fin 2 → ℝ) (hy : ∀ k, 0 ≤ y k)
          (hle : y j ≤ y i) (hyt : t * y i + (1 - t) * y j ≤ t) : y ∈ G'.alternatives := by
        obtain ⟨z, hz, hzi⟩ := G'.exists_eq_utopia i
        rw [hu'] at hzi
        have hz0 (k : Fin 2) : 0 ≤ z k := by
          have := (hG' z hz).1 k
          rwa [hd'] at this
        have hα : 0 ≤ y j / t := div_nonneg (hy j) hp.le
        have hαt : y j / t * t = y j := div_mul_cancel₀ _ hp.ne'
        have hα' : y j / t ≤ 1 := by
          rw [div_le_one hp]
          have := hy j
          nlinarith
        -- Combine the symmetric agreement with the best agreement for player `i`.
        have hβ : y i - y j ≤ 1 - y j / t := by
          rw [le_sub_iff_add_le, ← mul_le_mul_iff_left₀ hp, add_mul, hαt]
          linarith
        have hw := G'.convex htmem hz hα (sub_nonneg.2 hα') (by ring)
        refine (hG' _ hw).2 y (by rw [hd']; exact hy) fun k => ?_
        have hk := mul_nonneg (sub_nonneg.2 hα') (hz0 k)
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hαt]
        rcases hij k with rfl | rfl
        · rw [hzi]
          simp only [Pi.one_apply]
          linarith
        · linarith
      rintro y ⟨h0, h₀, h₁⟩
      rcases le_total (y 1) (y 0) with hle | hle
      · exact key 0 1 (by decide) y h0 hle h₀
      · exact key 1 0 (by decide) y h0 hle (by linarith)
    have hK := kite_isComprehensive ht ht'
    have hφK : φ (kite t ht ht') = fun _ => t := by
      have hmem := h.mem _ hK
      have hs := h.symmetric _ hK (kite_isSymmetric ht ht')
      refine (h.efficient _ hK _ ⟨fun _ => hp.le, by linarith, by linarith⟩ ?_).symm
      have h0 : φ (kite t ht ht') 0 ≤ t := by
        have := hmem.2.1
        rw [← hs] at this
        linarith
      intro i
      fin_cases i
      exacts [h0, hs ▸ h0]
    have hle : (fun _ => t) ≤ φ G' := hφK ▸ h.monotone _ _ hK hG' hd'.symm
      ((kite_utopia ht ht').trans hu'.symm) hsub
    have hφG' : φ G' = fun _ => t := by
      have := isEfficient_kalaiSmorodinsky hG' _ (h.mem _ hG') (hks' ▸ hle)
      rwa [hks'] at this
    have hφ : a * φ G + b = a * G.kalaiSmorodinsky + b := by
      rw [← h.covariant G a b ha hG, hks]
      exact hφG'
    funext i
    exact mul_left_cancel₀ (ha i).ne' (add_right_cancel (congrFun hφ i))
  · intro h
    refine ⟨fun G hG => ?_, fun G hG hs => ?_, fun G hG => ?_, fun G a b ha hG => ?_,
      fun G H hG hH hd hu hsub => ?_⟩
    · exact h G hG ▸ G.kalaiSmorodinsky_mem
    · rw [h G hG]
      exact kalaiSmorodinsky_apply_eq hs 0 1
    · exact h G hG ▸ isEfficient_kalaiSmorodinsky hG
    · rw [h G hG, h _ (hG.rescale a b ha), kalaiSmorodinsky_rescale]
    · rw [h G hG, h H hH]
      exact kalaiSmorodinsky_mono hd hu hsub

end

end TwoPlayers

end BargainingGame

end GameTheoryLib
