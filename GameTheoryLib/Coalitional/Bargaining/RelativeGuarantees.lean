module

public import GameTheoryLib.Coalitional.Bargaining.NewPlayers

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Lattice
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Who loses more when new players arrive?

When new players arrive, the first players often have to give up a part of their gains. Is this
fair to all of the first players? We compare the percentages that they lose.

At the Kalai–Smorodinsky solution and at the egalitarian solution, all of the first players lose the
same percentage. So the relative guarantee of these solutions is one, and this is the best possible
value.

No other solutions have this property and a few standard properties. If the solution does not depend
on the units of the utilities, then it is the Kalai–Smorodinsky solution. If it is independent of
irrelevant alternatives, then it is the egalitarian solution. This holds for any number of players.
-/

open Set

namespace GameTheoryLib

namespace BargainingGame

@[expose] public section

/-- A family of solution concepts, one for each finite set of players. In this file, we only look at
games in which the disagreement point is zero and the players can give up a part of their gains.
Then the solution must be an agreement that cannot be improved for everybody, and it does not depend
on the names of the players.

Reference: Thomson, *Cooperative models of bargaining*, in: Handbook of Game Theory 2 (1994),
Sections 2.3 and 6, Weak Pareto-optimality and Anonymity. -/
structure IsStandardFamily (φ : ∀ N : Type, BargainingGame N → N → ℝ) : Prop where
  mem {N : Type} [Finite N] [Nonempty N] {G : BargainingGame N} (hG : G.IsComprehensive)
    (hd : G.disagreement = 0) : φ N G ∈ G.alternatives
  weaklyEfficient {N : Type} [Finite N] [Nonempty N] {G : BargainingGame N}
    (hG : G.IsComprehensive) (hd : G.disagreement = 0) : G.IsWeaklyEfficient (φ N G)
  anonymous {M N : Type} [Finite N] [Nonempty N] {G : BargainingGame N} (hG : G.IsComprehensive)
    (hd : G.disagreement = 0) (e : M ≃ N) (i : M) : φ M (G.among e.toEmbedding) i = φ N G (e i)

/-- **The relative guarantee is at least `c`.** When new players arrive, compare what two of the
first players keep. The share that player `i` keeps is at least `c` times the share that player `j`
keeps. We write this without fractions.

Reference: Thomson, *Cooperative models of bargaining*, in: Handbook of Game Theory 2 (1994),
Section 6.5. -/
def HasRelativeGuarantee (φ : ∀ N : Type, BargainingGame N → N → ℝ) (c : ℝ) : Prop :=
  ∀ {M N : Type} [Finite N] [Nonempty M] {G : BargainingGame N}, G.IsComprehensive →
    G.disagreement = 0 → ∀ (f : M ↪ N) (i j : M),
      c * (φ N G (f j) * φ M (G.among f) i) ≤ φ N G (f i) * φ M (G.among f) j

/-- The solutions do not depend on the units of the utilities. -/
def IsScaleInvariantFamily (φ : ∀ N : Type, BargainingGame N → N → ℝ) : Prop :=
  ∀ {N : Type} [Finite N] [Nonempty N] {G : BargainingGame N}, G.IsComprehensive →
    G.disagreement = 0 → ∀ (a : N → ℝ) (ha : ∀ i, 0 < a i),
      φ N (G.rescale a 0 ha) = a * φ N G

/-- The solutions are independent of irrelevant alternatives. -/
def IsIndependentFamily (φ : ∀ N : Type, BargainingGame N → N → ℝ) : Prop :=
  ∀ {N : Type} [Finite N] [Nonempty N] {G H : BargainingGame N}, G.IsComprehensive →
    H.IsComprehensive → G.disagreement = 0 → H.disagreement = 0 →
      G.alternatives ⊆ H.alternatives → φ N H ∈ G.alternatives → φ N G = φ N H

theorem isStandardFamily_kalaiSmorodinsky :
    IsStandardFamily fun _ G => G.kalaiSmorodinsky where
  mem {_ _ _ G} _ _ := G.kalaiSmorodinsky_mem
  weaklyEfficient hG _ := isWeaklyEfficient_kalaiSmorodinsky hG
  anonymous {M N _ _ G} _ _ e i := by
    have : Nonempty M := e.nonempty
    refine le_antisymm ?_ (G.kalaiSmorodinsky_le_among e.toEmbedding i)
    have h := (G.among e.toEmbedding).kalaiSmorodinsky_le_among e.symm.toEmbedding (e i)
    rw [among_among, show e.symm.toEmbedding.trans e.toEmbedding = Function.Embedding.refl N by
      ext; simp, among_refl] at h
    simpa using h

theorem isStandardFamily_egalitarian : IsStandardFamily fun _ G => G.proportional 1 where
  mem {_ _ _ G} _ _ := G.proportional_mem fun _ => one_pos
  weaklyEfficient hG _ := isWeaklyEfficient_proportional hG fun _ => one_pos
  anonymous {M N _ _ G} _ _ e i := by
    have : Nonempty M := e.nonempty
    refine le_antisymm ?_ (G.proportional_le_among e.toEmbedding (fun _ => one_pos) i)
    have h := (G.among e.toEmbedding).proportional_le_among e.symm.toEmbedding
      (p := 1) (fun _ => one_pos) (e i)
    change _ ≤ ((G.among e.toEmbedding).among e.symm.toEmbedding).proportional 1 _ at h
    rw [among_among, show e.symm.toEmbedding.trans e.toEmbedding = Function.Embedding.refl N by
      ext; simp, among_refl] at h
    simpa using h

/-- **All of the first players lose the same percentage** at the Kalai–Smorodinsky solution.

Reference: Thomson, *Cooperative models of bargaining*, in: Handbook of Game Theory 2 (1994),
Theorem 25, after Chun and Thomson (1989). -/
theorem hasRelativeGuarantee_kalaiSmorodinsky :
    HasRelativeGuarantee (fun _ G => G.kalaiSmorodinsky) 1 := by
  intro M N _ _ G _ hd f i j
  have hd' (k : M) : (G.among f).disagreement k = 0 := congrFun hd (f k)
  simp only [kalaiSmorodinsky, shareOfUtopia_apply, utopia_among, hd', hd, Pi.zero_apply]
  exact le_of_eq (by ring)

/-- All of the first players lose the same percentage at the egalitarian solution.

Reference: Thomson, *Cooperative models of bargaining*, in: Handbook of Game Theory 2 (1994),
Theorem 25, after Chun and Thomson (1989). -/
theorem hasRelativeGuarantee_egalitarian :
    HasRelativeGuarantee (fun _ G => G.proportional 1) 1 := by
  intro M N _ _ G _ hd f i j
  have hd' (k : M) : (G.among f).disagreement k = 0 := congrFun hd (f k)
  simp only [proportional_apply, hd', hd, Pi.zero_apply, Pi.one_apply]
  exact le_of_eq (by ring)

/-- A relative guarantee is never larger than one. -/
theorem HasRelativeGuarantee.le_one {φ : ∀ N : Type, BargainingGame N → N → ℝ}
    (hφ : IsStandardFamily φ) {c : ℝ} (h : HasRelativeGuarantee φ c) : c ≤ 1 := by
  have hconv : Convex ℝ (Icc (0 : Unit → ℝ) 1) := by
    rw [← pi_univ_Icc]
    exact convex_pi fun _ _ => convex_Icc _ _
  let G : BargainingGame Unit := ⟨Icc 0 1, 0, isCompact_Icc, hconv,
    left_mem_Icc.2 zero_le_one, 1, right_mem_Icc.2 zero_le_one, fun _ => one_pos⟩
  have hG : G.IsComprehensive := fun x hx => ⟨hx.1, fun y hy hyx => ⟨hy, hyx.trans hx.2⟩⟩
  have hpos : 0 < φ Unit G () := by
    by_contra! hle
    exact hφ.weaklyEfficient hG rfl 1 (right_mem_Icc.2 zero_le_one) fun _ =>
      hle.trans_lt one_pos
  have := h hG rfl (Function.Embedding.refl Unit) () ()
  rw [among_refl] at this
  exact le_of_mul_le_mul_right (this.trans_eq (one_mul _).symm) (mul_pos hpos hpos)

/-- With the relative guarantee one, all first players keep the same share. -/
theorem HasRelativeGuarantee.eq {φ : ∀ N : Type, BargainingGame N → N → ℝ}
    (h : HasRelativeGuarantee φ 1) {M N : Type} [Finite N] [Nonempty M] {G : BargainingGame N}
    (hG : G.IsComprehensive) (hd : G.disagreement = 0) (f : M ↪ N) (i j : M) :
    φ N G (f j) * φ M (G.among f) i = φ N G (f i) * φ M (G.among f) j := by
  have h₁ := h hG hd f i j
  have h₂ := h hG hd f j i
  linarith

end

private theorem ext_of_eq {N : Type} {G H : BargainingGame N} (ha : G.alternatives = H.alternatives)
    (hd : G.disagreement = H.disagreement) : G = H := by
  cases G
  cases H
  simp_all

/-- If the solution gives everybody the same, then it is the egalitarian solution. -/
private theorem eq_egalitarian {N : Type} [Nonempty N] {G : BargainingGame N} {x : N → ℝ}
    (hd : G.disagreement = 0) (hx : x ∈ G.alternatives) (hw : G.IsWeaklyEfficient x)
    (hsame : ∀ i j, x i = x j) : x = G.proportional 1 := by
  have i₀ : N := Classical.arbitrary N
  have hp : ∀ i : N, 0 < (1 : N → ℝ) i := fun _ => one_pos
  have hE (i : N) : G.proportional 1 i = G.maxGain 1 := by simp [proportional_apply, hd]
  have h₁ : x i₀ ≤ G.maxGain 1 := by
    refine (G.maxGain_isGreatest hp).2 ?_
    change G.disagreement + x i₀ • (1 : N → ℝ) ∈ G.alternatives
    convert hx using 1
    funext i
    simp [hd, hsame i i₀]
  have h₂ : G.maxGain 1 ≤ x i₀ := by
    by_contra! hlt
    exact hw _ (G.proportional_mem hp) fun i => (hsame i i₀).trans_lt (hlt.trans_eq (hE i).symm)
  exact funext fun i => (hsame i i₀).trans ((le_antisymm h₁ h₂).trans (hE i).symm)

/-- If all players of a larger game get the same positive payoff, then the first players get the
same without the others. -/
private theorem HasRelativeGuarantee.same {φ : ∀ N : Type, BargainingGame N → N → ℝ}
    (h : HasRelativeGuarantee φ 1) {M N : Type} [Finite N] [Nonempty M] {T : BargainingGame N}
    (hT : T.IsComprehensive) (hd : T.disagreement = 0) (f : M ↪ N) {c : ℝ} (hc : 0 < c)
    (hφ : ∀ k, φ N T k = c) (i j : M) : φ M (T.among f) i = φ M (T.among f) j := by
  have := h.eq hT hd f i j
  rw [hφ, hφ] at this
  exact mul_left_cancel₀ hc.ne' this

section Copies

variable {M : Type} [DecidableEq M]

/-- The players of the larger game are the vectors with entries in `ZMod 3`. The first players are
the unit vectors. For each vector `q`, the players `q + e i` have the alternatives of `G`. -/
private def copies [Finite M] (G : BargainingGame M) [Nonempty M] (hG : G.IsComprehensive)
    (hd : G.disagreement = 0) : BargainingGame (M → ZMod 3) where
  alternatives := {x | ∀ q : M → ZMod 3, (fun i => x (q + Pi.single i 1)) ∈ G.alternatives}
  disagreement := 0
  isCompact := by
    have i₀ : M := Classical.arbitrary M
    have hcl : IsClosed {x : (M → ZMod 3) → ℝ |
        ∀ q : M → ZMod 3, (fun i => x (q + Pi.single i 1)) ∈ G.alternatives} := by
      simp only [ofPred_forall]
      exact isClosed_iInter fun q => G.isCompact.isClosed.preimage (by fun_prop)
    refine (isCompact_univ_pi fun _ => isCompact_Icc (a := 0) (b := G.utopia i₀)).of_isClosed_subset
      hcl fun x hx q _ => ?_
    have h := hx (q - Pi.single i₀ 1)
    have h₀ := (hG _ h).1 i₀
    have h₁ := le_utopia h i₀
    simp only [hd, sub_add_cancel] at h₀ h₁
    exact ⟨h₀, h₁⟩
  convex := fun x hx y hy s t hs ht hst q => G.convex (hx q) (hy q) hs ht hst
  disagreement_mem q := by
    have := G.disagreement_mem
    rwa [hd] at this
  exists_lt := by
    obtain ⟨x, hx, h⟩ := G.exists_lt
    rw [hd] at h
    obtain ⟨j, hj⟩ := Finite.exists_min x
    exact ⟨fun _ => x j, fun q => (hG x hx).2 _ (hd ▸ fun _ => (h j).le) hj, fun _ => h j⟩

private theorem copies_isComprehensive [Finite M] [Nonempty M] {G : BargainingGame M}
    (hG : G.IsComprehensive) (hd : G.disagreement = 0) : (copies G hG hd).IsComprehensive := by
  intro x hx
  refine ⟨fun q => ?_, fun y hy hyx q => (hG _ (hx q)).2 _ (hd ▸ fun i => hy _) fun i => hyx _⟩
  have i₀ : M := Classical.arbitrary M
  have h := (hG _ (hx (q - Pi.single i₀ 1))).1 i₀
  simp only [hd, sub_add_cancel] at h
  exact h

/-- The unit vectors. -/
private def units : M ↪ (M → ZMod 3) :=
  ⟨fun i => Pi.single i 1, fun i j h => by
    by_contra hij
    have : (Pi.single i 1 : M → ZMod 3) i = (Pi.single j 1 : M → ZMod 3) i := congrFun h i
    rw [Pi.single_eq_same, Pi.single_eq_of_ne hij] at this
    exact absurd this (by decide)⟩

/-- A translation that is not zero moves at most one unit vector to a unit vector. -/
private theorem units_unique {q : M → ZMod 3} (hq : q ≠ 0) {i i' j j' : M}
    (h : q + Pi.single i 1 = Pi.single j 1) (h' : q + Pi.single i' 1 = Pi.single j' 1) :
    i = i' := by
  by_contra hne
  have hij : i ≠ j := by
    rintro rfl
    exact hq (add_eq_right.1 h)
  have h₁ := congrFun h i
  have h₂ := congrFun h' i
  rw [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hij] at h₁
  rw [Pi.add_apply, Pi.single_eq_of_ne hne, add_zero] at h₂
  rw [h₂] at h₁
  by_cases hj : i = j'
  · subst hj
    rw [Pi.single_eq_same] at h₁
    exact absurd h₁ (by decide)
  · rw [Pi.single_eq_of_ne hj] at h₁
    exact absurd h₁ (by decide)

/-- Without the new players, the old game remains. -/
private theorem copies_among [Finite M] [Nonempty M] {G : BargainingGame M} (hG : G.IsComprehensive)
    (hd : G.disagreement = 0) (hu : G.utopia = 1) : (copies G hG hd).among units = G := by
  refine ext_of_eq (Set.ext fun y => ⟨?_, fun hy => ?_⟩) hd.symm
  · rintro ⟨x, hx, rfl⟩
    have := hx 0
    simp only [zero_add] at this
    exact this
  · have hy₀ := (hG y hy).1
    rw [hd] at hy₀
    have hy₁ (i : M) : y i ≤ 1 := (le_utopia hy i).trans_eq (congrFun hu i)
    refine ⟨Function.extend units y 0, fun q => ?_,
      funext fun i => units.injective.extend_apply _ _ i⟩
    by_cases hq : q = 0
    · subst hq
      convert hy using 1
      funext i
      rw [zero_add]
      exact units.injective.extend_apply _ _ i
    · have hzero (i : M) (hi : ¬∃ j, units j = q + Pi.single i 1) :
          Function.extend units y 0 (q + Pi.single i 1) = 0 :=
        Function.extend_apply' _ _ _ hi
      by_cases hex : ∃ i, ∃ j, units j = q + Pi.single i 1
      · obtain ⟨i, j, hij⟩ := hex
        obtain ⟨z, hz, hzi⟩ := G.exists_eq_utopia i
        have hz₀ := (hG z hz).1
        rw [hd] at hz₀
        rw [hu, Pi.one_apply] at hzi
        have hval : Function.extend units y 0 (q + Pi.single i 1) = y j := by
          rw [← hij]
          exact units.injective.extend_apply _ _ j
        refine (hG z hz).2 _ (hd ▸ fun k => ?_) fun k => ?_ <;> by_cases hk : k = i
        · subst hk
          exact (hy₀ j).trans_eq hval.symm
        · refine (hzero k ?_).ge
          rintro ⟨j', hj'⟩
          exact hk (units_unique hq hj'.symm hij.symm)
        · subst hk
          exact (hval.trans_le (hy₁ j)).trans_eq hzi.symm
        · refine (hzero k ?_).trans_le (hz₀ k)
          rintro ⟨j', hj'⟩
          exact hk (units_unique hq hj'.symm hij.symm)
      · push Not at hex
        have := G.disagreement_mem
        rw [hd] at this
        convert this using 1
        funext i
        exact hzero i fun ⟨j, hj⟩ => hex i j hj

private theorem copies_translate [Finite M] [Nonempty M] {G : BargainingGame M}
    (hG : G.IsComprehensive) (hd : G.disagreement = 0) (p : M → ZMod 3) :
    (copies G hG hd).among (Equiv.addRight p).toEmbedding = copies G hG hd := by
  refine ext_of_eq (Set.ext fun y => ⟨?_, fun hy => ?_⟩) rfl
  · rintro ⟨x, hx, rfl⟩ q
    have := hx (q + p)
    simpa only [Equiv.toEmbedding_apply, Equiv.coe_addRight, add_right_comm] using this
  · refine ⟨fun q => y (q - p), fun q => ?_, funext fun q => ?_⟩
    · have := hy (q - p)
      simpa only [sub_add_eq_add_sub] using this
    · simp

end Copies

@[expose] public section

/-- **The Kalai–Smorodinsky solution treats losses equally, and it is the only such solution.** Let
a family of solutions be weakly efficient, and let it not depend on the names and the units. If all
of the first players always lose the same percentage when new players arrive, then the solution is
the Kalai–Smorodinsky solution, for any number of players.

Reference: Thomson, *Cooperative models of bargaining*, in: Handbook of Game Theory 2 (1994),
Theorem 25, after Chun and Thomson (1989). -/
theorem eq_kalaiSmorodinsky_iff {φ : ∀ N : Type, BargainingGame N → N → ℝ} :
    (IsStandardFamily φ ∧ IsScaleInvariantFamily φ ∧ HasRelativeGuarantee φ 1) ↔
      IsStandardFamily φ ∧ ∀ (N : Type) [Finite N] [Nonempty N] (G : BargainingGame N),
        G.IsComprehensive → G.disagreement = 0 → φ N G = G.kalaiSmorodinsky := by
  constructor
  · rintro ⟨hφ, hscale, hrel⟩
    refine ⟨hφ, fun M _ _ G hG hd => ?_⟩
    classical
    have hpos (i : M) : 0 < G.utopia i := by
      have := G.disagreement_lt_utopia i
      rwa [hd] at this
    have ha (i : M) : 0 < (G.utopia i)⁻¹ := inv_pos.2 (hpos i)
    set H := G.rescale (fun i => (G.utopia i)⁻¹) 0 ha with hHdef
    have hH : H.IsComprehensive := hG.rescale _ _ ha
    have hdH : H.disagreement = 0 := by
      funext i
      simp [hHdef, rescale, hd]
    have hu : H.utopia = 1 := (utopia_rescale G _ _ ha).trans
      (funext fun i => by simp [(hpos i).ne'])
    -- The solution of the normalized game is enough.
    suffices h : φ M H = H.kalaiSmorodinsky by
      rw [hHdef, hscale hG hd, kalaiSmorodinsky_rescale, add_zero] at h
      exact funext fun i => mul_left_cancel₀ (ha i).ne' (congrFun h i)
    set T := copies H hH hdH
    have hT : T.IsComprehensive := copies_isComprehensive hH hdH
    have hsame (q : M → ZMod 3) : φ _ T q = φ _ T 0 := by
      have h := hφ.anonymous hT rfl (Equiv.addRight q) 0
      rw [copies_translate] at h
      simpa using h.symm
    have hc : 0 < φ _ T 0 := by
      by_contra! hle
      obtain ⟨z, hz, hlt⟩ := T.exists_lt
      exact hφ.weaklyEfficient hT rfl z hz fun q => ((hsame q).trans_le hle).trans_lt (hlt q)
    have hsameH := hrel.same hT rfl units hc hsame
    rw [copies_among hH hdH hu] at hsameH
    rw [eq_egalitarian hdH (hφ.mem hH hdH) (hφ.weaklyEfficient hH hdH) hsameH,
      kalaiSmorodinsky_eq_proportional, hu, hdH, sub_zero]
  · rintro ⟨hφ, h⟩
    refine ⟨hφ, fun {N _ _ G} hG hd a ha => ?_, fun {M N _ _ G} hG hd f i j => ?_⟩
    · rw [h N G hG hd, h N _ (hG.rescale a 0 ha) (by simp [rescale, hd]),
        kalaiSmorodinsky_rescale, add_zero]
    · have : Nonempty N := ‹Nonempty M›.map f
      have : Finite M := Finite.of_injective f f.injective
      have hd' : (G.among f).disagreement = 0 := funext fun k => congrFun hd (f k)
      rw [h N G hG hd, h M _ (hG.among f) hd']
      exact hasRelativeGuarantee_kalaiSmorodinsky hG hd f i j

/-- **The egalitarian solution treats losses equally, and it is the only such solution** that is
weakly efficient, does not depend on the names, and is independent of irrelevant alternatives.

Reference: Thomson, *Cooperative models of bargaining*, in: Handbook of Game Theory 2 (1994),
Theorem 25, after Chun and Thomson (1989). -/
theorem eq_egalitarian_iff {φ : ∀ N : Type, BargainingGame N → N → ℝ} :
    (IsStandardFamily φ ∧ IsIndependentFamily φ ∧ HasRelativeGuarantee φ 1) ↔
      IsStandardFamily φ ∧ ∀ (N : Type) [Finite N] [Nonempty N] (G : BargainingGame N),
        G.IsComprehensive → G.disagreement = 0 → φ N G = G.proportional 1 := by
  constructor
  · rintro ⟨hφ, hind, hrel⟩
    refine ⟨hφ, fun M _ _ G hG hd => ?_⟩
    classical
    have := Fintype.ofFinite M
    have hp : ∀ i : M, 0 < (1 : M → ℝ) i := fun _ => one_pos
    set c := G.maxGain 1
    have hc : 0 < c := maxGain_pos hG hp
    have hcG : (fun _ => c) ∈ G.alternatives := by
      convert G.proportional_mem hp using 1
      funext i
      simp [proportional_apply, hd, c]
    -- Take so many players that every agreement of the first ones has a small sum.
    obtain ⟨k, hk⟩ := exists_nat_ge ((∑ i, G.utopia i) / c)
    rw [div_le_iff₀ hc] at hk
    let N := M ⊕ Fin k
    set n : ℝ := (Fintype.card N : ℝ) with hn
    have hn₀ : 0 < n := Nat.cast_pos.2 Fintype.card_pos
    have hnc : ∑ i, G.utopia i ≤ n * c := by
      refine hk.trans (mul_le_mul_of_nonneg_right ?_ hc.le)
      rw [hn]
      exact_mod_cast (by simp [N] : k ≤ Fintype.card N)
    have hcmem : (fun _ => c) ∈ {x : N → ℝ | 0 ≤ x ∧ ∑ i, x i ≤ n * c} :=
      ⟨fun _ => hc.le, by simp [hn]⟩
    have hbox : IsCompact {x : N → ℝ | 0 ≤ x ∧ ∑ i, x i ≤ n * c} := by
      refine (isCompact_Icc (a := (0 : N → ℝ)) (b := fun _ => n * c)).of_isClosed_subset
        (isClosed_Ici.inter (isClosed_le (f := fun x : N → ℝ => ∑ i, x i)
          (g := fun _ => n * c) (by fun_prop) (by fun_prop))) ?_
      exact fun x hx => ⟨hx.1, fun i =>
        (Finset.single_le_sum (fun j _ => hx.1 j) (Finset.mem_univ i)).trans hx.2⟩
    have hconv : Convex ℝ {x : N → ℝ | 0 ≤ x ∧ ∑ i, x i ≤ n * c} := by
      rintro x ⟨hx, hx'⟩ y ⟨hy, hy'⟩ s t hs ht hst
      refine ⟨fun i => add_nonneg (mul_nonneg hs (hx i)) (mul_nonneg ht (hy i)), ?_⟩
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
      calc _ ≤ s * (n * c) + t * (n * c) := by gcongr
        _ = n * c := by rw [← add_mul, hst, one_mul]
    let H : BargainingGame N := ⟨_, 0, hbox, hconv, ⟨le_rfl, by simpa using by positivity⟩,
      _, hcmem, fun _ => hc⟩
    have hH : H.IsComprehensive := fun x hx => ⟨hx.1, fun y hy hyx =>
      ⟨hy, (Finset.sum_le_sum fun i _ => hyx i).trans hx.2⟩⟩
    have hsum (x : N → ℝ) (e : Equiv.Perm N) : ∑ i, x (e i) = ∑ i, x i := Equiv.sum_comp e x
    have hperm (e : Equiv.Perm N) : H.among e.toEmbedding = H := by
      refine ext_of_eq (Set.ext fun y => ⟨?_, fun hy => ?_⟩) rfl
      · rintro ⟨x, hx, rfl⟩
        exact ⟨fun i => hx.1 (e i), (hsum x e).trans_le hx.2⟩
      · exact ⟨fun i => y (e.symm i), ⟨fun i => hy.1 (e.symm i), (hsum y e.symm).trans_le hy.2⟩,
          funext fun i => congrArg y (e.symm_apply_apply i)⟩
    have hsame (i j : N) : φ N H i = φ N H j := by
      have h := hφ.anonymous hH rfl (Equiv.swap i j) i
      rwa [hperm, Equiv.swap_apply_left] at h
    have hφH : φ N H = fun _ => c := by
      have hmem := hφ.mem hH rfl
      have i₀ : N := Classical.arbitrary N
      have hle : φ N H i₀ ≤ c := by
        have := hmem.2
        rw [Finset.sum_congr rfl fun i _ => hsame i i₀] at this
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
        exact le_of_mul_le_mul_left this hn₀
      have hge : c ≤ φ N H i₀ := by
        by_contra! hlt
        exact hφ.weaklyEfficient hH rfl _ hcmem fun i => (hsame i i₀).trans_lt hlt
      exact funext fun i => (hsame i i₀).trans (le_antisymm hle hge)
    -- Now ask that the first players can only agree as in `G`.
    let f : M ↪ N := Function.Embedding.inl
    let T : BargainingGame N :=
      { alternatives := H.alternatives ∩ (fun x i => x (f i)) ⁻¹' G.alternatives
        disagreement := 0
        isCompact := hbox.inter_right (G.isCompact.isClosed.preimage (by fun_prop))
        convex := by
          rintro x ⟨hx, hx'⟩ y ⟨hy, hy'⟩ s t hs ht hst
          exact ⟨hconv hx hy hs ht hst, G.convex hx' hy' hs ht hst⟩
        disagreement_mem := ⟨H.disagreement_mem, by
          have := G.disagreement_mem
          rwa [hd] at this⟩
        exists_lt := ⟨_, ⟨hcmem, hcG⟩, fun _ => hc⟩ }
    have hT : T.IsComprehensive := fun x hx => ⟨hx.1.1, fun y hy hyx => ⟨(hH x hx.1).2 y hy hyx,
      (hG _ hx.2).2 _ (hd ▸ fun i => hy (f i)) fun i => hyx (f i)⟩⟩
    have hTG : T.among f = G := by
      refine ext_of_eq (Set.ext fun y => ⟨?_, fun hy => ?_⟩) hd.symm
      · rintro ⟨x, hx, rfl⟩
        exact hx.2
      · have hy₀ := (hG y hy).1
        rw [hd] at hy₀
        refine ⟨Sum.elim y 0, ⟨⟨?_, ?_⟩, hy⟩, rfl⟩
        · rintro (i | i)
          exacts [hy₀ i, le_rfl]
        · rw [Fintype.sum_sum_type]
          simp only [Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, Finset.sum_const_zero, add_zero]
          exact (Finset.sum_le_sum fun i _ => le_utopia hy i).trans hnc
    have hφT : φ N T = fun _ => c :=
      (hind hT hH rfl rfl inter_subset_left (hφH ▸ ⟨hcmem, hcG⟩)).trans hφH
    have hsameG := hrel.same hT rfl f hc (congrFun hφT)
    rw [hTG] at hsameG
    exact eq_egalitarian hd (hφ.mem hG hd) (hφ.weaklyEfficient hG hd) hsameG
  · rintro ⟨hφ, h⟩
    refine ⟨hφ, fun {N _ _ G H} hG hH hd hd' hsub hmem => ?_, fun {M N _ _ G} hG hd f i j => ?_⟩
    · rw [h N H hH hd'] at hmem ⊢
      rw [h N G hG hd]
      have hw := isWeaklyEfficient_proportional hH (p := 1) fun _ => one_pos
      refine (eq_egalitarian hd hmem (fun y hy => hw y (hsub hy)) fun i j => ?_).symm
      simp [proportional_apply, hd']
    · have : Nonempty N := ‹Nonempty M›.map f
      have : Finite M := Finite.of_injective f f.injective
      have hd' : (G.among f).disagreement = 0 := funext fun k => congrFun hd (f k)
      rw [h N G hG hd, h M _ (hG.among f) hd']
      exact hasRelativeGuarantee_egalitarian hG hd f i j

end

end BargainingGame

end GameTheoryLib
