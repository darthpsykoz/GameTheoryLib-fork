module

public import GameTheoryLib.Coalitional.Bargaining.Proportional

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Bargaining when new players arrive

Some players divide a gain. Then new players arrive who also have a claim, but the alternatives of
the first players do not get better. Does one of the first players gain from this? At the
Kalai–Smorodinsky solution and at the proportional solutions, the answer is no.

This property almost determines the two solutions. For two players, the Kalai–Smorodinsky solution
is the only one that is weakly efficient, does not depend on names and units, and has the property.
The egalitarian solution is characterized in a similar way, with independence of irrelevant
alternatives in the place of independence of the units.
-/

open Set

namespace GameTheoryLib

namespace BargainingGame

variable {L M N : Type*}

@[expose] public section

/-- The game among some of the players. Player `i` of the new game is the player `f i` of the old
one, and the others do not matter. If the players can give up a part of their gains, then this is
the game in which all others leave with their disagreement payoffs, see `mem_among_iff`.

Reference: Thomson, *Cooperative models of bargaining*, in: Handbook of Game Theory 2 (1994),
Section 6.2, where the set of alternatives is called `T_P`. -/
def among (G : BargainingGame N) (f : M ↪ N) : BargainingGame M where
  alternatives := (fun x i => x (f i)) '' G.alternatives
  disagreement i := G.disagreement (f i)
  isCompact := G.isCompact.image (by fun_prop)
  convex := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ s t hs ht hst
    exact ⟨_, G.convex hx hy hs ht hst, rfl⟩
  disagreement_mem := ⟨_, G.disagreement_mem, rfl⟩
  exists_lt := by
    obtain ⟨x, hx, h⟩ := G.exists_lt
    exact ⟨_, ⟨x, hx, rfl⟩, fun i => h (f i)⟩

variable {G : BargainingGame N}

/-- If the players can give up a part of their gains, then the alternatives among some players are
those in which all others get their disagreement payoffs. -/
theorem mem_among_iff (hG : G.IsComprehensive) (f : M ↪ N) {y : M → ℝ} :
    y ∈ (G.among f).alternatives ↔ Function.extend f y G.disagreement ∈ G.alternatives := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    have key (k : N) : Function.extend f (fun i => x (f i)) G.disagreement k = x k ∨
        Function.extend f (fun i => x (f i)) G.disagreement k = G.disagreement k := by
      by_cases hk : ∃ i, f i = k
      · obtain ⟨i, rfl⟩ := hk
        exact .inl (f.injective.extend_apply _ _ i)
      · exact .inr (Function.extend_apply' _ _ _ hk)
    have hd := (hG x hx).1
    refine (hG x hx).2 _ (fun k => ?_) fun k => ?_
    · rcases key k with h | h
      exacts [(hd k).trans_eq h.symm, h.ge]
    · rcases key k with h | h
      exacts [h.le, h.trans_le (hd k)]
  · exact fun h => ⟨_, h, funext fun i => f.injective.extend_apply _ _ i⟩

/-- Also among some of the players, everybody can give up a part of the gains. -/
theorem IsComprehensive.among (hG : G.IsComprehensive) (f : M ↪ N) :
    (G.among f).IsComprehensive := by
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨fun i => (hG x hx).1 (f i), fun y hy hyx => (mem_among_iff hG f).2 ?_⟩
  have h := (mem_among_iff hG f).1 (mem_image_of_mem (fun x i => x (f i)) hx)
  refine (hG _ h).2 _ (fun k => ?_) fun k => ?_ <;> by_cases hk : ∃ i, f i = k
  · obtain ⟨i, rfl⟩ := hk
    exact (hy i).trans_eq (f.injective.extend_apply _ _ i).symm
  · exact (Function.extend_apply' _ _ _ hk).ge
  · obtain ⟨i, rfl⟩ := hk
    rw [f.injective.extend_apply, f.injective.extend_apply]
    exact hyx i
  · rw [Function.extend_apply' _ _ _ hk, Function.extend_apply' _ _ _ hk]

private theorem ext_iff' {G H : BargainingGame N} (ha : G.alternatives = H.alternatives)
    (hd : G.disagreement = H.disagreement) : G = H := by
  cases G
  cases H
  simp_all

/-- Two steps in which players leave are one step. -/
theorem among_among (G : BargainingGame N) (f : M ↪ N) (g : L ↪ M) :
    (G.among f).among g = G.among (g.trans f) :=
  ext_iff' (image_image _ _ _) rfl

/-- If nobody leaves, then nothing changes. -/
theorem among_refl (G : BargainingGame N) : G.among (Function.Embedding.refl N) = G :=
  ext_iff' (image_id _) rfl

/-- The best payoff of a player does not change if others leave. -/
theorem utopia_among (G : BargainingGame N) (f : M ↪ N) (i : M) :
    (G.among f).utopia i = G.utopia (f i) := by
  refine BargainingGame.utopia_eq ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact le_utopia hx _
  · obtain ⟨x, hx, h⟩ := G.exists_eq_utopia (f i)
    exact ⟨_, mem_image_of_mem _ hx, h⟩

/-- **Population monotonicity.** When new players arrive, nobody gains at the Kalai–Smorodinsky
solution.

Reference: Thomson, *Cooperative models of bargaining*, in: Handbook of Game Theory 2 (1994),
Section 6.2, the first part of Theorem 19. -/
theorem kalaiSmorodinsky_le_among [Nonempty M] (G : BargainingGame N) (f : M ↪ N) (i : M) :
    G.kalaiSmorodinsky (f i) ≤ (G.among f).kalaiSmorodinsky i := by
  have : Nonempty N := ‹Nonempty M›.map f
  have hshare (t : ℝ) (j : M) :
      (G.among f).shareOfUtopia t j = G.shareOfUtopia t (f j) := by
    rw [shareOfUtopia_apply, shareOfUtopia_apply, utopia_among]
    rfl
  have hle : G.maxShare ≤ (G.among f).maxShare :=
    (G.among f).maxShare_isGreatest.2 ⟨_, G.kalaiSmorodinsky_mem, funext fun j => (hshare _ j).symm⟩
  rw [kalaiSmorodinsky, kalaiSmorodinsky, hshare, shareOfUtopia_apply, shareOfUtopia_apply]
  have := (sub_pos.2 (G.disagreement_lt_utopia (f i))).le
  gcongr

/-- **Population monotonicity.** When new players arrive, nobody gains at a proportional solution.

Reference: Thomson, *Cooperative models of bargaining*, in: Handbook of Game Theory 2 (1994),
Section 6.3, the first part of Theorem 20 for equal gains. -/
theorem proportional_le_among [Nonempty M] (G : BargainingGame N) (f : M ↪ N) {p : N → ℝ}
    (hp : ∀ i, 0 < p i) (i : M) :
    G.proportional p (f i) ≤ (G.among f).proportional (fun j => p (f j)) i := by
  have : Nonempty N := ‹Nonempty M›.map f
  have hle : G.maxGain p ≤ (G.among f).maxGain fun j => p (f j) :=
    ((G.among f).maxGain_isGreatest fun j => hp (f j)).2 ⟨_, G.proportional_mem hp, rfl⟩
  rw [proportional_apply, proportional_apply]
  change _ ≤ G.disagreement (f i) + _
  have := (hp (f i)).le
  gcongr

/-- The Kalai–Smorodinsky solution is the proportional solution for the largest possible gains. -/
theorem kalaiSmorodinsky_eq_proportional [Nonempty N] (G : BargainingGame N) :
    G.kalaiSmorodinsky = G.proportional (G.utopia - G.disagreement) := by
  rw [kalaiSmorodinsky, proportional, shareOfUtopia,
    maxGain_eq (p := G.utopia - G.disagreement)
      (fun i => sub_pos.2 (G.disagreement_lt_utopia i)) G.maxShare_isGreatest.1
      fun s hs => G.maxShare_isGreatest.2 hs]

/-- No agreement is better for everybody than the Kalai–Smorodinsky solution. -/
theorem isWeaklyEfficient_kalaiSmorodinsky [Nonempty N] [Finite N] (hG : G.IsComprehensive) :
    G.IsWeaklyEfficient G.kalaiSmorodinsky := by
  rw [kalaiSmorodinsky_eq_proportional]
  exact isWeaklyEfficient_proportional hG fun i => sub_pos.2 (G.disagreement_lt_utopia i)

/-- The solution concept `φ` always chooses an agreement that cannot be improved for everybody. The
players can give up a part of their gains.

Reference: Thomson, *Cooperative models of bargaining*, in: Handbook of Game Theory 2 (1994),
Section 2.3, Weak Pareto-optimality. -/
def SelectsWeaklyEfficient (φ : BargainingGame N → N → ℝ) : Prop :=
  ∀ G : BargainingGame N, G.IsComprehensive → φ G ∈ G.alternatives ∧ G.IsWeaklyEfficient (φ G)

/-- The solution concept `φ` does not depend on the names of the players.

Reference: Thomson, *Cooperative models of bargaining*, in: Handbook of Game Theory 2 (1994),
Section 6, Anonymity, here for a fixed set of players. -/
def IsAnonymousSolution (φ : BargainingGame N → N → ℝ) : Prop :=
  ∀ G : BargainingGame N, G.IsComprehensive → ∀ (π : Equiv.Perm N) (i : N),
    φ (G.among π.toEmbedding) i = φ G (π i)

theorem selectsWeaklyEfficient_kalaiSmorodinsky [Nonempty N] [Finite N] :
    SelectsWeaklyEfficient (kalaiSmorodinsky (N := N)) :=
  fun G hG => ⟨G.kalaiSmorodinsky_mem, isWeaklyEfficient_kalaiSmorodinsky hG⟩

theorem isAnonymousSolution_kalaiSmorodinsky [Nonempty N] :
    IsAnonymousSolution (kalaiSmorodinsky (N := N)) := by
  intro G _ π i
  refine le_antisymm ?_ (G.kalaiSmorodinsky_le_among π.toEmbedding i)
  have h := (G.among π.toEmbedding).kalaiSmorodinsky_le_among π.symm.toEmbedding (π i)
  rw [among_among, show π.symm.toEmbedding.trans π.toEmbedding = Function.Embedding.refl N by
    ext; simp, among_refl] at h
  simpa using h

end

section Characterization

/-- Three players such that any two neighbors on a circle have the alternatives of `G`. -/
private def circle (G : BargainingGame (Fin 2)) (hG : G.IsComprehensive) (hd : G.disagreement = 0) :
    BargainingGame (Fin 3) where
  alternatives := {x | ∀ i : Fin 3, ![x i, x (i + 1)] ∈ G.alternatives}
  disagreement := 0
  isCompact := by
    have hcl : IsClosed {x : Fin 3 → ℝ | ∀ i : Fin 3, ![x i, x (i + 1)] ∈ G.alternatives} := by
      simp only [ofPred_forall]
      refine isClosed_iInter fun i => G.isCompact.isClosed.preimage (continuous_pi fun j => ?_)
      fin_cases j
      exacts [continuous_apply i, continuous_apply (i + 1)]
    refine (isCompact_univ_pi fun _ => isCompact_Icc (a := 0) (b := G.utopia 0)).of_isClosed_subset
      hcl fun x hx i _ => ⟨?_, le_utopia (hx i) 0⟩
    have := (hG _ (hx i)).1 0
    rwa [hd] at this
  convex := by
    intro x hx y hy s t hs ht hst i
    convert G.convex (hx i) (hy i) hs ht hst using 1
    ext j
    fin_cases j <;> simp
  disagreement_mem i := by
    have := G.disagreement_mem
    rw [hd] at this
    convert this using 1
    ext j
    fin_cases j <;> simp
  exists_lt := by
    obtain ⟨x, hx, h⟩ := G.exists_lt
    rw [hd] at h
    refine ⟨fun _ => min (x 0) (x 1), fun i => (hG x hx).2 _ ?_ ?_, fun _ => lt_min (h 0) (h 1)⟩
    · rw [hd]
      intro j
      fin_cases j <;> exact (lt_min (h 0) (h 1)).le
    · intro j
      fin_cases j
      exacts [min_le_left _ _, min_le_right _ _]

@[expose] public section

/-- **The Kalai–Smorodinsky solution and new players.** A solution concept for two players depends
neither on the units nor on the origins of the utilities. A solution concept for three players is
weakly efficient and does not depend on the names. If nobody gains when the third player arrives,
then the first concept is the Kalai–Smorodinsky solution.

Reference: Thomson, *Cooperative models of bargaining*, in: Handbook of Game Theory 2 (1994),
Theorem 19, the part of the proof for two players, after Thomson (1983). -/
theorem eq_kalaiSmorodinsky_of_le_among {φ : BargainingGame (Fin 2) → Fin 2 → ℝ}
    {ψ : BargainingGame (Fin 3) → Fin 3 → ℝ}
    (hmem : ∀ G : BargainingGame (Fin 2), G.IsComprehensive → φ G ∈ G.alternatives)
    (hscale : ∀ (G : BargainingGame (Fin 2)) (a b : Fin 2 → ℝ) (ha : ∀ i, 0 < a i),
      G.IsComprehensive → φ (G.rescale a b ha) = a * φ G + b)
    (hψ : SelectsWeaklyEfficient ψ) (hanon : IsAnonymousSolution ψ)
    (hmono : ∀ G : BargainingGame (Fin 3), G.IsComprehensive →
      ∀ i : Fin 2, ψ G i.castSucc ≤ φ (G.among Fin.castSuccEmb) i)
    {G : BargainingGame (Fin 2)} (hG : G.IsComprehensive) : φ G = G.kalaiSmorodinsky := by
  have hgain (i : Fin 2) := sub_pos.2 (G.disagreement_lt_utopia i)
  set a : Fin 2 → ℝ := fun i => (G.utopia i - G.disagreement i)⁻¹
  set b : Fin 2 → ℝ := fun i => -(G.disagreement i / (G.utopia i - G.disagreement i))
  have ha (i : Fin 2) : 0 < a i := inv_pos.2 (hgain i)
  have hval (y : Fin 2 → ℝ) (i : Fin 2) :
      (a * y + b) i = (y i - G.disagreement i) / (G.utopia i - G.disagreement i) := by
    simp only [a, b, Pi.add_apply, Pi.mul_apply]
    ring
  set H := G.rescale a b ha with hHdef
  have hH : H.IsComprehensive := hG.rescale a b ha
  have hd : H.disagreement = 0 := funext fun i => (hval _ i).trans (by simp)
  have hu : H.utopia = 1 := (utopia_rescale G a b ha).trans
    (funext fun i => (hval _ i).trans (div_self (hgain i).ne'))
  have hks : H.kalaiSmorodinsky = fun _ => H.maxShare := funext fun i => by
    rw [kalaiSmorodinsky, shareOfUtopia_apply, hd, hu]
    simp
  -- The solution of the normalized game is enough.
  suffices h : φ H = H.kalaiSmorodinsky by
    rw [hHdef, hscale G a b ha hG, kalaiSmorodinsky_rescale] at h
    funext i
    exact mul_left_cancel₀ (ha i).ne' (add_right_cancel (congrFun h i))
  set T := circle H hH hd
  have hT : T.IsComprehensive := by
    intro x hx
    refine ⟨fun i => ?_, fun y hy hyx i => (hH _ (hx i)).2 _ ?_ ?_⟩
    · have := (hH _ (hx i)).1 0
      rwa [hd] at this
    · rw [hd]
      intro j
      fin_cases j
      exacts [hy i, hy (i + 1)]
    · intro j
      fin_cases j
      exacts [hyx i, hyx (i + 1)]
  have hswap (x : ℝ) (i : Fin 2) (hx : 0 ≤ x) (hx1 : x ≤ 1) :
      ![x * ![1, 0] i, x * ![0, 1] i] ∈ H.alternatives := by
    obtain ⟨z, hz, hzi⟩ := H.exists_eq_utopia i
    have hz0 := (hH z hz).1
    rw [hd] at hz0
    rw [hu, Pi.one_apply] at hzi
    refine (hH z hz).2 _ ?_ ?_
    · rw [hd]
      intro j
      fin_cases i <;> fin_cases j <;> simp [hx]
    · intro j
      have h0 := hz0 0
      have h1 := hz0 1
      simp only [Pi.zero_apply] at h0 h1
      fin_cases i <;> fin_cases j <;> simp at hzi ⊢ <;> linarith
  -- Without the third player, the normalized game remains.
  have hTH : T.among Fin.castSuccEmb = H := by
    refine ext_iff' (Set.ext fun y => ⟨?_, fun hy => ?_⟩) hd.symm
    · rintro ⟨x, hx, rfl⟩
      convert hx 0 using 1
      ext j
      fin_cases j <;> rfl
    · have hy0 := (hH y hy).1
      rw [hd] at hy0
      have hy1 (i : Fin 2) : y i ≤ 1 := (le_utopia hy i).trans_eq (by rw [hu]; rfl)
      refine ⟨![y 0, y 1, 0], fun i => ?_, by ext j; fin_cases j <;> rfl⟩
      fin_cases i
      · convert hy using 1
        ext j
        fin_cases j <;> rfl
      · simpa using hswap (y 1) 0 (hy0 1) (hy1 1)
      · simpa using hswap (y 0) 1 (hy0 0) (hy1 0)
  -- All three players get the same.
  have hrot : T.among (Equiv.addRight (1 : Fin 3)).toEmbedding = T := by
    refine ext_iff' (Set.ext fun y => ⟨?_, fun hy => ?_⟩) rfl
    · rintro ⟨x, hx, rfl⟩ i
      exact hx (i + 1)
    · refine ⟨fun i => y (i + 2), fun i => ?_, funext fun i => ?_⟩
      · have := hy (i + 2)
        rwa [add_right_comm] at this
      · change y (i + 1 + 2) = y i
        congr 1
        revert i
        decide
  obtain ⟨hψT, hψe⟩ := hψ T hT
  have hsame (i : Fin 3) : ψ T i = ψ T (i + 1) := by
    have h := hanon T hT (Equiv.addRight (1 : Fin 3)) i
    rwa [hrot] at h
  have hge : ∀ i : Fin 2, H.maxShare ≤ ψ T i.castSucc := by
    by_contra! h
    obtain ⟨i, hi⟩ := h
    refine hψe (fun _ => H.maxShare) (fun j => ?_) fun j => ?_
    · have h := H.kalaiSmorodinsky_mem
      rw [hks] at h
      convert h using 1
      ext k
      fin_cases k <;> rfl
    · have h0 := hsame 0
      have h1 := hsame 1
      simp only [Fin.isValue, zero_add, Fin.reduceAdd] at h0 h1
      fin_cases i <;> fin_cases j <;> simp at hi ⊢ <;> linarith
  refine isEfficient_kalaiSmorodinsky hH _ (hmem H hH) fun i => ?_
  rw [hks]
  exact (hge i).trans ((hmono T hT i).trans_eq (by rw [hTH]))

/-- Properties of a family of solution concepts, one for each number of players: an agreement that
cannot be improved for everybody, equal payoffs in symmetric games, independence of irrelevant
alternatives, and no gains when new players arrive. The disagreement point is zero, and the players
can give up a part of their gains.

Reference: Thomson, *Cooperative models of bargaining*, in: Handbook of Game Theory 2 (1994),
Theorem 20, without continuity. -/
structure SatisfiesEgalitarianAxioms (φ : ∀ n, BargainingGame (Fin n) → Fin n → ℝ) : Prop where
  mem {n : ℕ} (hn : 0 < n) {G : BargainingGame (Fin n)} (hG : G.IsComprehensive)
    (hd : G.disagreement = 0) : φ n G ∈ G.alternatives
  weaklyEfficient {n : ℕ} (hn : 0 < n) {G : BargainingGame (Fin n)} (hG : G.IsComprehensive)
    (hd : G.disagreement = 0) : G.IsWeaklyEfficient (φ n G)
  symmetric {n : ℕ} {G : BargainingGame (Fin n)} (hG : G.IsComprehensive)
    (hd : G.disagreement = 0) (hs : G.IsSymmetric) (i j : Fin n) : φ n G i = φ n G j
  independent {n : ℕ} {G H : BargainingGame (Fin n)} (hG : G.IsComprehensive)
    (hH : H.IsComprehensive) (hd : G.disagreement = 0) (hd' : H.disagreement = 0)
    (hsub : G.alternatives ⊆ H.alternatives) (hmem : φ n H ∈ G.alternatives) : φ n G = φ n H
  le_among {m n : ℕ} (hmn : m ≤ n) {G : BargainingGame (Fin n)} (hG : G.IsComprehensive)
    (hd : G.disagreement = 0) (i : Fin m) :
    φ n G (Fin.castLE hmn i) ≤ φ m (G.among (Fin.castLEEmb hmn)) i

/-- At the egalitarian solution, all players gain the same, and the gain is as large as possible.
This solution has all the properties. -/
theorem satisfiesEgalitarianAxioms_proportional :
    SatisfiesEgalitarianAxioms fun _ G => G.proportional 1 where
  mem hn G _ _ := by
    have : NeZero _ := ⟨hn.ne'⟩
    exact G.proportional_mem fun _ => one_pos
  weaklyEfficient hn G hG _ := by
    have : NeZero _ := ⟨hn.ne'⟩
    exact isWeaklyEfficient_proportional hG fun _ => one_pos
  symmetric _ hd _ i j := by simp [proportional_apply, hd]
  independent {n G H} _ _ hd hd' hsub hmem := by
    rcases n.eq_zero_or_pos with rfl | hn
    · exact Subsingleton.elim _ _
    have : NeZero n := ⟨hn.ne'⟩
    have hp : ∀ i : Fin n, 0 < (1 : Fin n → ℝ) i := fun _ => one_pos
    have h : G.maxGain 1 = H.maxGain 1 := by
      refine maxGain_eq hp ?_ fun s hs => (H.maxGain_isGreatest hp).2 (hsub ?_)
      · rwa [proportional, hd', ← hd] at hmem
      · rwa [hd', ← hd]
    simp only [proportional, hd, hd', h]
  le_among {m n} hmn G _ _ i := by
    have : Nonempty (Fin m) := ⟨i⟩
    exact G.proportional_le_among (Fin.castLEEmb hmn) (fun _ => one_pos) i

/-- **The egalitarian solution and new players.** A family of solution concepts with the four
properties gives everybody at least as much as the egalitarian solution. If the egalitarian solution
is efficient, then both are equal.

Reference: Thomson, *Cooperative models of bargaining*, in: Handbook of Game Theory 2 (1994),
Theorem 20 and its proof, after Thomson (1983). The chapter extends the equality to all games by
continuity. -/
theorem SatisfiesEgalitarianAxioms.proportional_le {φ : ∀ n, BargainingGame (Fin n) → Fin n → ℝ}
    (h : SatisfiesEgalitarianAxioms φ) {m : ℕ} (hm : 0 < m) {G : BargainingGame (Fin m)}
    (hG : G.IsComprehensive) (hd : G.disagreement = 0) :
    G.proportional 1 ≤ φ m G ∧ (G.IsEfficient (G.proportional 1) → φ m G = G.proportional 1) := by
  have : NeZero m := ⟨hm.ne'⟩
  have hp : ∀ i : Fin m, 0 < (1 : Fin m → ℝ) i := fun _ => one_pos
  suffices hle : G.proportional 1 ≤ φ m G from ⟨hle, fun he => he _ (h.mem hm hG hd) hle⟩
  set c := G.maxGain 1
  have hc : 0 < c := maxGain_pos hG hp
  have hcG : (fun _ => c) ∈ G.alternatives := by
    convert G.proportional_mem hp using 1
    funext i
    simp [proportional_apply, hd, c]
  -- Take so many players that every agreement of the first ones has a small sum.
  obtain ⟨k, hk⟩ := exists_nat_ge ((∑ i, G.utopia i) / c)
  rw [div_le_iff₀ hc] at hk
  set n := m + k
  have hn : 0 < n := by omega
  have hnc : ∑ i, G.utopia i ≤ n * c := by
    push_cast [n]
    have := mul_nonneg m.cast_nonneg hc.le
    linarith
  have hbox : IsCompact {x : Fin n → ℝ | 0 ≤ x ∧ ∑ i, x i ≤ n * c} := by
    refine (isCompact_Icc (a := (0 : Fin n → ℝ)) (b := fun _ => n * c)).of_isClosed_subset
      (isClosed_Ici.inter (isClosed_le (f := fun x : Fin n → ℝ => ∑ i, x i)
        (g := fun _ => n * c) (by fun_prop) (by fun_prop))) ?_
    exact fun x hx => ⟨hx.1, fun i =>
      (Finset.single_le_sum (fun j _ => hx.1 j) (Finset.mem_univ i)).trans hx.2⟩
  have hconv : Convex ℝ {x : Fin n → ℝ | 0 ≤ x ∧ ∑ i, x i ≤ n * c} := by
    rintro x ⟨hx, hx'⟩ y ⟨hy, hy'⟩ s t hs ht hst
    refine ⟨fun i => add_nonneg (mul_nonneg hs (hx i)) (mul_nonneg ht (hy i)), ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    calc _ ≤ s * (n * c) + t * (n * c) := by gcongr
      _ = n * c := by rw [← add_mul, hst, one_mul]
  have hcmem : (fun _ => c) ∈ {x : Fin n → ℝ | 0 ≤ x ∧ ∑ i, x i ≤ n * c} :=
    ⟨fun _ => hc.le, by simp⟩
  let H : BargainingGame (Fin n) := ⟨_, 0, hbox, hconv, ⟨le_rfl, by simpa using by positivity⟩,
    _, hcmem, fun _ => hc⟩
  have hH : H.IsComprehensive := fun x hx => ⟨hx.1, fun y hy hyx =>
    ⟨hy, (Finset.sum_le_sum fun i _ => hyx i).trans hx.2⟩⟩
  have hHs : H.IsSymmetric := ⟨fun _ _ => rfl, fun x hx π => ⟨fun i => hx.1 (π i), by
    rw [show ∑ i, (x ∘ π) i = ∑ i, x i from Equiv.sum_comp π x]
    exact hx.2⟩⟩
  have hφH : φ n H = fun _ => c := by
    have hmem := h.mem hn hH rfl
    have hsame := h.symmetric hH rfl hHs
    have i₀ : Fin n := ⟨0, hn⟩
    have hle : φ n H i₀ ≤ c := by
      have := hmem.2
      rw [Finset.sum_congr rfl fun i _ => hsame i i₀] at this
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
      exact le_of_mul_le_mul_left this (by exact_mod_cast hn)
    have hge : c ≤ φ n H i₀ := by
      by_contra! hlt
      exact h.weaklyEfficient hn hH rfl _ hcmem fun i => (hsame i i₀).trans_lt hlt
    exact funext fun i => (hsame i i₀).trans (le_antisymm hle hge)
  -- Now ask that the first players can only agree as in `G`.
  let f : Fin m ↪ Fin n := Fin.castLEEmb (by omega)
  let T : BargainingGame (Fin n) :=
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
    refine ext_iff' (Set.ext fun y => ⟨?_, fun hy => ?_⟩) hd.symm
    · rintro ⟨x, hx, rfl⟩
      exact hx.2
    · have hy0 := (hG y hy).1
      rw [hd] at hy0
      have hext (i : Fin m) : Function.extend f y 0 (f i) = y i := f.injective.extend_apply _ _ i
      refine ⟨Function.extend f y 0, ⟨⟨fun j => ?_, ?_⟩, ?_⟩, funext hext⟩
      · by_cases hj : ∃ i, f i = j
        · obtain ⟨i, rfl⟩ := hj
          exact (hy0 i).trans_eq (hext i).symm
        · exact (Function.extend_apply' _ _ _ hj).ge
      · rw [← Fintype.sum_of_injective f f.injective y (Function.extend f y 0) (fun j hj =>
          Function.extend_apply' _ _ _ hj) fun i => (hext i).symm]
        exact (Finset.sum_le_sum fun i _ => le_utopia hy i).trans hnc
      · rw [mem_preimage, funext hext]
        exact hy
  have hφT : φ n T = fun _ => c :=
    (h.independent hT hH rfl rfl inter_subset_left (hφH ▸ ⟨hcmem, hcG⟩)).trans hφH
  intro i
  have := h.le_among (by omega : m ≤ n) hT rfl i
  rw [hφT] at this
  refine le_trans (le_of_eq ?_) (this.trans_eq (by rw [← hTG]))
  simp [proportional_apply, hd, c]

end

end Characterization

end BargainingGame

end GameTheoryLib
