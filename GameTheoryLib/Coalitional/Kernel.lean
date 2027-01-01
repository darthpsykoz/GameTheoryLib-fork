module

public import GameTheoryLib.Coalitional.ThreePlayers
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

import GameTheoryLib.Coalitional.Kohlberg
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The kernel

The *surplus* of a player `k` against a player `l` is the most that `k` can hope to gain in a
coalition without `l`, if the other members of this coalition get what they have now. The *kernel*
contains the imputations with the following property: if `k` has a larger surplus against `l` than
`l` against `k`, then `l` already gets only the own worth. In the *prekernel*, both surpluses are
equal for all pairs of players.

* The kernel contains the nucleolus, and it is contained in the bargaining set
  (`nucleolusOn_subset_kernel`, `kernel_subset_bargainingSet`). So it is not empty if there are
  imputations.
* In the core, the kernel and the prekernel are equal (`mem_kernel_iff_of_mem_coreFor`). A point of
  the core is in the prekernel if and only if it is in the middle of all segments in the core along
  which one player pays another one (`mem_prekernel_top_iff_forall_segment`).
* The kernel is equal to the prekernel for the coalition of all players if the game is 0-monotonic
  (`IsZeroMonotonic.kernel_top_eq`).
* A player who is more useful than another one does not get less (`le_of_mem_kernel`). For the
  coalition of all players, no player gets more than the most that the player adds to a coalition
  (`exists_le_worth_insert_sub`).

Reference: Maschler, *The Bargaining Set, Kernel, and Nucleolus*, in: *Handbook of Game Theory* 1
(1992), ch. 18, §4.
-/

namespace GameTheoryLib.CoalitionalGame

public section

open Finset

variable {N : Type*} [Fintype N] [DecidableEq N]

/-- The **surplus** of player `k` against player `l` at `x`: the largest excess of a coalition with
`k` and without `l`.

Reference: Maschler, *The Bargaining Set, Kernel, and Nucleolus*, in: *Handbook of Game Theory* 1
(1992), ch. 18, Definition 4.2. -/
@[expose]
noncomputable def surplus (G : CoalitionalGame N ℝ) (x : N → ℝ) (k l : N) : ℝ :=
  ⨆ S : {S : Finset N // k ∈ S ∧ l ∉ S}, G.excess x S

/-- The **kernel** for a coalition structure: the imputations at which a player who gets more than
the own worth has at least the same surplus against each other member of the own coalition as this
member has against the player.

Reference: Maschler, *The Bargaining Set, Kernel, and Nucleolus*, in: *Handbook of Game Theory* 1
(1992), ch. 18, Definition 4.3. -/
@[expose]
def kernel (G : CoalitionalGame N ℝ) (P : Finpartition (univ : Finset N)) : Set (N → ℝ) :=
  {x ∈ G.imputationsFor P | ∀ B ∈ P.parts, ∀ k ∈ B, ∀ l ∈ B, k ≠ l →
    G.surplus x l k < G.surplus x k l → x l = G.worth {l}}

/-- The **prekernel** for a coalition structure: each coalition of the structure shares its worth,
and two members of the same coalition have the same surplus against each other.

Reference: Maschler, *The Bargaining Set, Kernel, and Nucleolus*, in: *Handbook of Game Theory* 1
(1992), ch. 18, Definition 4.3. -/
@[expose]
def prekernel (G : CoalitionalGame N ℝ) (P : Finpartition (univ : Finset N)) : Set (N → ℝ) :=
  {x | (∀ B ∈ P.parts, ∑ i ∈ B, x i = G.worth B) ∧
    ∀ B ∈ P.parts, ∀ k ∈ B, ∀ l ∈ B, k ≠ l → G.surplus x k l = G.surplus x l k}

variable {G : CoalitionalGame N ℝ} {P : Finpartition (univ : Finset N)} {x : N → ℝ} {k l : N}
  {S : Finset N}

omit [Fintype N] [DecidableEq N] in
theorem excess_le_surplus [Finite N] (hk : k ∈ S) (hl : l ∉ S) :
    G.excess x S ≤ G.surplus x k l := by
  have := Fintype.ofFinite N
  classical
  exact le_ciSup (f := fun S : {S : Finset N // k ∈ S ∧ l ∉ S} => G.excess x S)
    (Set.finite_range _).bddAbove ⟨S, hk, hl⟩

omit [Fintype N] [DecidableEq N] in
/-- There is a coalition that gives the surplus. -/
theorem exists_excess_eq_surplus [Finite N] (hkl : k ≠ l) :
    ∃ S, k ∈ S ∧ l ∉ S ∧ G.excess x S = G.surplus x k l := by
  have := Fintype.ofFinite N
  classical
  have : Nonempty {S : Finset N // k ∈ S ∧ l ∉ S} := ⟨⟨{k}, by simp, by simpa using hkl.symm⟩⟩
  obtain ⟨⟨S, hk, hl⟩, hS⟩ := exists_eq_ciSup_of_finite
    (f := fun S : {S : Finset N // k ∈ S ∧ l ∉ S} => G.excess x S)
  exact ⟨S, hk, hl, hS⟩

omit [Fintype N] [DecidableEq N] in
theorem surplus_le_iff [Finite N] (hkl : k ≠ l) {c : ℝ} :
    G.surplus x k l ≤ c ↔ ∀ S, k ∈ S → l ∉ S → G.excess x S ≤ c := by
  refine ⟨fun h S hk hl => (excess_le_surplus hk hl).trans h, fun h => ?_⟩
  obtain ⟨S, hk, hl, hS⟩ := exists_excess_eq_surplus (G := G) (x := x) hkl
  exact hS ▸ h S hk hl

omit [Fintype N] [DecidableEq N] in
private theorem excess_singleton (x : N → ℝ) (l : N) :
    G.excess x {l} = G.worth {l} - x l := by rw [excess, sum_singleton]

/-- The kernel for the coalition of all players. -/
theorem mem_kernel_top : x ∈ G.kernel ⊤ ↔ x ∈ G.imputations ∧ ∀ k l, k ≠ l →
    G.surplus x l k < G.surplus x k l → x l = G.worth {l} := by
  rw [kernel, Set.mem_ofPred_eq, imputationsFor_top]
  refine and_congr_right fun _ => ⟨fun h k l => ?_, fun h B _ k _ l _ => h k l⟩
  obtain ⟨B, hB, hk⟩ := (⊤ : Finpartition (univ : Finset N)).exists_mem (mem_univ k)
  exact h B hB k hk l (mem_singleton.1 (Finpartition.parts_top_subset _ hB) ▸ mem_univ l)

/-- The prekernel for the coalition of all players. -/
theorem mem_prekernel_top : x ∈ G.prekernel ⊤ ↔ ∑ i, x i = G.worth univ ∧
    ∀ k l, k ≠ l → G.surplus x k l = G.surplus x l k := by
  constructor
  · refine fun hx => ⟨?_, fun k l => ?_⟩
    · rcases isEmpty_or_nonempty N with hN | ⟨⟨k⟩⟩
      · simp [univ_eq_empty]
      · obtain ⟨B, hB, -⟩ := (⊤ : Finpartition (univ : Finset N)).exists_mem (mem_univ k)
        exact mem_singleton.1 (Finpartition.parts_top_subset _ hB) ▸ hx.1 B hB
    · obtain ⟨B, hB, hk⟩ := (⊤ : Finpartition (univ : Finset N)).exists_mem (mem_univ k)
      exact hx.2 B hB k hk l (mem_singleton.1 (Finpartition.parts_top_subset _ hB) ▸ mem_univ l)
  · refine fun hx => ⟨fun B hB => ?_, fun B _ k _ l _ => hx.2 k l⟩
    rw [mem_singleton.1 (Finpartition.parts_top_subset _ hB)]
    exact hx.1

/-- Imputations in the prekernel are in the kernel.

Reference: Maschler, *The Bargaining Set, Kernel, and Nucleolus*, in: *Handbook of Game Theory* 1
(1992), ch. 18, equation (4.4). -/
theorem prekernel_inter_imputationsFor_subset :
    G.prekernel P ∩ G.imputationsFor P ⊆ G.kernel P :=
  fun _ hx => ⟨hx.2, fun B hB k hk l hl hkl h => absurd (hx.1.2 B hB k hk l hl hkl) h.ne'⟩

/-- **The kernel is in the bargaining set.**

Reference: Maschler, *The Bargaining Set, Kernel, and Nucleolus*, in: *Handbook of Game Theory* 1
(1992), ch. 18, Theorem 4.4. -/
theorem kernel_subset_bargainingSet : G.kernel P ⊆ G.bargainingSet P := by
  refine fun x hx => ⟨hx.1, fun B hB k hk l hl C y h => ?_⟩
  have hkl : k ≠ l := fun h' => h.1.2.1 (h' ▸ h.1.1)
  obtain ⟨D, hD, hD', hDs⟩ := exists_excess_eq_surplus (G := G) (x := x) hkl.symm
  have hxl := hx.2 B hB k hk l hl hkl
    (hDs ▸ (h.excess_lt hD hD').trans_le (excess_le_surplus h.1.1 h.1.2.1))
  -- Player `l` can answer alone.
  refine h.2 ⟨{l}, fun _ => G.worth {l}, by simp, by simpa using hkl, by simp, ?_, ?_⟩
  · simpa using fun _ => hxl.le
  · simpa using fun hl => absurd hl h.1.2.1

/-- **The nucleolus is in the kernel.** This holds for every coalition structure, if the nucleolus
is taken relative to the imputations for this structure. -/
theorem nucleolusOn_subset_kernel : G.nucleolusOn (G.imputationsFor P) ⊆ G.kernel P := by
  refine fun x hx => ⟨hx.1, fun B hB k hk l hl hkl h => ?_⟩
  by_contra hne
  obtain ⟨C, hkC, hlC, hC⟩ := exists_excess_eq_surplus (G := G) (x := x) hkl
  obtain ⟨D, hlD, hkD, hD⟩ := exists_excess_le_of_mem_nucleolusOn hx hB hk hl
    ((hx.1.2 l).lt_of_ne' hne) hkC hlC
  exact (h.trans_eq hC.symm).not_ge (hD.trans (excess_le_surplus hlD hkD))

/-- The nucleolus is in the kernel for the coalition of all players. -/
theorem nucleolus_subset_kernel : G.nucleolus ⊆ G.kernel ⊤ := by
  rw [nucleolus, ← imputationsFor_top]
  exact nucleolusOn_subset_kernel

/-- **The kernel is not empty** if there are any imputations for the coalition structure.

Reference: Maschler, *The Bargaining Set, Kernel, and Nucleolus*, in: *Handbook of Game Theory* 1
(1992), ch. 18, Theorem 4.4. -/
theorem kernel_nonempty (h : (G.imputationsFor P).Nonempty) : (G.kernel P).Nonempty :=
  (nucleolusOn_imputationsFor_nonempty h).mono nucleolusOn_subset_kernel

/-- The prenucleolus is in the prekernel for the coalition of all players. -/
theorem prenucleolus_subset_prekernel : G.prenucleolus ⊆ G.prekernel ⊤ := by
  have key {x : N → ℝ} (hx : x ∈ G.prenucleolus) {k l : N} (hkl : k ≠ l) :
      G.surplus x k l ≤ G.surplus x l k := by
    refine (surplus_le_iff hkl).2 fun S hk hl => ?_
    obtain ⟨T, hlT, hkT, hT⟩ := exists_excess_le_of_mem_prenucleolus hx hk hl
    exact hT.trans (excess_le_surplus hlT hkT)
  exact fun x hx => mem_prekernel_top.2
    ⟨hx.1, fun k l hkl => (key hx hkl).antisymm (key hx hkl.symm)⟩

/-- **In the core, the kernel is the prekernel.**

Reference: Maschler, *The Bargaining Set, Kernel, and Nucleolus*, in: *Handbook of Game Theory* 1
(1992), ch. 18, Theorem 4.13. -/
theorem mem_kernel_iff_of_mem_coreFor (hx : x ∈ G.coreFor P) :
    x ∈ G.kernel P ↔ x ∈ G.prekernel P := by
  refine ⟨fun h => ⟨hx.1, fun B hB => ?_⟩,
    fun h => prekernel_inter_imputationsFor_subset ⟨h, coreFor_subset_imputationsFor hx⟩⟩
  have key {k l : N} (hk : k ∈ B) (hl : l ∈ B) (hkl : k ≠ l) :
      G.surplus x k l ≤ G.surplus x l k := by
    by_contra! hlt
    have h₁ := excess_le_surplus (G := G) (x := x) (mem_singleton_self l)
      (by simpa using hkl : k ∉ ({l} : Finset N))
    rw [excess_singleton, h.2 B hB k hk l hl hkl hlt, sub_self] at h₁
    exact hlt.not_ge (((surplus_le_iff hkl).2 fun S _ _ => sub_nonpos.2 (hx.2 S)).trans h₁)
  exact fun k hk l hl hkl => (key hk hl hkl).antisymm (key hl hk hkl.symm)

/-- Let player `l` pay the amount `a` to player `k`, starting from a point in the core. The result
is in the core if and only if `a` is between two bounds, which are given by the surpluses. If `a` is
negative, then `k` pays to `l`.

Reference: Maschler, *The Bargaining Set, Kernel, and Nucleolus*, in: *Handbook of Game Theory* 1
(1992), ch. 18, after equation (4.13). -/
theorem transfer_mem_core_iff (hx : x ∈ G.core) (hkl : k ≠ l) {a : ℝ} :
    x + Pi.single k a - Pi.single l a ∈ G.core ↔
      a ∈ Set.Icc (G.surplus x k l) (-G.surplus x l k) := by
  have hsum (S : Finset N) : ∑ i ∈ S, (x + Pi.single k a - Pi.single l a : N → ℝ) i =
      ∑ i ∈ S, x i + (if k ∈ S then a else 0) - if l ∈ S then a else 0 := by
    simp only [Pi.sub_apply, Pi.add_apply, sum_sub_distrib, sum_add_distrib, sum_pi_single']
  rw [Set.mem_Icc, le_neg, surplus_le_iff hkl, surplus_le_iff hkl.symm]
  constructor
  · refine fun h => ⟨fun S hk hl => ?_, fun S hl hk => ?_⟩ <;>
      · have h₁ := h.2 S
        rw [hsum] at h₁
        simp only [hk, hl, ↓reduceIte] at h₁
        rw [excess]
        linarith
  · refine fun ⟨h₁, h₂⟩ => ⟨?_, fun S => ?_⟩
    · rw [hsum]
      simpa using hx.1
    · rw [hsum]
      have h₃ := hx.2 S
      by_cases hk : k ∈ S <;> by_cases hl : l ∈ S <;> simp only [hk, hl, ↓reduceIte]
      · linarith
      · have := h₁ S hk hl
        rw [excess] at this
        linarith
      · have := h₂ S hl hk
        rw [excess] at this
        linarith
      · linarith

/-- **The middle of the core.** Take a point in the core, and look at all points in the core that
one can reach if one player pays another one. The point is in the prekernel if and only if it is in
the middle of all these segments.

Reference: Maschler, *The Bargaining Set, Kernel, and Nucleolus*, in: *Handbook of Game Theory* 1
(1992), ch. 18, Theorem 4.14, for the coalition of all players. -/
theorem mem_prekernel_top_iff_forall_segment (hx : x ∈ G.core) :
    x ∈ G.prekernel ⊤ ↔ ∀ k l, k ≠ l → ∀ a,
      x + Pi.single k a - Pi.single l a ∈ G.core →
        x + Pi.single k (-a) - Pi.single l (-a) ∈ G.core := by
  rw [mem_prekernel_top]
  refine ⟨fun h k l hkl a ha => ?_, fun h => ⟨hx.1, fun k l hkl => ?_⟩⟩
  · rw [transfer_mem_core_iff hx hkl] at ha ⊢
    rw [h.2 k l hkl] at ha ⊢
    exact ⟨le_neg.1 ha.2, neg_le_neg ha.1⟩
  · have key {k l : N} (hkl : k ≠ l) : G.surplus x k l ≤ G.surplus x l k := by
      have h₀ (i j : N) (hij : i ≠ j) : G.surplus x i j ≤ 0 :=
        (surplus_le_iff hij).2 fun S _ _ => sub_nonpos.2 (hx.2 S)
      have h₁ := h k l hkl (-G.surplus x l k) ((transfer_mem_core_iff hx hkl).2
        ⟨(h₀ k l hkl).trans (neg_nonneg.2 (h₀ l k hkl.symm)), le_rfl⟩)
      rw [transfer_mem_core_iff hx hkl, neg_neg] at h₁
      exact h₁.1
    exact (key hkl).antisymm (key hkl.symm)

/-- **The kernel of 0-monotonic games.** For the coalition of all players, the kernel is the
prekernel.

Reference: Maschler, *The Bargaining Set, Kernel, and Nucleolus*, in: *Handbook of Game Theory* 1
(1992), ch. 18, Theorem 4.12. -/
theorem IsZeroMonotonic.kernel_top_eq (hG : G.IsZeroMonotonic) : G.kernel ⊤ = G.prekernel ⊤ := by
  refine Set.Subset.antisymm (fun x hx => ?_) fun x hx => ?_
  · obtain ⟨hx₁, hx₂⟩ := mem_kernel_top.1 hx
    refine mem_prekernel_top.2 ⟨hx₁.1, fun k l hkl => ?_⟩
    have key {k l : N} (hkl : k ≠ l) : G.surplus x k l ≤ G.surplus x l k := by
      by_contra! hlt
      have hxl := hx₂ k l hkl hlt
      -- A player who gets only the own worth does not lower the excess.
      have hjoin {i : N} (hi : x i = G.worth {i}) {S : Finset N} (hiS : i ∉ S) :
          G.excess x S ≤ G.excess x (insert i S) := by
        have := hG S i hiS
        rw [excess, excess, sum_insert hiS, hi]
        linarith
      have hpos : 0 < G.surplus x k l := by
        refine lt_of_le_of_lt ?_ hlt
        have h₁ := excess_le_surplus (G := G) (x := x) (mem_singleton_self l)
          (by simpa using hkl : k ∉ ({l} : Finset N))
        rwa [excess_singleton, hxl, sub_self] at h₁
      -- Take a coalition with the largest excess, and as many members as possible.
      obtain ⟨T₀, -, hT₀⟩ := exists_max_image univ (G.excess x) univ_nonempty
      obtain ⟨T, hT, hcard⟩ := exists_max_image (univ.filter fun S => G.excess x T₀ ≤ G.excess x S)
        card ⟨T₀, by simp⟩
      simp only [mem_filter, mem_univ, true_and, true_implies] at hT hcard hT₀
      have hmax (S : Finset N) : G.excess x S ≤ G.excess x T := (hT₀ S).trans hT
      have hT₁ {i : N} (hi : x i = G.worth {i}) : i ∈ T := by
        by_contra hiT
        have := hcard _ (hT.trans (hjoin hi hiT))
        rw [card_insert_of_notMem hiT] at this
        omega
      -- Some player `j` is not in it, and gets more than the own worth.
      obtain ⟨j, hj⟩ : ∃ j, j ∉ T := by
        by_contra! h
        obtain ⟨S, -, -, hS⟩ := exists_excess_eq_surplus (G := G) (x := x) hkl
        have h₁ := hmax S
        rw [eq_univ_iff_forall.2 h, hS, excess, hx₁.1, sub_self] at h₁
        exact hpos.not_ge h₁
      have hback {i : N} (hi : i ∈ T) : G.excess x T ≤ G.surplus x j i := by
        have hij : i ≠ j := fun h => hj (h ▸ hi)
        refine (excess_le_surplus hi hj).trans ?_
        by_contra! h
        exact hj (hT₁ (hx₂ i j hij h))
      -- So `l` can also reach the largest excess without `k`.
      have hlk {S : Finset N} (hkS : k ∉ S) (hS : G.excess x T ≤ G.excess x S) :
          G.excess x T ≤ G.surplus x l k := by
        by_cases hl : l ∈ S
        · exact hS.trans (excess_le_surplus hl hkS)
        · exact (hS.trans (hjoin hxl hl)).trans
            (excess_le_surplus (mem_insert_self l S) (by simp [hkl, hkS]))
      refine hlt.not_ge (((surplus_le_iff hkl).2 fun S _ _ => hmax S).trans ?_)
      by_cases hk : k ∈ T
      · obtain ⟨R, -, hkR, hR⟩ := exists_excess_eq_surplus (G := G) (x := x)
          (fun h => hj (h ▸ hk) : j ≠ k)
        exact hlk hkR (hR ▸ hback hk)
      · exact hlk hk le_rfl
    exact (key hkl).antisymm (key hkl.symm)
  · refine prekernel_inter_imputationsFor_subset ⟨hx, ?_⟩
    obtain ⟨hx₁, hx₂⟩ := mem_prekernel_top.1 hx
    rw [imputationsFor_top]
    refine ⟨hx₁, fun i => ?_⟩
    by_contra! hi
    -- All coalitions with the largest excess contain player `i`.
    have hjoin {S : Finset N} (hiS : i ∉ S) : G.excess x S < G.excess x (insert i S) := by
      have := hG S i hiS
      rw [excess, excess, sum_insert hiS]
      linarith
    obtain ⟨T, -, hT⟩ := exists_max_image univ (G.excess x) univ_nonempty
    have hiT : i ∈ T := by
      by_contra h
      exact (hjoin h).not_ge (hT _ (mem_univ _))
    obtain ⟨j, hj⟩ : ∃ j, j ∉ T := by
      by_contra! h
      have h₁ := hT {i} (mem_univ _)
      rw [eq_univ_iff_forall.2 h, excess_singleton, excess, hx₁, sub_self] at h₁
      linarith
    have hij : i ≠ j := fun h => hj (h ▸ hiT)
    obtain ⟨S, -, hiS, hS⟩ := exists_excess_eq_surplus (G := G) (x := x) hij.symm
    have h₁ := excess_le_surplus (G := G) (x := x) hiT hj
    rw [hx₂ i j hij, ← hS] at h₁
    exact (hjoin hiS).not_ge ((hT _ (mem_univ _)).trans h₁)

omit [Fintype N] in
/-- Let `l` get so much more than `k` that every coalition would rather work with `k`. Then `k` has
a larger surplus against `l` than `l` against `k`. -/
theorem surplus_lt_surplus_of_forall [Finite N] (hkl : k ≠ l)
    (h : ∀ S, k ∉ S → l ∉ S → G.worth (insert l S) - G.worth (insert k S) < x l - x k) :
    G.surplus x l k < G.surplus x k l := by
  obtain ⟨S, hlS, hkS, hS⟩ := exists_excess_eq_surplus (G := G) (x := x) hkl.symm
  have hkS' : k ∉ S.erase l := fun h => hkS (mem_of_mem_erase h)
  have h₁ := h (S.erase l) hkS' (notMem_erase l S)
  rw [insert_erase hlS] at h₁
  refine hS ▸ lt_of_lt_of_le ?_ (excess_le_surplus (mem_insert_self k (S.erase l))
    (by simp [hkl.symm]))
  rw [excess, excess, sum_insert hkS', ← add_sum_erase S x hlS]
  linarith

/-- **The kernel is pairwise reasonable.** Let `k` and `l` be in the same coalition of the
structure. Then `l` gets more than `k` by at most the largest amount by which `l` is more useful
than `k` for a coalition without them.

Reference: Maschler, *The Bargaining Set, Kernel, and Nucleolus*, in: *Handbook of Game Theory* 1
(1992), ch. 18, Theorem 4.10. -/
theorem exists_sub_le_of_mem_kernel (hx : x ∈ G.kernel P) {B : Finset N} (hB : B ∈ P.parts)
    (hk : k ∈ B) (hl : l ∈ B) :
    ∃ S, k ∉ S ∧ l ∉ S ∧ x l - x k ≤ G.worth (insert l S) - G.worth (insert k S) := by
  by_contra! h
  have hkl : k ≠ l := by
    rintro rfl
    simpa using h ∅ (notMem_empty k) (notMem_empty k)
  have hxl : G.worth {l} < x l := by
    have h₁ := h ∅ (notMem_empty k) (notMem_empty l)
    have := hx.1.2 k
    simp only [insert_empty_eq] at h₁
    linarith
  exact hxl.ne' (hx.2 B hB k hk l hl hkl (surplus_lt_surplus_of_forall hkl h))

/-- **More useful players do not get less.** Let `k` and `l` be in the same coalition of the
structure. If each coalition without them gains at least as much from `k` as from `l`, then `k` gets
at least as much as `l` in the kernel.

Reference: Maschler, *The Bargaining Set, Kernel, and Nucleolus*, in: *Handbook of Game Theory* 1
(1992), ch. 18, Theorem 4.8. There, single players are worth nothing. -/
theorem le_of_mem_kernel (hx : x ∈ G.kernel P) {B : Finset N} (hB : B ∈ P.parts) (hk : k ∈ B)
    (hl : l ∈ B) (h : ∀ S, k ∉ S → l ∉ S → G.worth (insert l S) ≤ G.worth (insert k S)) :
    x l ≤ x k := by
  obtain ⟨S, hkS, hlS, hS⟩ := exists_sub_le_of_mem_kernel hx hB hk hl
  linarith [h S hkS hlS]

/-- **The kernel is reasonable.** In the kernel and in the prekernel for the coalition of all
players, no player gets more than the most that the player adds to a coalition. This is not true for
other coalition structures, see `GameTheoryLib.Examples.Coalitional.MyAunt`.

Reference: Maschler, *The Bargaining Set, Kernel, and Nucleolus*, in: *Handbook of Game Theory* 1
(1992), ch. 18, Theorem 4.9. -/
theorem exists_le_worth_insert_sub (hx : x ∈ G.kernel ⊤ ∪ G.prekernel ⊤) (i : N) :
    ∃ S, i ∉ S ∧ x i ≤ G.worth (insert i S) - G.worth S := by
  by_contra! h
  -- All coalitions become better off without player `i`.
  have hdrop {S : Finset N} (hi : i ∈ S) : G.excess x S < G.excess x (S.erase i) := by
    have := h (S.erase i) (notMem_erase i S)
    rw [insert_erase hi] at this
    rw [excess, excess, ← add_sum_erase S x hi]
    linarith
  have hsum : ∑ i, x i = G.worth univ :=
    hx.elim (fun hx => (mem_kernel_top.1 hx).1.1) fun hx => (mem_prekernel_top.1 hx).1
  obtain ⟨T, -, hT⟩ := exists_max_image univ (G.excess x) univ_nonempty
  have hiT : i ∉ T := fun hi => (hdrop hi).not_ge (hT _ (mem_univ _))
  obtain ⟨k, hk⟩ : T.Nonempty := by
    rw [nonempty_iff_ne_empty]
    rintro rfl
    have h₁ := (hdrop (mem_univ i)).trans_le (hT _ (mem_univ _))
    simp only [excess, hsum, sub_self, sum_empty, G.worth_empty, lt_irrefl] at h₁
  have hki : k ≠ i := fun h => hiT (h ▸ hk)
  have hlt : G.surplus x i k < G.surplus x k i := by
    obtain ⟨S, hiS, -, hS⟩ := exists_excess_eq_surplus (G := G) (x := x) hki.symm
    exact hS ▸ ((hdrop hiS).trans_le (hT _ (mem_univ _))).trans_le (excess_le_surplus hk hiT)
  rcases hx with hx | hx
  · have h₁ := h ∅ (notMem_empty i)
    rw [insert_empty_eq, G.worth_empty, sub_zero, (mem_kernel_top.1 hx).2 k i hki hlt] at h₁
    exact h₁.false
  · exact hlt.ne ((mem_prekernel_top.1 hx).2 i k hki.symm)

/-- For three players in a 0-monotonic game with an empty core, the kernel has only one element. At
this point, all coalitions with two players could gain the same amount. -/
theorem kernel_top_eq_singleton (hN : Fintype.card N = 3) (hG : G.IsZeroMonotonic)
    (hempty : G.core = ∅) : G.kernel ⊤ = {G.equalExcess} := by
  have hne : (G.kernel ⊤).Nonempty := kernel_nonempty <| by
    rw [imputationsFor_top]
    exact imputations_nonempty_iff.2 hG.sum_worth_le
  exact hne.subset_singleton_iff.1
    (bargainingSet_top_eq_singleton hN hG hempty ▸ kernel_subset_bargainingSet)

end

end GameTheoryLib.CoalitionalGame
