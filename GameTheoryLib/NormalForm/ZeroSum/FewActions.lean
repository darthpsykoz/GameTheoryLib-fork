module

public import GameTheoryLib.NormalForm.TwoPlayer
public import Mathlib.Analysis.Convex.Function
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Topology.Algebra.Module.Basic
public import Mathlib.Topology.MetricSpace.Basic

import GameTheoryLib.NormalForm.ZeroSum.Minimax
import Mathlib.Analysis.Convex.Radon
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Semicontinuity.Basic

/-!
# A few random actions are enough

The minimizer chooses a point in a compact convex set of dimension `n`, and the cost is convex in
this point. The other player can have infinitely many actions. Then the minimizer needs no random
choice. The other player needs one, but `n + 1` actions are enough for it.

The proof uses Helly's theorem. If no point costs at most `r` against all actions, then no point
costs at most `r` against some `n + 1` of the actions. The rest follows from the minimax theorem for
these actions.
-/

namespace GameTheoryLib.ZeroSumGame

public section

open Module

variable {E W : Type*} [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E] [FiniteDimensional ℝ E]
  {G : ZeroSumGame E W ℝ} {C : Set E}

/-- The vectors of probabilities. -/
private def simplex (n : ℕ) : Set (Fin n → ℝ) := {q | (∀ i, 0 ≤ q i) ∧ ∑ i, q i = 1}

private theorem isCompact_simplex (n : ℕ) : IsCompact (simplex n) := by
  have hclosed : IsClosed ({q : Fin n → ℝ | ∀ i, 0 ≤ q i} ∩ {q | ∑ i, q i = 1}) := by
    refine .inter ?_ (isClosed_eq (by fun_prop) continuous_const)
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
  refine (isCompact_univ_pi fun _ => isCompact_Icc (a := (0 : ℝ)) (b := 1)).of_isClosed_subset
    hclosed fun q hq i _ => ⟨hq.1 i, ?_⟩
  · exact hq.2 ▸ Finset.single_le_sum (fun j _ => hq.1 j) (Finset.mem_univ i)

private theorem convex_simplex (n : ℕ) : Convex ℝ (simplex n) := by
  intro p hp q hq s t hs ht hst
  refine ⟨fun i => add_nonneg (mul_nonneg hs (hp.1 i)) (mul_nonneg ht (hq.1 i)), ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
    hp.2, hq.2, mul_one, hst]

private theorem single_mem_simplex {n : ℕ} (i : Fin n) : Pi.single i 1 ∈ simplex n :=
  ⟨fun j => by rw [Pi.single_apply]; split_ifs <;> norm_num, by simp⟩

/-- **A few random actions are almost enough.** Let the cost be continuous and convex on the compact
convex set `C` for each action of the other player. If this player can answer each point of `C` with
a cost above `r`, then a fixed mixture of `n + 1` actions also costs more than `r` against each
point, where `n` is the dimension.

Reference: Raghavan, *Zero-Sum Two-Person Games*, in *Handbook of Game Theory* 2 (1994), p. 756
(Bohnenblust, Karlin and Shapley). -/
theorem exists_mixture_lt (hC : IsCompact C) (hne : C.Nonempty)
    (hconv : ∀ w, ConvexOn ℝ C fun u => G.cost u w)
    (hcont : ∀ w, ContinuousOn (fun u => G.cost u w) C) {r : ℝ}
    (h : ∀ u ∈ C, ∃ w, r < G.cost u w) :
    ∃ (a : Fin (finrank ℝ E + 1) → W) (q : Fin (finrank ℝ E + 1) → ℝ),
      (∀ i, 0 ≤ q i) ∧ ∑ i, q i = 1 ∧ ∀ u ∈ C, r < ∑ i, q i * G.cost u (a i) := by
  classical
  obtain ⟨I, hI, hempty⟩ : ∃ I : Finset W, I.card ≤ finrank ℝ E + 1 ∧
      ¬ (⋂ w ∈ I, {u ∈ C | G.cost u w ≤ r}).Nonempty := by
    by_contra! hall
    obtain ⟨u₀, hu₀⟩ := hne
    obtain ⟨u, hu⟩ := Convex.helly_theorem_compact' (𝕜 := ℝ)
      (F := fun w => {u ∈ C | G.cost u w ≤ r}) (fun w => (hconv w).convex_le r)
      (fun w => hC.of_isClosed_subset ((hcont w).preimage_isClosed_of_isClosed hC.isClosed
        isClosed_Iic) fun u hu => hu.1) hall
    rw [Set.mem_iInter] at hu
    obtain ⟨w₀, -⟩ := h u₀ hu₀
    obtain ⟨w, hw⟩ := h u (hu w₀).1
    exact hw.not_ge (hu w).2
  have hI₀ : I.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    simp at hempty
  -- Number the actions in `I`, with repetitions.
  obtain ⟨a, ha⟩ : ∃ a : Fin (finrank ℝ E + 1) → W, ∀ w ∈ I, ∃ i, a i = w := by
    have : Nonempty I := hI₀.to_subtype
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := I) (β := Fin (finrank ℝ E + 1))
      (by simpa using hI)
    exact ⟨fun i => (Function.invFun e i : I), fun w hw =>
      ⟨e ⟨w, hw⟩, congrArg Subtype.val (Function.leftInverse_invFun e.injective ⟨w, hw⟩)⟩⟩
  let H : ZeroSumGame E (Fin (finrank ℝ E + 1) → ℝ) ℝ := ⟨fun u q => ∑ i, q i * G.cost u (a i)⟩
  obtain ⟨u, hu, q, hq, hs⟩ := H.exists_isSaddlePointOn (X := C)
    (Y := simplex (finrank ℝ E + 1)) hne hC ⟨_, single_mem_simplex 0⟩
    (isCompact_simplex _)
    (fun q _ => by
      change ContinuousOn (fun u => ∑ i, q i * G.cost u (a i)) C
      exact continuousOn_finsetSum _ fun i _ => continuousOn_const.mul (hcont (a i)))
    (fun u _ => by
      change ContinuousOn (fun q : Fin (finrank ℝ E + 1) → ℝ => ∑ i, q i * G.cost u (a i)) _
      fun_prop)
    (fun q hq => by
      refine ⟨(hconv (a 0)).1, fun x hx y hy s t hs ht hst => ?_⟩
      simp only [H, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      have := mul_le_mul_of_nonneg_left ((hconv (a i)).2 hx hy hs ht hst) (hq.1 i)
      simp only [smul_eq_mul] at this
      linarith)
    (fun u _ => by
      refine ⟨convex_simplex _, fun p _ q _ s t _ _ _ => ?_⟩
      simp only [H, smul_eq_mul, Pi.add_apply, Pi.smul_apply, Finset.mul_sum, add_mul,
        ← Finset.sum_add_distrib, mul_assoc]
      exact le_rfl)
  obtain ⟨w, hw, hwr⟩ : ∃ w ∈ I, r < G.cost u w := by
    by_contra! hle
    exact hempty ⟨u, by simpa using fun w hw => ⟨hu, hle w hw⟩⟩
  obtain ⟨i, rfl⟩ := ha w hw
  refine ⟨a, q, hq.1, hq.2, fun u' hu' => hwr.trans_le ?_⟩
  have := hs u' hu' _ (single_mem_simplex i)
  simpa [H, Pi.single_apply] using this

/-- **A few random actions are enough.** Let the other player also have a compact set of actions
with continuous costs. If this player can answer each point of `C` with a cost of at least `v`, then
a fixed mixture of `n + 1` actions also costs at least `v` against each point.

Reference: Raghavan, *Zero-Sum Two-Person Games*, in *Handbook of Game Theory* 2 (1994), p. 756
(Bohnenblust, Karlin and Shapley). -/
theorem exists_mixture_le [TopologicalSpace W] [CompactSpace W] (hC : IsCompact C)
    (hne : C.Nonempty) (hconv : ∀ w, ConvexOn ℝ C fun u => G.cost u w)
    (hcont : ∀ w, ContinuousOn (fun u => G.cost u w) C) (hW : ∀ u ∈ C, Continuous (G.cost u))
    {v : ℝ} (h : ∀ u ∈ C, ∃ w, v ≤ G.cost u w) :
    ∃ (a : Fin (finrank ℝ E + 1) → W) (q : Fin (finrank ℝ E + 1) → ℝ),
      (∀ i, 0 ≤ q i) ∧ ∑ i, q i = 1 ∧ ∀ u ∈ C, v ≤ ∑ i, q i * G.cost u (a i) := by
  let K (k : ℕ) : Set ((Fin (finrank ℝ E + 1) → W) × (Fin (finrank ℝ E + 1) → ℝ)) :=
    {p | p.2 ∈ simplex (finrank ℝ E + 1) ∧
      ∀ u ∈ C, v - 1 / (k + 1) ≤ ∑ i, p.2 i * G.cost u (p.1 i)}
  have hclosed (k : ℕ) : IsClosed (K k) := by
    have h₁ : IsClosed {p : (Fin (finrank ℝ E + 1) → W) × (Fin (finrank ℝ E + 1) → ℝ) |
        p.2 ∈ simplex (finrank ℝ E + 1)} :=
      (isCompact_simplex _).isClosed.preimage continuous_snd
    have h₂ (u : E) (hu : u ∈ C) :
        IsClosed {p : (Fin (finrank ℝ E + 1) → W) × (Fin (finrank ℝ E + 1) → ℝ) |
          v - 1 / (k + 1) ≤ ∑ i, p.2 i * G.cost u (p.1 i)} :=
      isClosed_le continuous_const (continuous_finsetSum _ fun i _ =>
        ((continuous_apply i).comp continuous_snd).mul
          ((hW u hu).comp ((continuous_apply i).comp continuous_fst)))
    have h₃ := h₁.inter (isClosed_biInter h₂)
    convert h₃ using 1
    ext p
    simp [K]
  obtain ⟨p, hp⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed K
    (fun k p hp => ⟨hp.1, fun u hu => le_trans (by
      push_cast
      gcongr
      linarith) (hp.2 u hu)⟩)
    (fun k => by
      obtain ⟨a, q, hq, hq₁, hlt⟩ := exists_mixture_lt (G := G) (r := v - 1 / (k + 1)) hC hne hconv
        hcont fun u hu => (h u hu).imp fun w hw =>
          (sub_lt_self v (by positivity)).trans_le hw
      exact ⟨(a, q), ⟨hq, hq₁⟩, fun u hu => (hlt u hu).le⟩)
    ((isCompact_univ.prod (isCompact_simplex _)).of_isClosed_subset (hclosed 0)
      fun p hp => ⟨Set.mem_univ _, hp.1⟩) hclosed
  rw [Set.mem_iInter] at hp
  refine ⟨p.1, p.2, (hp 0).1.1, (hp 0).1.2, fun u hu => ?_⟩
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  linarith [(hp k).2 u hu]

/-- **Optimal actions of both players.** Under the same conditions, the minimizer has an optimal
point `u`, and the other player has an optimal mixture of `n + 1` actions. All actions that the
mixture uses are best replies to `u`.

Reference: Raghavan, *Zero-Sum Two-Person Games*, in *Handbook of Game Theory* 2 (1994), p. 756
(Bohnenblust, Karlin and Shapley). -/
theorem exists_optimal_mixture [TopologicalSpace W] [CompactSpace W] [Nonempty W]
    (hC : IsCompact C) (hne : C.Nonempty) (hconv : ∀ w, ConvexOn ℝ C fun u => G.cost u w)
    (hcont : ∀ w, ContinuousOn (fun u => G.cost u w) C) (hW : ∀ u ∈ C, Continuous (G.cost u)) :
    ∃ (v : ℝ) (u : E) (a : Fin (finrank ℝ E + 1) → W) (q : Fin (finrank ℝ E + 1) → ℝ),
      u ∈ C ∧ (∀ i, 0 ≤ q i) ∧ ∑ i, q i = 1 ∧ (∀ w, G.cost u w ≤ v) ∧
      (∀ u' ∈ C, v ≤ ∑ i, q i * G.cost u' (a i)) ∧ ∀ i, 0 < q i → G.cost u (a i) = v := by
  have hbdd (u : E) (hu : u ∈ C) : BddAbove (Set.range (G.cost u)) :=
    (isCompact_range (hW u hu)).bddAbove
  obtain ⟨u, hu, hmin⟩ := LowerSemicontinuousOn.exists_isMinOn hne hC
    (f := fun u => ⨆ w, G.cost u w)
    (lowerSemicontinuousOn_ciSup hbdd fun w => (hcont w).lowerSemicontinuousOn)
  have hle (w : W) : G.cost u w ≤ ⨆ w, G.cost u w := le_ciSup (hbdd u hu) w
  obtain ⟨a, q, hq, hq₁, hv⟩ := exists_mixture_le (v := ⨆ w, G.cost u w) hC hne hconv hcont hW
    fun u' hu' => by
      obtain ⟨w, hw⟩ := (isCompact_range (hW u' hu')).sSup_mem (Set.range_nonempty _)
      exact ⟨w, hw ▸ hmin hu'⟩
  refine ⟨_, u, a, q, hu, hq, hq₁, hle, hv, fun i hi => ?_⟩
  by_contra hne'
  refine (hv u hu).not_gt ?_
  calc ∑ i, q i * G.cost u (a i) < ∑ i, q i * ⨆ w, G.cost u w :=
        Finset.sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left (hle _) (hq j))
          ⟨i, Finset.mem_univ i, mul_lt_mul_of_pos_left (lt_of_le_of_ne (hle _) hne') hi⟩
    _ = ⨆ w, G.cost u w := by rw [← Finset.sum_mul, hq₁, one_mul]

end

end GameTheoryLib.ZeroSumGame
