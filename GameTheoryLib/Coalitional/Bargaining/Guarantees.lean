module

public import GameTheoryLib.Coalitional.Bargaining.NewPlayers
public import GameTheoryLib.Coalitional.Bargaining.Nash
public import Mathlib.Data.Fintype.Card

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Convex.Combination
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# How much can the first players lose when new players arrive?

We compare the gain of a player before and after new players arrive. The smallest possible ratio of
the two gains is the guarantee of a solution concept.

If `n` new players arrive, then each of the first players keeps at least the share `1 / (n + 1)` of
the gain at the Kalai–Smorodinsky solution. No solution concept that is weakly efficient and does
not depend on names has a better guarantee.

If we add up the ratios of all `m` first players, then the Nash solution is the best one. The sum is
at least `m ^ 2 / (m + n)`.
-/

open Set

namespace GameTheoryLib

namespace BargainingGame

variable {M N : Type*}

section Individual

variable [Fintype M] [Fintype N]

@[expose] public section

/-- **The guarantee of the Kalai–Smorodinsky solution.** If `n` new players arrive, then each of the
first players keeps at least the share `1 / (n + 1)` of the gain.

Reference: Thomson, *Cooperative models of bargaining*, in: Handbook of Game Theory 2 (1994),
Theorem 23, after Thomson and Lensberg (1983). -/
theorem gain_among_div_le [Nonempty M] {G : BargainingGame N} (hG : G.IsComprehensive) (f : M ↪ N)
    (i : M) :
    ((G.among f).kalaiSmorodinsky i - G.disagreement (f i)) /
        ((Fintype.card N : ℝ) - Fintype.card M + 1) ≤
      G.kalaiSmorodinsky (f i) - G.disagreement (f i) := by
  classical
  have : Nonempty N := ‹Nonempty M›.map f
  let ι := Option {k // k ∉ range f}
  have hcard : (Fintype.card ι : ℝ) = (Fintype.card N : ℝ) - Fintype.card M + 1 := by
    have h := Fintype.card_subtype_compl (· ∈ range f)
    have h' : Fintype.card {k // k ∈ range f} = Fintype.card M :=
      Fintype.card_congr (Equiv.ofInjective f f.injective).symm
    have hle := Fintype.card_le_of_embedding f
    rw [Fintype.card_option, h, h', Nat.cast_add, Nat.cast_sub hle, Nat.cast_one]
  have hc : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  rw [← hcard]
  set c : ℝ := (Fintype.card ι : ℝ)
  set s := (G.among f).maxShare
  choose u hu hu' using G.exists_eq_utopia
  -- Average the old agreement and the best agreement of each new player.
  let z : ι → N → ℝ := fun o => o.elim
    (Function.extend f (G.among f).kalaiSmorodinsky G.disagreement) fun k => u k
  have hz (o : ι) : z o ∈ G.alternatives := by
    cases o
    exacts [(mem_among_iff hG f).1 (G.among f).kalaiSmorodinsky_mem, hu _]
  have hmem := G.convex.sum_mem (t := Finset.univ) (w := fun _ : ι => 1 / c) (z := z)
    (fun _ _ => by positivity) (by simp [c, hc.ne']) fun o _ => hz o
  have hs0 : 0 ≤ s := (G.among f).maxShare_nonneg
  have hgain (k : N) := sub_pos.2 (G.disagreement_lt_utopia k)
  have hone (k : N) (o : ι) (ho : s * (G.utopia k - G.disagreement k) ≤ z o k - G.disagreement k) :
      G.shareOfUtopia (s / c) k ≤ (∑ o, (1 / c) • z o) k := by
    have h1 := Finset.single_le_sum (f := fun o => z o k - G.disagreement k)
      (fun o _ => sub_nonneg.2 ((hG _ (hz o)).1 k)) (Finset.mem_univ o)
    have h2 : ∑ o, (z o k - G.disagreement k) = ∑ o, z o k - c * G.disagreement k := by
      simp [Finset.sum_sub_distrib, c]
    have h3 : (∑ o, (1 / c) • z o) k = (∑ o, z o k) / c := by
      simp [Finset.sum_apply, ← Finset.mul_sum, div_eq_inv_mul]
    rw [h3, shareOfUtopia_apply, le_div_iff₀ hc]
    have h4 : (G.disagreement k + s / c * (G.utopia k - G.disagreement k)) * c =
        c * G.disagreement k + s * (G.utopia k - G.disagreement k) := by
      field_simp
    linarith
  have hle : s / c ≤ G.maxShare := by
    refine G.maxShare_isGreatest.2 ((hG _ hmem).2 _ (fun k => ?_) fun k => ?_)
    · rw [shareOfUtopia_apply]
      have := mul_nonneg (div_nonneg hs0 hc.le) (hgain k).le
      linarith
    · by_cases hk : k ∈ range f
      · obtain ⟨j, rfl⟩ := hk
        refine hone _ none (le_of_eq ?_)
        change _ = Function.extend f _ _ (f j) - _
        rw [f.injective.extend_apply, kalaiSmorodinsky, shareOfUtopia_apply, utopia_among]
        simp [among, s]
      · refine hone _ (some ⟨k, hk⟩) ?_
        change _ ≤ u k k - _
        rw [hu' k]
        exact mul_le_of_le_one_left (hgain k).le (G.among f).maxShare_le_one
  have h1 : (G.among f).kalaiSmorodinsky i - G.disagreement (f i) =
      s * (G.utopia (f i) - G.disagreement (f i)) := by
    rw [kalaiSmorodinsky, shareOfUtopia_apply, utopia_among]
    simp [among, s]
  rw [h1, kalaiSmorodinsky, shareOfUtopia_apply, add_sub_cancel_left, mul_div_right_comm]
  exact mul_le_mul_of_nonneg_right hle (hgain _).le

end

end Individual

section Budget

/-- Everybody gets at most 1, and the players in `A` get at most 1 together. -/
private def budget (A : Finset N) : BargainingGame N where
  alternatives := {x | 0 ≤ x ∧ x ≤ 1 ∧ ∑ i ∈ A, x i ≤ 1}
  disagreement := 0
  isCompact := by
    refine (isCompact_Icc (a := (0 : N → ℝ)) (b := 1)).of_isClosed_subset
      (isClosed_Ici.inter (isClosed_Iic.inter (isClosed_le (f := fun x : N → ℝ => ∑ i ∈ A, x i)
        (g := fun _ => 1) (by fun_prop) (by fun_prop)))) fun x hx => ⟨hx.1, hx.2.1⟩
  convex := by
    rintro x ⟨hx, hx', hx''⟩ y ⟨hy, hy', hy''⟩ s t hs ht hst
    refine ⟨fun i => add_nonneg (mul_nonneg hs (hx i)) (mul_nonneg ht (hy i)), fun i => ?_, ?_⟩
    · exact (add_le_add (mul_le_mul_of_nonneg_left (hx' i) hs)
        (mul_le_mul_of_nonneg_left (hy' i) ht)).trans_eq (by simp [hst])
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum]
      exact (add_le_add (mul_le_mul_of_nonneg_left hx'' hs)
        (mul_le_mul_of_nonneg_left hy'' ht)).trans_eq (by simp [hst])
  disagreement_mem := ⟨le_rfl, zero_le_one, by simp⟩
  exists_lt := by
    have hc : (0 : ℝ) < A.card + 1 := by positivity
    refine ⟨fun _ => 1 / (A.card + 1), ⟨fun _ => (one_div_pos.2 hc).le, fun _ => ?_, ?_⟩,
      fun _ => one_div_pos.2 hc⟩
    · exact (div_le_one hc).2 (by simp)
    · rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
      exact (div_le_one hc).2 (by simp)

private theorem budget_isComprehensive (A : Finset N) : (budget A).IsComprehensive :=
  fun _ hx => ⟨hx.1, fun _ hy hyx =>
    ⟨hy, hyx.trans hx.2.1, (Finset.sum_le_sum fun i _ => hyx i).trans hx.2.2⟩⟩

private theorem ext_of {G H : BargainingGame N} (ha : G.alternatives = H.alternatives)
    (hd : G.disagreement = H.disagreement) : G = H := by
  cases G
  cases H
  simp_all

private theorem budget_among [Fintype M] [DecidableEq N] (A : Finset N) (f : M ↪ N) :
    (budget A).among f = budget (Finset.univ.filter fun i => f i ∈ A) := by
  refine ext_of (Set.ext fun y => ⟨?_, fun hy => ?_⟩) rfl
  · rintro ⟨x, ⟨h0, h1, h2⟩, rfl⟩
    refine ⟨fun i => h0 (f i), fun i => h1 (f i), ?_⟩
    rw [← Finset.sum_map _ f x]
    refine (Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => ?_) fun k _ _ => h0 k).trans h2
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 hk
    exact (Finset.mem_filter.1 hi).2
  · refine (mem_among_iff (budget_isComprehensive A) f).2 ?_
    obtain ⟨h0, h1, h2⟩ := hy
    have hext (i : M) := f.injective.extend_apply y (budget A).disagreement i
    have hext' (k : N) (hk : ¬ ∃ i, f i = k) : Function.extend f y (budget A).disagreement k = 0 :=
      Function.extend_apply' _ _ _ hk
    refine ⟨fun k => ?_, fun k => ?_, le_trans (le_of_eq ?_) h2⟩
    · by_cases hk : ∃ i, f i = k
      · obtain ⟨i, rfl⟩ := hk
        exact (h0 i).trans_eq (hext i).symm
      · exact (hext' k hk).ge
    · by_cases hk : ∃ i, f i = k
      · obtain ⟨i, rfl⟩ := hk
        exact (hext i).trans_le (h1 i)
      · exact (hext' k hk).trans_le zero_le_one
    · rw [← Finset.sum_congr rfl fun i _ => hext i,
        ← Finset.sum_map _ f (Function.extend f y (budget A).disagreement)]
      refine (Finset.sum_subset (fun k hk => ?_) fun k hk hk' => hext' k ?_).symm
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 hk
        exact (Finset.mem_filter.1 hi).2
      · rintro ⟨i, rfl⟩
        exact hk' (Finset.mem_map_of_mem f (Finset.mem_filter.2 ⟨Finset.mem_univ i, hk⟩))

/-- Players of the same kind get the same. -/
private theorem budget_apply_eq [Finite N] {φ : BargainingGame N → N → ℝ}
    (hφ : IsAnonymousSolution φ)
    {A : Finset N} {i j : N} (h : i ∈ A ↔ j ∈ A) : φ (budget A) i = φ (budget A) j := by
  classical
  have := Fintype.ofFinite N
  have hA (k : N) : Equiv.swap i j k ∈ A ↔ k ∈ A := by
    by_cases hi : k = i
    · subst hi
      rw [Equiv.swap_apply_left, h]
    by_cases hj : k = j
    · subst hj
      rw [Equiv.swap_apply_right, h]
    rw [Equiv.swap_apply_of_ne_of_ne hi hj]
  have hsame : (budget A).among (Equiv.swap i j).toEmbedding = budget A := by
    rw [budget_among]
    congr 1
    ext k
    simpa using hA k
  have := hφ _ (budget_isComprehensive A) (Equiv.swap i j) i
  rwa [hsame, Equiv.swap_apply_left] at this

private theorem budget_apply_le [Finite N] {φ : BargainingGame N → N → ℝ}
    (hφ : SelectsWeaklyEfficient φ)
    (hφ' : IsAnonymousSolution φ) {A : Finset N} {i : N} (hi : i ∈ A) :
    φ (budget A) i ≤ 1 / A.card := by
  have h := (hφ _ (budget_isComprehensive A)).1.2.2
  rw [Finset.sum_congr rfl fun j hj => budget_apply_eq hφ' (iff_of_true hj hi), Finset.sum_const,
    nsmul_eq_mul] at h
  rw [le_div_iff₀ (Nat.cast_pos.2 (Finset.card_pos.2 ⟨i, hi⟩)), mul_comm]
  exact h

/-- If nobody has to share, then everybody gets 1. -/
private theorem budget_apply_eq_one [Finite N] {φ : BargainingGame N → N → ℝ}
    (hφ : SelectsWeaklyEfficient φ)
    (hφ' : IsAnonymousSolution φ) (i₀ i : N) : φ (budget {i₀}) i = 1 := by
  classical
  -- The set of players with a common budget can be empty here.
  have heq : budget ({i₀} : Finset N) = budget ∅ := by
    refine ext_of (Set.ext fun x => ⟨fun h => ⟨h.1, h.2.1, by simp⟩, fun h => ⟨h.1, h.2.1, ?_⟩⟩) rfl
    rw [Finset.sum_singleton]
    exact h.2.1 i₀
  rw [heq]
  obtain ⟨hmem, he⟩ := hφ _ (budget_isComprehensive (∅ : Finset N))
  refine le_antisymm (hmem.2.1 i) ?_
  by_contra! hlt
  refine he 1 ⟨zero_le_one, le_rfl, by simp⟩ fun j => ?_
  rw [budget_apply_eq hφ' (i := j) (j := i) (by simp)]
  exact hlt

variable [Fintype M] [Fintype N]

private theorem budget_univ_apply {φ : BargainingGame N → N → ℝ} (hφ : SelectsWeaklyEfficient φ)
    (hφ' : IsAnonymousSolution φ) (i : N) :
    φ (budget Finset.univ) i = 1 / Fintype.card N := by
  have hc : (0 : ℝ) < Fintype.card N := Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨i⟩)
  refine le_antisymm (budget_apply_le hφ hφ' (Finset.mem_univ i)) ?_
  by_contra! hlt
  refine (hφ _ (budget_isComprehensive Finset.univ)).2 (fun _ => 1 / (Fintype.card N : ℝ))
    ⟨fun _ => (one_div_pos.2 hc).le, fun _ => ?_, ?_⟩ fun j => ?_
  · rw [Pi.one_apply, div_le_one hc]
    exact_mod_cast Fintype.card_pos_iff.2 ⟨i⟩
  · simp [hc.ne']
  · rwa [budget_apply_eq hφ' (i := j) (j := i) (by simp)]

@[expose] public section

/-- **No guarantee is better than `1 / (n + 1)`.** Two solution concepts, for the first players and
for all players, are weakly efficient and do not depend on names. Then there is a game in which
every first player gains 1 at the beginning, and some first player only gains `1 / (n + 1)` when
`n` new players arrive.

Reference: Thomson, *Cooperative models of bargaining*, in: Handbook of Game Theory 2 (1994),
Theorem 23, after Thomson and Lensberg (1983). -/
theorem exists_gain_le_one_div [Nonempty M] {φ : BargainingGame M → M → ℝ}
    {ψ : BargainingGame N → N → ℝ} (hφ : SelectsWeaklyEfficient φ) (hφ' : IsAnonymousSolution φ)
    (hψ : SelectsWeaklyEfficient ψ) (hψ' : IsAnonymousSolution ψ) (f : M ↪ N) :
    ∃ G : BargainingGame N, G.IsComprehensive ∧ G.disagreement = 0 ∧
      (∀ i, φ (G.among f) i = 1) ∧
      ∃ i, ψ G (f i) ≤ 1 / ((Fintype.card N : ℝ) - Fintype.card M + 1) := by
  classical
  have i₀ := Classical.arbitrary M
  -- One of the first players shares with all new players.
  let A : Finset N := insert (f i₀) (Finset.univ.map f)ᶜ
  have hA (i : M) : f i ∈ A ↔ i = i₀ := by simp [A, f.injective.eq_iff]
  have hcard : (A.card : ℝ) = (Fintype.card N : ℝ) - Fintype.card M + 1 := by
    rw [Finset.card_insert_of_notMem (by simp), Finset.card_compl, Finset.card_map,
      Finset.card_univ, Nat.cast_add, Nat.cast_sub (Fintype.card_le_of_embedding f), Nat.cast_one]
  refine ⟨budget A, budget_isComprehensive A, rfl, fun i => ?_, i₀, ?_⟩
  · rw [budget_among, show (Finset.univ.filter fun i => f i ∈ A) = {i₀} by ext i; simp [hA]]
    exact budget_apply_eq_one hφ hφ' i₀ i
  · rw [← hcard]
    exact budget_apply_le hψ hψ' ((hA i₀).2 rfl)

/-- **The guarantee of the Kalai–Smorodinsky solution is `1 / (n + 1)`** if `n` new players arrive.
This is the smallest ratio of the new gain and the old gain of a first player. By
`exists_gain_le_one_div`, this is the best possible guarantee.

Reference: Thomson, *Cooperative models of bargaining*, in: Handbook of Game Theory 2 (1994),
Theorem 23, after Thomson and Lensberg (1983). -/
theorem isLeast_gain_kalaiSmorodinsky [Nonempty M] (f : M ↪ N) :
    IsLeast {r : ℝ | ∃ G : BargainingGame N, G.IsComprehensive ∧ ∃ i,
      r = (G.kalaiSmorodinsky (f i) - G.disagreement (f i)) /
        ((G.among f).kalaiSmorodinsky i - G.disagreement (f i))}
      (1 / ((Fintype.card N : ℝ) - Fintype.card M + 1)) := by
  have : Nonempty N := ‹Nonempty M›.map f
  constructor
  · obtain ⟨G, hG, hd, h1, i, hi⟩ := exists_gain_le_one_div (φ := kalaiSmorodinsky)
      (ψ := kalaiSmorodinsky) selectsWeaklyEfficient_kalaiSmorodinsky
      isAnonymousSolution_kalaiSmorodinsky selectsWeaklyEfficient_kalaiSmorodinsky
      isAnonymousSolution_kalaiSmorodinsky f
    have h := gain_among_div_le hG f i
    rw [h1, hd, Pi.zero_apply, sub_zero, sub_zero] at h
    exact ⟨G, hG, i, by rw [h1, hd, Pi.zero_apply, sub_zero, sub_zero, div_one, le_antisymm hi h]⟩
  · rintro _ ⟨G, hG, i, rfl⟩
    have hpos : 0 < (G.among f).kalaiSmorodinsky i - G.disagreement (f i) := by
      rw [kalaiSmorodinsky_eq_proportional]
      exact sub_pos.2 (disagreement_lt_proportional (hG.among f)
        (fun i => sub_pos.2 (disagreement_lt_utopia _ i)) i)
    rw [le_div_iff₀ hpos, one_div_mul_eq_div]
    exact gain_among_div_le hG f i

/-! ### The sum of the ratios -/

/-- The Nash solution always chooses an agreement that cannot be improved for everybody. -/
theorem selectsWeaklyEfficient_nashSolution [Nonempty N] :
    SelectsWeaklyEfficient (nashSolution (N := N)) :=
  fun G _ => ⟨G.isNashSolution_nashSolution.1, G.isEfficient_nashSolution.isWeaklyEfficient⟩

/-- The Nash solution does not depend on the names of the players. -/
theorem isAnonymousSolution_nashSolution : IsAnonymousSolution (nashSolution (N := N)) := by
  intro G _ π i
  have h := G.isNashSolution_nashSolution
  have hprod (x : N → ℝ) : (G.among π.toEmbedding).nashProduct (fun i => x (π i)) =
      G.nashProduct x := Equiv.prod_comp π fun i => x i - G.disagreement i
  have : (G.among π.toEmbedding).IsNashSolution fun i => G.nashSolution (π i) := by
    refine ⟨⟨_, h.1, rfl⟩, fun i => h.2.1 (π i), ?_⟩
    rintro _ ⟨y, hy, rfl⟩ hd
    refine (hprod y).trans_le ((h.2.2 y hy fun i => ?_).trans_eq (hprod _).symm)
    have := hd (π.symm i)
    simpa [among] using this
  exact (congrFun (isNashSolution_iff_eq.1 this) i).symm

/-- **The Nash solution and the group of the first players.** Add up the ratios of the new gain and
the old gain over all `m` first players. If `n` new players arrive, then the sum is at least
`m ^ 2 / (m + n)` at the Nash solution.

Reference: Thomson, *Cooperative models of bargaining*, in: Handbook of Game Theory 2 (1994),
Theorem 24, after Thomson (1983), where the bound is misprinted as `n / (n + 1)`. -/
theorem sq_div_le_sum_gain_nashSolution {G : BargainingGame N} (hG : G.IsComprehensive)
    (f : M ↪ N) :
    (Fintype.card M : ℝ) ^ 2 / Fintype.card N ≤
      ∑ i, (G.nashSolution (f i) - G.disagreement (f i)) /
        ((G.among f).nashSolution i - G.disagreement (f i)) := by
  classical
  have hS := (G.among f).isNashSolution_nashSolution
  have hT := G.isNashSolution_nashSolution
  have hs (i : M) : 0 < (G.among f).nashSolution i - G.disagreement (f i) := sub_pos.2 (hS.lt i)
  have ht (k : N) : 0 < G.nashSolution k - G.disagreement k := sub_pos.2 (hT.lt k)
  have h := hT.sum_div_le ((mem_among_iff hG f).1 hS.1)
  have hsum : ∑ i : M, ((G.among f).nashSolution i - G.disagreement (f i)) /
      (G.nashSolution (f i) - G.disagreement (f i)) ≤ Fintype.card N := by
    refine le_trans (le_of_eq ?_) h
    refine Fintype.sum_of_injective f f.injective _ _ (fun k hk => ?_) fun i => ?_
    · rw [Function.extend_apply' _ _ _ hk, sub_self, zero_div]
    · rw [f.injective.extend_apply]
  have hcs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (Finset.univ : Finset M)
    (r := fun _ => (1 : ℝ))
    (f := fun i => (G.nashSolution (f i) - G.disagreement (f i)) /
      ((G.among f).nashSolution i - G.disagreement (f i)))
    (g := fun i => ((G.among f).nashSolution i - G.disagreement (f i)) /
      (G.nashSolution (f i) - G.disagreement (f i)))
    (fun i _ => (div_pos (ht _) (hs i)).le) (fun i _ => (div_pos (hs i) (ht _)).le)
    fun i _ => le_of_eq <| by
      have := (hs i).ne'
      have := (ht (f i)).ne'
      field_simp
  rcases isEmpty_or_nonempty N with hN | hN
  · have := Function.isEmpty f
    simp
  rw [div_le_iff₀ (Nat.cast_pos.2 Fintype.card_pos)]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hcs
  exact hcs.trans (mul_le_mul_of_nonneg_left hsum
    (Finset.sum_nonneg fun i _ => (div_pos (ht _) (hs i)).le))

/-- **No other solution concept is better for the group.** For all solution concepts that are weakly
efficient and do not depend on names, there is a game in which the sum of the ratios is
`m ^ 2 / (m + n)`. Here all players share one budget.

Reference: Thomson, *Cooperative models of bargaining*, in: Handbook of Game Theory 2 (1994),
Theorem 24, after Thomson (1983), with the corrected bound. -/
theorem exists_sum_gain_eq {φ : BargainingGame M → M → ℝ} {ψ : BargainingGame N → N → ℝ}
    (hφ : SelectsWeaklyEfficient φ) (hφ' : IsAnonymousSolution φ)
    (hψ : SelectsWeaklyEfficient ψ) (hψ' : IsAnonymousSolution ψ) (f : M ↪ N) :
    ∃ G : BargainingGame N, G.IsComprehensive ∧ G.disagreement = 0 ∧
      ∑ i, ψ G (f i) / φ (G.among f) i = (Fintype.card M : ℝ) ^ 2 / Fintype.card N := by
  classical
  refine ⟨budget Finset.univ, budget_isComprehensive _, rfl, ?_⟩
  rw [budget_among, show (Finset.univ.filter fun i => f i ∈ (Finset.univ : Finset N)) =
    Finset.univ by simp]
  rw [Finset.sum_congr rfl fun i _ => by
    rw [budget_univ_apply hφ hφ', budget_univ_apply hψ hψ'], Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  rcases isEmpty_or_nonempty M with hM | hM
  · simp
  have hm : (Fintype.card M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  field_simp

end

end Budget

end BargainingGame

end GameTheoryLib
