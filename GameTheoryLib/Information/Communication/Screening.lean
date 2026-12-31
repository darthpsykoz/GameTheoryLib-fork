module

public import GameTheoryLib.Information.Communication.MarketSignalling

import GameTheoryLib.MathlibExtras.StdSimplex
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Buyers who offer contracts to a seller with private knowledge

A seller knows if a good has the low or the high quality. Several buyers do not know it. In a
signalling game, the seller moves first. Here the buyers move first. Each of them offers finitely
many contracts, and a contract is a signal together with a price. Then the seller chooses the best
contract of all buyers, or no contract.

- In an equilibrium, no buyer has a profit, and the outcome is the one of the signalling game with
  the intuitive criterion: the low quality uses no signal, and the high quality uses the smallest
  signal that is not worth imitating.
- An equilibrium exists if and only if no lower signal is better on average in the sense of
  `exists_isScreeningEquilibrium_iff`. If the low quality is rare enough, then there is no
  equilibrium.

All strategies are pure.
-/

namespace GameTheoryLib.SignallingGame

public section

open Convexity MathlibExtras Filter Topology
open scoped NNReal

variable {N : Type*}

/-- The payoff of the seller of type `t`. The choice `none` is no contract, with the payoff zero.
The choice `some (i, s, w)` is the contract of buyer `i` with the signal `s` and the price `w`. -/
@[expose]
def sellerValue (c : Bool → ℝ≥0 → ℝ) (t : Bool) : Option (N × ℝ≥0 × ℝ) → ℝ
  | none => 0
  | some (_, s, w) => w - c t s

/-- The profit of buyer `i` from a good of quality `θ`, if the seller makes the choice `o`. -/
@[expose]
def buyerGain [DecidableEq N] (i : N) (θ : ℝ) : Option (N × ℝ≥0 × ℝ) → ℝ
  | none => 0
  | some (j, _, w) => if j = i then θ - w else 0

/-- The choice is possible if buyer `i` offers the contract. No contract is always possible. -/
@[expose]
def IsOffered (m : N → Finset (ℝ≥0 × ℝ)) : Option (N × ℝ≥0 × ℝ) → Prop
  | none => True
  | some (i, x) => x ∈ m i

/-- The choice `o` is best for the seller of type `t` if the buyers offer the contracts `m`. -/
@[expose]
def IsBestContract (c : Bool → ℝ≥0 → ℝ) (m : N → Finset (ℝ≥0 × ℝ)) (t : Bool)
    (o : Option (N × ℝ≥0 × ℝ)) : Prop :=
  IsOffered m o ∧ ∀ o', IsOffered m o' → sellerValue c t o' ≤ sellerValue c t o

/-- The expected profit of buyer `i`, if the seller of type `t` makes the choice `o t`. -/
@[expose]
noncomputable def buyerProfit [DecidableEq N] (μ : StdSimplex ℝ Bool) (θ : Bool → ℝ)
    (o : Bool → Option (N × ℝ≥0 × ℝ)) (i : N) : ℝ :=
  ∑ t, μ.weights t * buyerGain i (θ t) (o t)

/-- **An equilibrium of the screening game.** The buyers offer the contracts `m`, and the rule `χ`
gives the choice of the seller for all possible offers. The rule always gives a best choice, and no
buyer gains by other offers. This is a subgame-perfect equilibrium in pure strategies.

Reference: Kreps & Sobel, *Signalling*, in *Handbook of Game Theory* 2 (1994), §6. -/
@[expose]
def IsScreeningEquilibrium [DecidableEq N] (μ : StdSimplex ℝ Bool) (θ : Bool → ℝ)
    (c : Bool → ℝ≥0 → ℝ) (m : N → Finset (ℝ≥0 × ℝ))
    (χ : (N → Finset (ℝ≥0 × ℝ)) → Bool → Option (N × ℝ≥0 × ℝ)) : Prop :=
  (∀ m' t, IsBestContract c m' t (χ m' t)) ∧
    ∀ i M, buyerProfit μ θ (χ (Function.update m i M)) i ≤ buyerProfit μ θ (χ m) i

variable [DecidableEq N] {θ : Bool → ℝ} {c : Bool → ℝ≥0 → ℝ} {μ : StdSimplex ℝ Bool} {s₁ : ℝ≥0}
  {m : N → Finset (ℝ≥0 × ℝ)} {χ : (N → Finset (ℝ≥0 × ℝ)) → Bool → Option (N × ℝ≥0 × ℝ)}

private theorem buyerGain_self (i : N) (q : ℝ) (s : ℝ≥0) (w : ℝ) :
    buyerGain i q (some (i, s, w)) = q - w := ite_eq_left rfl

private theorem buyerProfit_eq (o : Bool → Option (N × ℝ≥0 × ℝ)) (i : N) :
    buyerProfit μ θ o i = μ.weights true * buyerGain i (θ true) (o true) +
      μ.weights false * buyerGain i (θ false) (o false) := by
  rw [buyerProfit, Fintype.sum_bool]

private theorem weights_add' (β : StdSimplex ℝ Bool) : β.weights true + β.weights false = 1 := by
  have := iConvexComb_eq_univ_sum β fun _ => (1 : ℝ)
  rw [iConvexComb_const, Fintype.sum_bool, mul_one, mul_one] at this
  exact this.symm

section Deviation

variable (h : IsScreeningEquilibrium μ θ c m χ) (i : N) (M : Finset (ℝ≥0 × ℝ)) (t : Bool)
include h

private theorem value_nonneg : 0 ≤ sellerValue c t (χ m t) := (h.1 m t).2 none trivial

/-- After other offers of buyer `i`, the seller either brings no profit to this buyer, or chooses
the best new contract of this buyer. -/
private theorem deviation_cases :
    (∀ q, buyerGain i q (χ (Function.update m i M) t) = 0) ∨
      ∃ s w, (s, w) ∈ M ∧ χ (Function.update m i M) t = some (i, s, w) ∧
        ∀ s' w', (s', w') ∈ M → w' - c t s' ≤ w - c t s := by
  obtain ⟨h1, h2⟩ := h.1 (Function.update m i M) t
  rcases hχ : χ (Function.update m i M) t with _ | ⟨j, s, w⟩
  · exact Or.inl fun q => rfl
  · rw [hχ] at h1 h2
    by_cases hj : j = i
    · subst hj
      refine Or.inr ⟨s, w, by simpa [IsOffered] using h1, rfl, fun s' w' hx => ?_⟩
      exact h2 (some (j, s', w')) (by simpa [IsOffered] using hx)
    · exact Or.inl fun q => by simp [buyerGain, hj]

/-- A new contract that is better than the old choice attracts the seller. -/
private theorem deviation_attract {s₀ : ℝ≥0} {w₀ : ℝ} (hx : (s₀, w₀) ∈ M)
    (hlt : sellerValue c t (χ m t) < w₀ - c t s₀) :
    ∃ s w, (s, w) ∈ M ∧ χ (Function.update m i M) t = some (i, s, w) ∧
        ∀ s' w', (s', w') ∈ M → w' - c t s' ≤ w - c t s := by
  obtain ⟨h1, h2⟩ := h.1 (Function.update m i M) t
  have h3 := h2 (some (i, s₀, w₀)) (by simpa [IsOffered] using hx)
  have h0 := value_nonneg h t
  rcases hχ : χ (Function.update m i M) t with _ | ⟨j, s, w⟩
  · rw [hχ] at h3
    simp only [sellerValue] at h3 hlt h0
    linarith
  · rw [hχ] at h1 h2 h3
    by_cases hj : j = i
    · subst hj
      refine ⟨s, w, by simpa [IsOffered] using h1, rfl, fun s' w' hx => ?_⟩
      exact h2 (some (j, s', w')) (by simpa [IsOffered] using hx)
    · have := (h.1 m t).2 (some (j, s, w)) (by simpa [IsOffered, hj] using h1)
      simp only [sellerValue] at this h3 hlt
      linarith

/-- If the old choice does not come from buyer `i`, then it is still possible. So the new contracts
do not attract the seller if they are worse. -/
private theorem deviation_keep (hi : ∀ x, χ m t ≠ some (i, x))
    (hM : ∀ s w, (s, w) ∈ M → w - c t s < sellerValue c t (χ m t)) (q : ℝ) :
    buyerGain i q (χ (Function.update m i M) t) = 0 := by
  rcases deviation_cases h i M t with h0 | ⟨s, w, hx, hχ, -⟩
  · exact h0 q
  · have h1 := (h.1 m t).1
    have h2 := (h.1 (Function.update m i M) t).2 (χ m t) (by
      rcases hm : χ m t with _ | ⟨j, x⟩
      · trivial
      · have hj : j ≠ i := by
          rintro rfl
          exact hi x hm
        rw [hm] at h1
        simpa [IsOffered, hj] using h1)
    rw [hχ] at h2
    exact absurd h2 (hM s w hx).not_ge

/-- No buyer has a loss, because it is possible to offer nothing. -/
private theorem buyerProfit_nonneg : 0 ≤ buyerProfit μ θ (χ m) i := by
  refine le_of_eq_of_le ?_ (h.2 i ∅)
  have (t : Bool) (q : ℝ) : buyerGain i q (χ (Function.update m i ∅) t) = 0 := by
    rcases deviation_cases h i ∅ t with h0 | ⟨s, w, hx, -⟩
    · exact h0 q
    · simp at hx
  rw [buyerProfit_eq, this, this, mul_zero, mul_zero, add_zero]

end Deviation

/-- The total profit from one type. -/
private def totalGain (θ : ℝ) : Option (N × ℝ≥0 × ℝ) → ℝ
  | none => 0
  | some (_, _, w) => θ - w

private theorem sum_buyerGain [Fintype N] (q : ℝ) (o : Option (N × ℝ≥0 × ℝ)) :
    ∑ i, buyerGain i q o = totalGain q o := by
  rcases o with _ | ⟨j, s, w⟩ <;> simp [buyerGain, totalGain]

/-- A slightly higher signal for the high quality. The price pays for the higher cost and a little
more. The high quality likes the new contract better, and it is worse for the low quality. -/
private theorem exists_skim (h : IsRegularMarket θ c s₁) (s : ℝ≥0) (w : ℝ) {r : ℝ} (hr : 0 < r) :
    ∃ s' w', w - c true s < w' - c true s' ∧ w' - c false s' < w - c false s ∧ w' < w + r := by
  have hlim : ∀ᶠ s' in 𝓝[>] s, c true s' < c true s + r / 2 :=
    ((h.continuous_cost true).continuousAt.tendsto.eventually_lt_const (by linarith)).filter_mono
      nhdsWithin_le_nhds
  obtain ⟨s', hs', hlt⟩ := (hlim.and self_mem_nhdsWithin).exists
  have hgap := h.strictMono_sub hlt
  simp only at hgap
  let e := min (r / 2) ((c false s' - c true s' - (c false s - c true s)) / 2)
  have he : 0 < e := lt_min (by linarith) (by linarith)
  have he1 : e ≤ r / 2 := min_le_left _ _
  have he2 : e ≤ (c false s' - c true s' - (c false s - c true s)) / 2 := min_le_right _ _
  exact ⟨s', w + (c true s' - c true s) + e, by linarith, by linarith, by linarith⟩

/-- **No buyer has a profit.** Otherwise a buyer could offer a little more for both qualities. -/
theorem IsScreeningEquilibrium.buyerProfit_eq_zero [Finite N] [Nontrivial N]
    (h : IsScreeningEquilibrium μ θ c m χ) (hM : IsRegularMarket θ c s₁)
    (hμ : ∀ t, 0 < μ.weights t) (i : N) : buyerProfit μ θ (χ m) i = 0 := by
  have := Fintype.ofFinite N
  have hnn := fun i => buyerProfit_nonneg h i
  by_contra hne
  have hpos : 0 < buyerProfit μ θ (χ m) i := (hnn i).lt_of_ne' hne
  let Q := μ.weights true * totalGain (θ true) (χ m true) +
    μ.weights false * totalGain (θ false) (χ m false)
  have hQ : ∑ j, buyerProfit μ θ (χ m) j = Q := by
    simp only [buyerProfit_eq, Finset.sum_add_distrib, ← Finset.mul_sum, sum_buyerGain, Q]
  obtain ⟨k, hk⟩ := exists_ne i
  have hlt : buyerProfit μ θ (χ m) k < Q := by
    rw [← hQ, ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
    have := Finset.single_le_sum (f := fun j => buyerProfit μ θ (χ m) j) (fun j _ => hnn j)
      (Finset.mem_erase.2 ⟨hk.symm, Finset.mem_univ i⟩)
    linarith
  let r := Q - buyerProfit μ θ (χ m) k
  have hr : 0 < r := sub_pos.2 hlt
  have hsum := weights_add' μ
  have hq := hμ true
  have hp := hμ false
  have hθ := hM.quality_lt
  have hdev := fun M => h.2 k M
  simp only [buyerProfit_eq (χ (Function.update m k _))] at hdev
  have hrQ : Q - r = buyerProfit μ θ (χ m) k := by simp only [r]; ring
  rcases hH : χ m true with _ | ⟨jH, sH, wH⟩
  · rcases hL : χ m false with _ | ⟨jL, sL, wL⟩
    · simp only [Q, hH, hL, totalGain] at hr hQ hlt
      linarith [hnn k]
    · -- Only the low quality is sold.
      have hQ' : Q = μ.weights false * (θ false - wL) := by simp [Q, hH, hL, totalGain]
      have hw : 0 < θ false - wL := by
        refine pos_of_mul_pos_right (a := μ.weights false) ?_ hp.le
        rw [← hQ']
        linarith [hnn k]
      let e := min (r / 2) ((θ false - wL) / 2)
      have he : 0 < e := lt_min (by linarith) (by linarith)
      have he1 : e ≤ r / 2 := min_le_left _ _
      have he2 : e ≤ (θ false - wL) / 2 := min_le_right _ _
      have hd := hdev {(sL, wL + e)}
      obtain ⟨s, w, hx, hχ, -⟩ := deviation_attract h k {(sL, wL + e)} false (s₀ := sL)
        (w₀ := wL + e) (Finset.mem_singleton_self _) (by rw [hL]; simp only [sellerValue]; linarith)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Finset.mem_singleton.1 hx)
      have h1 : 0 ≤ buyerGain k (θ true) (χ (Function.update m k {(s, wL + e)}) true) := by
        rcases deviation_cases h k {(s, wL + e)} true with h0 | ⟨s', w', hx', hχ', -⟩
        · rw [h0]
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Finset.mem_singleton.1 hx')
          rw [hχ']
          simp only [buyerGain_self]
          linarith
      rw [hχ] at hd
      simp only [buyerGain_self] at hd
      have h2 := mul_nonneg hq.le h1
      have h3 : μ.weights false * e ≤ e := by nlinarith
      nlinarith
  · -- The high quality is sold.
    obtain ⟨s', w', h1, h2, h3⟩ := exists_skim hM sH wH (half_pos hr)
    have hvH : sellerValue c true (χ m true) = wH - c true sH := by rw [hH]; rfl
    have hoH : IsOffered m (some (jH, sH, wH)) := hH ▸ (h.1 m true).1
    have hLH : wH - c false sH ≤ sellerValue c false (χ m false) := (h.1 m false).2 _ hoH
    rcases hL : χ m false with _ | ⟨jL, sL, wL⟩
    · have hd := hdev {(s', w')}
      obtain ⟨s, w, hx, hχ, -⟩ := deviation_attract h k {(s', w')} true
        (Finset.mem_singleton_self _) (by rw [hvH]; exact h1)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Finset.mem_singleton.1 hx)
      rw [hχ, deviation_keep h k {(s, w)} false (by simp [hL]) (fun s'' w'' hx' => by
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Finset.mem_singleton.1 hx')
        exact h2.trans_le hLH)] at hd
      have hQ' : Q = μ.weights true * (θ true - wH) := by simp [Q, hH, hL, totalGain]
      simp only [buyerGain_self] at hd
      nlinarith
    · have hQ' : Q = μ.weights true * (θ true - wH) + μ.weights false * (θ false - wL) := by
        simp [Q, hH, hL, totalGain]
      have hvL : sellerValue c false (χ m false) = wL - c false sL := by rw [hL]; rfl
      rw [hvL] at hLH
      have hoL : IsOffered m (some (jL, sL, wL)) := hL ▸ (h.1 m false).1
      have hHL := (h.1 m true).2 _ hoL
      rw [hvH] at hHL
      simp only [sellerValue] at hHL
      let e := min (r / 4) ((w' - c true s' - (wH - c true sH)) / 2)
      have he : 0 < e := lt_min (by linarith) (by linarith)
      have he1 : e ≤ r / 4 := min_le_left _ _
      have he2 : e ≤ (w' - c true s' - (wH - c true sH)) / 2 := min_le_right _ _
      have hd := hdev {(sL, wL + e), (s', w')}
      obtain ⟨s, w, hx, hχ, hmax⟩ := deviation_attract h k {(sL, wL + e), (s', w')} false
        (s₀ := sL) (w₀ := wL + e) (by simp) (by rw [hvL]; linarith)
      obtain ⟨u, v, hy, hψ, hmax'⟩ := deviation_attract h k {(sL, wL + e), (s', w')} true
        (s₀ := s') (w₀ := w') (by simp) (by rw [hvH]; exact h1)
      have hwL : w = wL + e := by
        have := hmax sL (wL + e) (by simp)
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hx
        rcases hx with hx | hx
        · exact hx.2
        · rw [hx.1, hx.2] at this
          linarith
      have hwH : v = w' := by
        have := hmax' s' w' (by simp)
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hy
        rcases hy with hy | hy
        · rw [hy.1, hy.2] at this
          linarith
        · exact hy.2
      rw [hχ, hψ, hwL, hwH] at hd
      simp only [buyerGain_self] at hd
      nlinarith

/-- **Only one outcome is possible.** Let both qualities have a positive probability, and let a good
of low quality without a signal be worth more than its cost. In each equilibrium of the screening
game, the low quality uses no signal and gets the price `θ false`, and the high quality uses the
signal `s₁` and gets the price `θ true`.

Reference: Kreps & Sobel, *Signalling*, in *Handbook of Game Theory* 2 (1994), §6. -/
theorem IsScreeningEquilibrium.exists_choice_eq [Finite N] [Nontrivial N]
    (h : IsScreeningEquilibrium μ θ c m χ) (hM : IsRegularMarket θ c s₁)
    (hμ : ∀ t, 0 < μ.weights t) (hpart : ∀ t, c t 0 < θ false) :
    ∃ i j, χ m false = some (i, 0, θ false) ∧ χ m true = some (j, s₁, θ true) := by
  have := Fintype.ofFinite N
  have hzero := h.buyerProfit_eq_zero hM hμ
  have hq := hμ true
  have hp := hμ false
  have hθ := hM.quality_lt
  have hdev (k : N) (M : Finset (ℝ≥0 × ℝ)) := (h.2 k M).trans_eq (hzero k)
  simp only [buyerProfit_eq] at hdev
  -- Each quality gets at least the low price without a signal.
  have hge (t : Bool) : θ false - c t 0 ≤ sellerValue c t (χ m t) := by
    by_contra! hlt
    obtain ⟨w, hw1, hw2⟩ := exists_between (lt_sub_iff_add_lt.1 hlt)
    obtain ⟨k, -⟩ := exists_pair_ne N
    have hd := hdev k {(0, w)}
    have hgain (t' : Bool) :
        0 ≤ buyerGain k (θ t') (χ (Function.update m k {(0, w)}) t') := by
      rcases deviation_cases h k {(0, w)} t' with h0 | ⟨s', w', hx', hχ', -⟩
      · rw [h0]
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Finset.mem_singleton.1 hx')
        rw [hχ']
        simp only [buyerGain_self]
        cases t' <;> linarith
    have hpos : 0 < buyerGain k (θ t) (χ (Function.update m k {(0, w)}) t) := by
      obtain ⟨s', w', hx', hχ', -⟩ := deviation_attract h k {(0, w)} t
        (Finset.mem_singleton_self _) (by linarith)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Finset.mem_singleton.1 hx')
      rw [hχ']
      simp only [buyerGain_self]
      cases t <;> linarith
    have h1 := mul_nonneg hq.le (hgain true)
    have h2 := mul_nonneg hp.le (hgain false)
    cases t
    · linarith [mul_pos hp hpos]
    · linarith [mul_pos hq hpos]
  obtain ⟨jL, sL, wL, hL⟩ : ∃ j s w, χ m false = some (j, s, w) := by
    rcases hL : χ m false with _ | ⟨j, s, w⟩
    · have := hge false
      rw [hL] at this
      simp only [sellerValue] at this
      linarith [hpart false]
    · exact ⟨j, s, w, rfl⟩
  obtain ⟨jH, sH, wH, hH⟩ : ∃ j s w, χ m true = some (j, s, w) := by
    rcases hH : χ m true with _ | ⟨j, s, w⟩
    · have := hge true
      rw [hH] at this
      simp only [sellerValue] at this
      linarith [hpart true]
    · exact ⟨j, s, w, rfl⟩
  have hvL : sellerValue c false (χ m false) = wL - c false sL := by rw [hL]; rfl
  have hvH : sellerValue c true (χ m true) = wH - c true sH := by rw [hH]; rfl
  have hoH : IsOffered m (some (jH, sH, wH)) := hH ▸ (h.1 m true).1
  have hLH := (h.1 m false).2 _ hoH
  have hge' := hge false
  rw [hvL] at hLH hge'
  simp only [sellerValue] at hLH
  have hsum : μ.weights true * (θ true - wH) + μ.weights false * (θ false - wL) = 0 := by
    have : ∑ j, buyerProfit μ θ (χ m) j = 0 := Finset.sum_eq_zero fun j _ => hzero j
    simpa only [buyerProfit_eq, Finset.sum_add_distrib, ← Finset.mul_sum, sum_buyerGain, hH, hL,
      totalGain] using this
  have hcL := (hM.strictMono_cost false).monotone (zero_le : 0 ≤ sL)
  -- A buyer who does not have the low quality can attract only the high quality.
  obtain ⟨k, hk⟩ := exists_ne jL
  have hk' : ∀ x, χ m false ≠ some (k, x) := fun x hx => by
    rw [hL] at hx
    exact hk (Prod.mk.inj (Option.some.inj hx)).1.symm
  have hskim (s : ℝ≥0) (w : ℝ) (h1 : wH - c true sH < w - c true s)
      (h2 : w - c false s < wL - c false sL) : θ true ≤ w := by
    have hd := hdev k {(s, w)}
    obtain ⟨s', w', hx, hχ, -⟩ := deviation_attract h k {(s, w)} true
      (Finset.mem_singleton_self _) (by rw [hvH]; exact h1)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Finset.mem_singleton.1 hx)
    rw [hχ, deviation_keep h k {(s', w')} false hk' (fun s'' w'' hx' => by
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Finset.mem_singleton.1 hx')
      rw [hvL]
      exact h2)] at hd
    simp only [buyerGain_self, mul_zero, add_zero] at hd
    have := nonpos_of_mul_nonpos_right hd hq
    linarith
  have hwH : θ true ≤ wH := by
    by_contra! hlt
    obtain ⟨s', w', h1, h2, h3⟩ := exists_skim hM sH wH (sub_pos.2 hlt)
    have := hskim s' w' h1 (h2.trans_le hLH)
    linarith
  have hwL : wL = θ false := by
    have h1 : θ false ≤ wL := by linarith
    have h2 := mul_nonneg hq.le (sub_nonneg.2 hwH)
    have h3 : μ.weights false * (wL - θ false) ≤ 0 := by linarith
    have := nonpos_of_mul_nonpos_right h3 hp
    linarith
  subst hwL
  have hwH' : wH = θ true := by
    rw [sub_self, mul_zero, add_zero] at hsum
    linarith [(mul_eq_zero.1 hsum).resolve_left hq.ne']
  subst hwH'
  have hsL : sL = 0 := le_antisymm ((hM.strictMono_cost false).le_iff_le.1 (by linarith))
    (zero_le : 0 ≤ sL)
  subst hsL
  have hsH : s₁ ≤ sH := (hM.strictMono_cost false).le_iff_le.1 (by linarith [hM.cost_eq])
  refine ⟨jL, jH, hL, ?_⟩
  rcases hsH.eq_or_lt with rfl | hlt
  · exact hH
  · exfalso
    obtain ⟨s, hs1, hs2⟩ := exists_between hlt
    have h1 := hM.strictMono_cost true hs2
    have h2 := hM.strictMono_cost false hs1
    have h3 := hM.cost_eq
    have := hskim s (θ true - (c true sH - c true s) / 2) (by linarith) (by linarith)
    linarith

omit [DecidableEq N] in
/-- The best choice of the seller. If the contract `(e t)` is among the best ones, then the seller
chooses it. -/
private theorem exists_rule [Finite N] (c : Bool → ℝ≥0 → ℝ) (e : Bool → ℝ≥0 × ℝ) :
    ∃ χ : (N → Finset (ℝ≥0 × ℝ)) → Bool → Option (N × ℝ≥0 × ℝ), ∀ m t,
      IsBestContract c m t (χ m t) ∧
        ∀ i, IsBestContract c m t (some (i, e t)) → ∃ j, χ m t = some (j, e t) := by
  classical
  have := Fintype.ofFinite N
  have hbest (m : N → Finset (ℝ≥0 × ℝ)) (t : Bool) : ∃ o, IsBestContract c m t o := by
    let F : Finset (Option (N × ℝ≥0 × ℝ)) := insert none
      (Finset.univ.biUnion fun i => (m i).image fun x => some (i, x))
    have hF (o : Option (N × ℝ≥0 × ℝ)) : o ∈ F ↔ IsOffered m o := by
      rcases o with _ | ⟨i, x⟩ <;> simp [F, IsOffered]
    obtain ⟨o, ho, hmax⟩ := F.exists_max_image (sellerValue c t) ⟨none, by simp [F]⟩
    exact ⟨o, (hF o).1 ho, fun o' ho' => hmax o' ((hF o').2 ho')⟩
  have (m : N → Finset (ℝ≥0 × ℝ)) (t : Bool) : ∃ o, IsBestContract c m t o ∧
      ∀ i, IsBestContract c m t (some (i, e t)) → ∃ j, o = some (j, e t) := by
    by_cases h : ∃ i, IsBestContract c m t (some (i, e t))
    · obtain ⟨i, hi⟩ := h
      exact ⟨_, hi, fun _ _ => ⟨i, rfl⟩⟩
    · obtain ⟨o, ho⟩ := hbest m t
      exact ⟨o, ho, fun i hi => absurd ⟨i, hi⟩ h⟩
  choose χ hχ using this
  exact ⟨χ, hχ⟩

/-- **When does an equilibrium exist?** Let `p` be the probability of the low quality. An
equilibrium of the screening game exists if and only if the number `p * c false s - c true s` is not
larger for a signal `s ≤ s₁` than for the signal `s₁`. Otherwise a buyer can offer two contracts,
with a loss for the low quality and a larger profit for the high quality.

Reference: Kreps & Sobel, *Signalling*, in *Handbook of Game Theory* 2 (1994), §6, for the claim
that the separating outcome is often not an equilibrium. -/
theorem exists_isScreeningEquilibrium_iff [Finite N] [Nontrivial N] (hM : IsRegularMarket θ c s₁)
    (hμ : ∀ t, 0 < μ.weights t) (hpart : ∀ t, c t 0 < θ false) :
    (∃ (m : N → Finset (ℝ≥0 × ℝ)) (χ : _), IsScreeningEquilibrium μ θ c m χ) ↔
      ∀ s ≤ s₁, μ.weights false * c false s - c true s ≤
        μ.weights false * c false s₁ - c true s₁ := by
  classical
  have := Fintype.ofFinite N
  have hq := hμ true
  have hp := hμ false
  have hpq := weights_add' μ
  have hθ := hM.quality_lt
  have hcost := hM.cost_eq
  constructor
  · rintro ⟨m, χ, h⟩ s hs
    obtain ⟨i, j, hL, hH⟩ := h.exists_choice_eq hM hμ hpart
    have hzero := h.buyerProfit_eq_zero hM hμ
    by_contra! hlt
    have hs' : s < s₁ := hs.lt_of_ne (by rintro rfl; exact hlt.false)
    have hcs := hM.strictMono_cost false hs'
    have hvL : sellerValue c false (χ m false) = θ false - c false 0 := by rw [hL]; rfl
    have hvH : sellerValue c true (χ m true) = θ true - c true s₁ := by rw [hH]; rfl
    -- The buyer pays `x` more for the low quality. The numbers `e` give strict inequalities.
    let y := μ.weights true * (c false s₁ - c false s)
    have hy : 0 < y := mul_pos hq (by linarith)
    let e := min (y / 2) ((μ.weights false * c false s - c true s -
      (μ.weights false * c false s₁ - c true s₁)) / 4)
    have he : 0 < e := lt_min (by linarith) (by linarith)
    have he1 : e ≤ y / 2 := min_le_left _ _
    have he2 : e ≤ (μ.weights false * c false s - c true s -
      (μ.weights false * c false s₁ - c true s₁)) / 4 := min_le_right _ _
    let x := y - e
    let w := θ false + x + (c false s - c false 0) - e
    let M : Finset (ℝ≥0 × ℝ) := {(0, θ false + x), (s, w)}
    have hd := (h.2 i M).trans_eq (hzero i)
    rw [buyerProfit_eq] at hd
    obtain ⟨s', w', hx, hχ, hmax⟩ := deviation_attract h i M false (s₀ := 0)
      (w₀ := θ false + x) (by simp [M]) (by rw [hvL]; simp only [x]; linarith)
    have hyq : y = μ.weights true * (θ true - θ false - (c false s - c false 0)) := by
      simp only [y, hcost]
      ring
    have hyH : θ true - c true s₁ < w - c true s := by
      have : μ.weights true = 1 - μ.weights false := by linarith
      have e1 : y = c false s₁ - c false s - μ.weights false * c false s₁ +
          μ.weights false * c false s := by
        simp only [y, this]
        ring
      simp only [w, x]
      linarith
    obtain ⟨u, v, hy', hψ, -⟩ := deviation_attract h i M true (s₀ := s) (w₀ := w) (by simp [M])
      (by rw [hvH]; exact hyH)
    have hwL : w' = θ false + x := by
      have := hmax 0 (θ false + x) (by simp [M])
      simp only [M, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hx
      rcases hx with hx | hx
      · exact hx.2
      · rw [hx.1, hx.2] at this
        simp only [w] at this
        linarith
    have hwH : v ≤ θ false + x + (c false s - c false 0) := by
      have hc0 := (hM.strictMono_cost false).monotone (zero_le : 0 ≤ s)
      simp only [M, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hy'
      rcases hy' with hy' | hy'
      · rw [hy'.2]
        linarith
      · rw [hy'.2]
        simp only [w]
        linarith
    rw [hχ, hψ, hwL] at hd
    simp only [buyerGain_self] at hd
    have h1 := mul_le_mul_of_nonneg_left hwH hq.le
    have h2 : μ.weights true * x + μ.weights false * x = x := by rw [← add_mul, hpq, one_mul]
    simp only [x] at h1 h2 hd
    linarith
  · intro hcond
    let e (t : Bool) : ℝ≥0 × ℝ := if t then (s₁, θ true) else (0, θ false)
    obtain ⟨χ, hχ⟩ := exists_rule (N := N) c e
    let m : N → Finset (ℝ≥0 × ℝ) := fun _ => {e false, e true}
    have hgain := hM.strictMono_sub
    have hpos : 0 < s₁ := (hM.strictMono_cost false).lt_iff_lt.1 (by linarith)
    have hgap := hgain hpos
    simp only at hgap
    have hc1 := hM.strictMono_cost true hpos
    -- The standard contracts are best if there are no others.
    have hstd (i : N) (t : Bool) : IsBestContract c m t (some (i, e t)) := by
      refine ⟨by cases t <;> simp [IsOffered, m], fun o ho => ?_⟩
      rcases o with _ | ⟨j, s, w⟩
      · have := hpart t
        cases t <;> simp only [sellerValue, e, Bool.false_eq_true, ite_true, ite_false] <;> linarith
      · simp only [IsOffered, m, e, Bool.false_eq_true, ite_true, ite_false, Finset.mem_insert,
          Finset.mem_singleton, Prod.mk.injEq] at ho
        rcases ho with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases t <;>
          simp only [sellerValue, e, Bool.false_eq_true, ite_true, ite_false] <;> linarith
    refine ⟨m, χ, fun m' t => (hχ m' t).1, fun i M => ?_⟩
    have hzero : buyerProfit μ θ (χ m) i = 0 := by
      have (t : Bool) : buyerGain i (θ t) (χ m t) = 0 := by
        obtain ⟨j, hj⟩ := (hχ m t).2 i (hstd i t)
        rw [hj]
        cases t <;> simp [buyerGain, e]
      rw [buyerProfit_eq, this, this, mul_zero, mul_zero, add_zero]
    rw [hzero, buyerProfit_eq]
    obtain ⟨k, hk⟩ := exists_ne i
    let v (t : Bool) := sellerValue c t (χ (Function.update m i M) t)
    have hof (t t' : Bool) : IsOffered (Function.update m i M) (some (k, e t')) := by
      cases t' <;> simp [IsOffered, hk, m]
    have hv (t : Bool) : sellerValue c t (some (k, e t)) ≤ v t := (hχ _ t).1.2 _ (hof t t)
    have hvL : θ false - c false 0 ≤ v false := hv false
    have hvH : θ true - c true s₁ ≤ v true := hv true
    -- A buyer only has a profit if the seller gets strictly more than before.
    have hcase (t : Bool) : buyerGain i (θ t) (χ (Function.update m i M) t) = 0 ∨
        ∃ s w, χ (Function.update m i M) t = some (i, s, w) ∧
          sellerValue c t (some (k, e t)) < w - c t s := by
      rcases (hv t).eq_or_lt with heq | hlt
      · obtain ⟨j, hj⟩ := (hχ (Function.update m i M) t).2 k
          ⟨hof t t, fun o ho => heq ▸ (hχ _ t).1.2 o ho⟩
        left
        rw [hj]
        cases t <;> simp [buyerGain, e]
      · rcases ho : χ (Function.update m i M) t with _ | ⟨j, s, w⟩
        · exact Or.inl rfl
        · by_cases hj : j = i
          · subst hj
            exact Or.inr ⟨s, w, rfl, by simpa [v, ho, sellerValue] using hlt⟩
          · exact Or.inl (by simp [buyerGain, hj])
    -- The loss for the low quality.
    have hlow : buyerGain i (θ false) (χ (Function.update m i M) false) ≤
        θ false - c false 0 - v false := by
      rcases ho : χ (Function.update m i M) false with _ | ⟨j, s, w⟩
      · have : v false = 0 := by simp only [v, ho, sellerValue]
        have := hpart false
        linarith
      · have hvw : v false = w - c false s := by simp only [v, ho, sellerValue]
        by_cases hj : j = i
        · have := (hM.strictMono_cost false).monotone (zero_le : 0 ≤ s)
          simp only [buyerGain, hj, ite_true]
          linarith
        · have h1 := (hχ (Function.update m i M) false).1.1
          rw [ho] at h1
          have h2 := (hstd i false).2 (some (j, s, w)) (by simpa [IsOffered, hj, m] using h1)
          simp only [sellerValue, e, Bool.false_eq_true, ite_false] at h2
          simp only [buyerGain, hj, ite_false]
          linarith
    have h1 := mul_le_mul_of_nonneg_left hlow hp.le
    have h2 := mul_nonneg hp.le (sub_nonneg.2 hvL)
    rcases hcase true with h0 | ⟨s, w, ho, hlt⟩
    · rw [h0]
      linarith
    · have hin : IsOffered (Function.update m i M) (some (i, s, w)) := ho ▸ (hχ _ true).1.1
      have h3 : w - c false s ≤ v false := (hχ _ false).1.2 _ hin
      rw [ho]
      simp only [sellerValue, e, ite_true] at hlt
      simp only [buyerGain_self]
      rcases le_total s₁ s with hs | hs
      · have h4 := (hM.strictMono_cost true).monotone hs
        have h5 := mul_nonneg hq.le (show 0 ≤ w - θ true by linarith)
        linarith
      · have h4 := hcond s hs
        have h5 := mul_le_mul_of_nonneg_left h3 hp.le
        have h6 : μ.weights true * w + μ.weights false * w = w := by rw [← add_mul, hpq, one_mul]
        have h7 : μ.weights true * θ true + μ.weights false * θ true = θ true := by
          rw [← add_mul, hpq, one_mul]
        have h8 : μ.weights false * c false s₁ = μ.weights false * c false 0 +
            μ.weights false * (θ true - θ false) := by rw [hcost, mul_add]
        linarith

/-- **No equilibrium if the low quality is rare.** Let the signal `s₁` cost the high quality more
than the difference between the best price and the expected quality. Then a buyer can offer one
contract without a signal to both qualities, and there is no equilibrium. -/
theorem not_exists_isScreeningEquilibrium [Finite N] [Nontrivial N] (hM : IsRegularMarket θ c s₁)
    (hμ : ∀ t, 0 < μ.weights t) (hpart : ∀ t, c t 0 < θ false)
    (hrare : μ.weights false * (θ true - θ false) < c true s₁ - c true 0) :
    ¬ ∃ (m : N → Finset (ℝ≥0 × ℝ)) (χ : _), IsScreeningEquilibrium μ θ c m χ := by
  rw [exists_isScreeningEquilibrium_iff hM hμ hpart]
  intro h
  have := h 0 (zero_le : 0 ≤ s₁)
  rw [hM.cost_eq] at this
  linarith

end

end GameTheoryLib.SignallingGame
