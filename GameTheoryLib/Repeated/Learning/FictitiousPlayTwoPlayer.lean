module

public import GameTheoryLib.NormalForm.Decomposition.Bimatrix
public import GameTheoryLib.Repeated.Learning.FictitiousPlay
public import GameTheoryLib.Repeated.Learning.FictitiousPlayZeroSum

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Fictitious play in two-player and 2×2 games

Two-player fictitious play satisfies the improvement principle of Monderer & Sela under the
stay-on-best-response tie-breaking rule: whenever a player switches action, the new action
strictly improves their payoff against the opponent's last action. In an identical-payoff
two-player game, avoiding simultaneous switches therefore forces the play to settle at a pure
Nash equilibrium.

For 2×2 games, every nondegenerate game (with nonzero diagonal payoff differences for both
players) is best-response equivalent in mixed strategies either to an identical-payoff game
or to a zero-sum game. By Robinson's theorem, all finite zero-sum games have the fictitious play
property. This yields Miyasawa's theorem for all nondegenerate 2×2 games.
-/

namespace GameTheoryLib.TwoPlayerGame

public section

open Convexity Filter Finset Function MathlibExtras NoRegret StrategicGame Topology TwoPlayer

section General

variable {A B : Type u} [Fintype A] [Fintype B] (G : TwoPlayerGame A B ℝ)

/-- Expected payoff of the row player in a two-player game. -/
theorem expectedPayoff_row (μ : G.toStrategicGame.mixedExtension.Profile) :
    G.toStrategicGame.expectedPayoff μ .row =
      ∑ a : A, ∑ b : B, (μ .row).weights a * (μ .col).weights b * G.payoff₁ a b := by
  let _ : ∀ j, Fintype (G.toStrategicGame.strategy j) := fun j => by cases j <;> assumption
  have he : Function.Bijective fun p : A × B => G.profile p.1 p.2 :=
    ⟨fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h => Prod.ext (congrFun h .row) (congrFun h .col),
      fun σ => ⟨(σ .row, σ .col), funext fun i => by cases i <;> rfl⟩⟩
  rw [G.toStrategicGame.expectedPayoff_eq_sum]
  refine (Fintype.sum_bijective _ he _ _ fun _ => rfl).symm.trans ?_
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  have hprod : (∏ j : TwoPlayer, (μ j).weights (G.profile a b j)) =
      (μ .row).weights a * (μ .col).weights b := by
    change ∏ j ∈ ({row, col} : Finset TwoPlayer), _ = _
    simp
  rw [hprod]
  rfl

/-- Expected payoff of the column player in a two-player game. -/
theorem expectedPayoff_col (μ : G.toStrategicGame.mixedExtension.Profile) :
    G.toStrategicGame.expectedPayoff μ .col =
      ∑ a : A, ∑ b : B, (μ .row).weights a * (μ .col).weights b * G.payoff₂ a b := by
  let _ : ∀ j, Fintype (G.toStrategicGame.strategy j) := fun j => by cases j <;> assumption
  have he : Function.Bijective fun p : A × B => G.profile p.1 p.2 :=
    ⟨fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h => Prod.ext (congrFun h .row) (congrFun h .col),
      fun σ => ⟨(σ .row, σ .col), funext fun i => by cases i <;> rfl⟩⟩
  rw [G.toStrategicGame.expectedPayoff_eq_sum]
  refine (Fintype.sum_bijective _ he _ _ fun _ => rfl).symm.trans ?_
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  have hprod : (∏ j : TwoPlayer, (μ j).weights (G.profile a b j)) =
      (μ .row).weights a * (μ .col).weights b := by
    change ∏ j ∈ ({row, col} : Finset TwoPlayer), _ = _
    simp
  rw [hprod]
  rfl

private theorem iConvexComb_eq_sum_univ {ι : Type*} [Fintype ι] (p : StdSimplex ℝ ι) (f : ι → ℝ) :
    p.iConvexComb f = ∑ x : ι, p.weights x * f x := by
  rw [iConvexComb_eq_sum]
  change p.weights.sum (fun i r => r • f i) = _
  rw [Finsupp.sum_fintype _ _ (fun x => zero_smul ℝ (f x))]
  simp [smul_eq_mul]

end General

section Deviations

variable {A B : Type u} (G : TwoPlayerGame A B ℝ)

/-- Row's expected payoff from playing pure action `a` against mixed beliefs `μ`. -/
theorem expectedPayoff_deviate_row (μ : G.toStrategicGame.mixedExtension.Profile) (a : A) :
    G.toStrategicGame.expectedPayoff (deviate μ .row (.single a)) .row =
      (μ .col : StdSimplex ℝ B).iConvexComb (G.payoff₁ a) :=
  (G.toStrategicGame.iConvexComb_independentProduct_deviate μ .row a).symm.trans
    (iConvexComb_independentProduct_apply μ TwoPlayer.col (G.payoff₁ a))

/-- Column's expected payoff from playing pure action `b` against mixed beliefs `μ`. -/
theorem expectedPayoff_deviate_col (μ : G.toStrategicGame.mixedExtension.Profile) (b : B) :
    G.toStrategicGame.expectedPayoff (deviate μ .col (.single b)) .col =
      (μ .row : StdSimplex ℝ A).iConvexComb fun a => G.payoff₂ a b :=
  (G.toStrategicGame.iConvexComb_independentProduct_deviate μ .col b).symm.trans
    (iConvexComb_independentProduct_apply μ TwoPlayer.row fun a => G.payoff₂ a b)

/-- Row's expected payoff from pure action `a` against the empirical beliefs after round `t`. -/
theorem expectedPayoff_beliefs_row (s : ℕ → G.toStrategicGame.Profile) (t : ℕ) (a : A) :
    G.toStrategicGame.expectedPayoff
        (deviate (G.toStrategicGame.beliefs s t) .row (.single a)) .row =
      (∑ k ∈ range (t + 1), G.payoff₁ a (s k .col)) / ((t : ℝ) + 1) := by
  rw [G.expectedPayoff_deviate_row]
  let c : ℕ → B := fun k => s k .col
  change (empirical (Nat.succ_pos t) fun k => StdSimplex.single (R := ℝ) (c k)).iConvexComb
      (G.payoff₁ a) = _
  rw [iConvexComb_empirical]
  simp_rw [iConvexComb_single]
  push_cast
  rfl

/-- Column's expected payoff from pure action `b` against the empirical beliefs after round `t`. -/
theorem expectedPayoff_beliefs_col (s : ℕ → G.toStrategicGame.Profile) (t : ℕ) (b : B) :
    G.toStrategicGame.expectedPayoff
        (deviate (G.toStrategicGame.beliefs s t) .col (.single b)) .col =
      (∑ k ∈ range (t + 1), G.payoff₂ (s k .row) b) / ((t : ℝ) + 1) := by
  rw [G.expectedPayoff_deviate_col]
  let r : ℕ → A := fun k => s k .row
  change (empirical (Nat.succ_pos t) fun k => StdSimplex.single (R := ℝ) (r k)).iConvexComb
      (fun a => G.payoff₂ a b) = _
  rw [iConvexComb_empirical]
  simp_rw [iConvexComb_single]
  push_cast
  rfl

/-- In a fictitious play of a two-player game, each new action is best against the list of the past
actions of the other player. The sets of actions can be infinite. -/
theorem isFictitiousPlay_iff_sum_le {s : ℕ → G.toStrategicGame.Profile} :
    G.toStrategicGame.IsFictitiousPlay s ↔ ∀ t,
      (∀ a : A, ∑ k ∈ range (t + 1), G.payoff₁ a (s k .col) ≤
        ∑ k ∈ range (t + 1), G.payoff₁ (s (t + 1) .row) (s k .col)) ∧
      ∀ b : B, ∑ k ∈ range (t + 1), G.payoff₂ (s k .row) b ≤
        ∑ k ∈ range (t + 1), G.payoff₂ (s k .row) (s (t + 1) .col) := by
  have hr (t : ℕ) (a : A) := G.expectedPayoff_beliefs_row s t a
  have hc (t : ℕ) (b : B) := G.expectedPayoff_beliefs_col s t b
  rw [isFictitiousPlay_iff]
  refine forall_congr' fun t => ⟨fun h => ⟨fun a => ?_, fun b => ?_⟩, fun h i => ?_⟩
  · have := ((hr t a).symm.trans_le (h .row a)).trans_eq (hr t (s (t + 1) .row))
    rwa [div_le_div_iff_of_pos_right (by positivity)] at this
  · have := ((hc t b).symm.trans_le (h .col b)).trans_eq (hc t (s (t + 1) .col))
    rwa [div_le_div_iff_of_pos_right (by positivity)] at this
  · cases i with
    | row => exact fun a => ((hr t a).trans_le (div_le_div_of_nonneg_right (h.1 a)
        (by positivity))).trans_eq (hr t (s (t + 1) .row)).symm
    | col => exact fun b => ((hc t b).trans_le (div_le_div_of_nonneg_right (h.2 b)
        (by positivity))).trans_eq (hc t (s (t + 1) .col)).symm

/-- Two-player improvement principle (row player): under Footnote 6's tie-breaking rule,
whenever the row player switches to a new pure action, it strictly improves their payoff
against the column player's last action.

Reference: Monderer & Shapley, *Fictitious Play Property for Games with Identical
Interests* (1996), §2, Remark 3. -/
theorem payoff₁_lt_of_switch {s : ℕ → G.toStrategicGame.Profile}
    (hs : G.toStrategicGame.IsFictitiousPlay s)
    (hstay : G.toStrategicGame.StaysOnBestResponse s) {t : ℕ}
    (hsw : s (t + 1) .row ≠ s t .row) :
    G.payoff₁ (s t .row) (s t .col) < G.payoff₁ (s (t + 1) .row) (s t .col) := by
  have hnotbr : ¬ G.toStrategicGame.mixedExtension.IsBestResponse
      (G.toStrategicGame.beliefs s t) .row (.single (s t .row)) :=
    fun hbr => hsw (hstay t .row hbr)
  have hbr : G.toStrategicGame.mixedExtension.IsBestResponse
      (G.toStrategicGame.beliefs s t) .row (.single (s (t + 1) .row)) := hs t .row
  have hlt : G.toStrategicGame.expectedPayoff
        (deviate (G.toStrategicGame.beliefs s t) .row (.single (s t .row))) .row <
      G.toStrategicGame.expectedPayoff
        (deviate (G.toStrategicGame.beliefs s t) .row (.single (s (t + 1) .row))) .row := by
    by_contra hge
    refine hnotbr fun q => (hbr q).trans (not_lt.mp hge)
  rw [G.expectedPayoff_beliefs_row s t (s t .row),
    G.expectedPayoff_beliefs_row s t (s (t + 1) .row),
    div_lt_div_iff_of_pos_right (by positivity)] at hlt
  cases t with
  | zero => simpa using hlt
  | succ k =>
    have hprev := isFictitiousPlay_iff.mp hs k .row (s (k + 2) .row)
    rw [G.expectedPayoff_beliefs_row s k (s (k + 2) .row),
      G.expectedPayoff_beliefs_row s k (s (k + 1) .row),
      div_le_div_iff_of_pos_right (by positivity)] at hprev
    rw [sum_range_succ (n := k + 1), sum_range_succ (n := k + 1)] at hlt
    linarith only [hlt, hprev]

/-- Two-player improvement principle (column player): under Footnote 6's tie-breaking rule,
whenever the column player switches to a new pure action, it strictly improves their payoff
against the row player's last action.

Reference: Monderer & Shapley, *Fictitious Play Property for Games with Identical
Interests* (1996), §2, Remark 3. -/
theorem payoff₂_lt_of_switch {s : ℕ → G.toStrategicGame.Profile}
    (hs : G.toStrategicGame.IsFictitiousPlay s)
    (hstay : G.toStrategicGame.StaysOnBestResponse s) {t : ℕ}
    (hsw : s (t + 1) .col ≠ s t .col) :
    G.payoff₂ (s t .row) (s t .col) < G.payoff₂ (s t .row) (s (t + 1) .col) := by
  have hnotbr : ¬ G.toStrategicGame.mixedExtension.IsBestResponse
      (G.toStrategicGame.beliefs s t) .col (.single (s t .col)) :=
    fun hbr => hsw (hstay t .col hbr)
  have hbr : G.toStrategicGame.mixedExtension.IsBestResponse
      (G.toStrategicGame.beliefs s t) .col (.single (s (t + 1) .col)) := hs t .col
  have hlt : G.toStrategicGame.expectedPayoff
        (deviate (G.toStrategicGame.beliefs s t) .col (.single (s t .col))) .col <
      G.toStrategicGame.expectedPayoff
        (deviate (G.toStrategicGame.beliefs s t) .col (.single (s (t + 1) .col))) .col := by
    by_contra hge
    refine hnotbr fun q => (hbr q).trans (not_lt.mp hge)
  rw [G.expectedPayoff_beliefs_col s t (s t .col),
    G.expectedPayoff_beliefs_col s t (s (t + 1) .col),
    div_lt_div_iff_of_pos_right (by positivity)] at hlt
  cases t with
  | zero => simpa using hlt
  | succ k =>
    have hprev := isFictitiousPlay_iff.mp hs k .col (s (k + 2) .col)
    rw [G.expectedPayoff_beliefs_col s k (s (k + 2) .col),
      G.expectedPayoff_beliefs_col s k (s (k + 1) .col),
      div_le_div_iff_of_pos_right (by positivity)] at hprev
    rw [sum_range_succ (n := k + 1), sum_range_succ (n := k + 1)] at hlt
    linarith only [hlt, hprev]

/-- In a finite two-player identical-payoff game under Footnote 6's tie-breaking rule, if the
two players never switch simultaneously, then the play is eventually constant at a pure Nash
equilibrium.

Reference: Monderer & Shapley, *Fictitious Play Property for Games with Identical
Interests* (1996), §2, Remark 3. -/
theorem eventually_const_of_no_simultaneous_switch [Finite A] [Finite B]
    {s : ℕ → G.toStrategicGame.Profile}
    (hid : G.payoff₁ = G.payoff₂)
    (hs : G.toStrategicGame.IsFictitiousPlay s)
    (hstay : G.toStrategicGame.StaysOnBestResponse s)
    (hnosim : ∀ t, s (t + 1) .row = s t .row ∨ s (t + 1) .col = s t .col) :
    ∃ σ, G.toStrategicGame.IsNashEquilibrium σ ∧ ∀ᶠ t in atTop, s t = σ := by
  let u : ℕ → ℝ := fun t => G.payoff₁ (s t .row) (s t .col)
  have hstep (t : ℕ) : (s (t + 1) = s t ∧ u (t + 1) = u t) ∨ u t < u (t + 1) := by
    rcases hnosim t with hrow | hcol
    · by_cases hcol' : s (t + 1) .col = s t .col
      · left
        have heq : s (t + 1) = s t := funext fun i => by cases i <;> assumption
        exact ⟨heq, by simp [u, heq]⟩
      · right
        have hlt := G.payoff₂_lt_of_switch hs hstay hcol'
        rw [← hid] at hlt
        simpa only [u, hrow] using hlt
    · by_cases hrow' : s (t + 1) .row = s t .row
      · left
        have heq : s (t + 1) = s t := funext fun i => by cases i <;> assumption
        exact ⟨heq, by simp [u, heq]⟩
      · right
        have hlt := G.payoff₁_lt_of_switch hs hstay hrow'
        simpa only [u, hcol] using hlt
  have hmono : Monotone u := monotone_nat_of_le_succ fun t => by
    rcases hstep t with ⟨_, heq⟩ | hlt
    · exact heq.ge
    · exact hlt.le
  have hfin : (Set.range u).Finite :=
    ((Set.finite_univ.image fun p : A × B => G.payoff₁ p.1 p.2)).subset fun _ ⟨t, ht⟩ =>
      ⟨(s t .row, s t .col), Set.mem_univ _, ht⟩
  obtain ⟨M, ⟨T, hTM⟩, hMmax⟩ := hfin.exists_maximal ⟨u 0, 0, rfl⟩
  have hconst_u (t : ℕ) (ht : T ≤ t) : u t = u T := by
    have hle : u T ≤ u t := hmono ht
    have hnotlt : ¬ u T < u t := fun hlt => by
      have hge := hMmax (show u t ∈ Set.range u from ⟨t, rfl⟩) (hTM.symm ▸ hle)
      linarith only [hlt, hTM, hge]
    linarith only [hle, hnotlt]
  have hconst_s (t : ℕ) (ht : T ≤ t) : s t = s T := by
    induction t, ht using Nat.le_induction with
    | base => rfl
    | succ k hk ih =>
      rcases hstep k with ⟨heq, _⟩ | hlt
      · exact heq.trans ih
      · exfalso
        have h1 := hconst_u k hk
        have h2 := hconst_u (k + 1) (Nat.le_succ_of_le hk)
        linarith only [hlt, h1, h2]
  refine ⟨s T, ?_, eventually_atTop.mpr ⟨T, hconst_s⟩⟩
  let a₀ : A := s T .row
  let b₀ : B := s T .col
  have heq_prof : s T = G.profile a₀ b₀ := funext fun i => by cases i <;> rfl
  rw [heq_prof, G.isNashEquilibrium_iff]
  constructor
  · intro a'
    by_contra hlt
    push Not at hlt
    -- For large `t`, `s k = s T` on `[T, t]` dominates the prefix sum.
    let δ : ℝ := G.payoff₁ a' b₀ - G.payoff₁ a₀ b₀
    have hδ : 0 < δ := sub_pos.mpr hlt
    let P : ℝ := ∑ k ∈ range T, (G.payoff₁ a₀ (s k .col) - G.payoff₁ a' (s k .col))
    obtain ⟨m, hm⟩ := exists_nat_gt (P / δ)
    let t : ℕ := T + m
    have hbr := isFictitiousPlay_iff.mp hs t .row a'
    rw [hconst_s (t + 1) (by omega)] at hbr
    rw [G.expectedPayoff_beliefs_row s t a', G.expectedPayoff_beliefs_row s t a₀,
      div_le_div_iff_of_pos_right (by positivity)] at hbr
    have hsplit (x : A) : ∑ k ∈ range (t + 1), G.payoff₁ x (s k .col) =
        (∑ k ∈ range T, G.payoff₁ x (s k .col)) +
          ((m + 1 : ℕ) : ℝ) * G.payoff₁ x b₀ := by
      have h1 : range (t + 1) = range T ∪ Ico T (t + 1) := by
        ext k; simp only [mem_range, mem_union, mem_Ico]; omega
      rw [h1, sum_union (Finset.disjoint_left.mpr fun k hk1 hk2 => by
        rw [mem_range] at hk1; rw [mem_Ico] at hk2; omega)]
      congr 1
      have h2 : ∑ k ∈ Ico T (t + 1), G.payoff₁ x (s k .col) =
          ∑ _k ∈ Ico T (t + 1), G.payoff₁ x b₀ :=
        sum_congr rfl fun k hk => by rw [hconst_s k (mem_Ico.mp hk).1]
      rw [h2, sum_const, Nat.card_Ico]
      have hcard : t + 1 - T = m + 1 := by omega
      rw [hcard, nsmul_eq_mul]
    rw [hsplit a', hsplit a₀] at hbr
    have hm' : P < (m : ℝ) * δ := (div_lt_iff₀ hδ).mp hm
    have hsum_sub : P = (∑ k ∈ range T, G.payoff₁ a₀ (s k .col)) -
        ∑ k ∈ range T, G.payoff₁ a' (s k .col) := by
      simp only [P, sum_sub_distrib]
    push_cast at hbr
    nlinarith only [hbr, hm', hsum_sub, hδ]
  · intro b'
    by_contra hlt
    push Not at hlt
    let δ : ℝ := G.payoff₂ a₀ b' - G.payoff₂ a₀ b₀
    have hδ : 0 < δ := sub_pos.mpr hlt
    let P : ℝ := ∑ k ∈ range T, (G.payoff₂ (s k .row) b₀ - G.payoff₂ (s k .row) b')
    obtain ⟨m, hm⟩ := exists_nat_gt (P / δ)
    let t : ℕ := T + m
    have hbr := isFictitiousPlay_iff.mp hs t .col b'
    rw [hconst_s (t + 1) (by omega)] at hbr
    rw [G.expectedPayoff_beliefs_col s t b', G.expectedPayoff_beliefs_col s t b₀,
      div_le_div_iff_of_pos_right (by positivity)] at hbr
    have hsplit (y : B) : ∑ k ∈ range (t + 1), G.payoff₂ (s k .row) y =
        (∑ k ∈ range T, G.payoff₂ (s k .row) y) +
          ((m + 1 : ℕ) : ℝ) * G.payoff₂ a₀ y := by
      have h1 : range (t + 1) = range T ∪ Ico T (t + 1) := by
        ext k; simp only [mem_range, mem_union, mem_Ico]; omega
      rw [h1, sum_union (Finset.disjoint_left.mpr fun k hk1 hk2 => by
        rw [mem_range] at hk1; rw [mem_Ico] at hk2; omega)]
      congr 1
      have h2 : ∑ k ∈ Ico T (t + 1), G.payoff₂ (s k .row) y =
          ∑ _k ∈ Ico T (t + 1), G.payoff₂ a₀ y :=
        sum_congr rfl fun k hk => by rw [hconst_s k (mem_Ico.mp hk).1]
      rw [h2, sum_const, Nat.card_Ico]
      have hcard : t + 1 - T = m + 1 := by omega
      rw [hcard, nsmul_eq_mul]
    rw [hsplit b', hsplit b₀] at hbr
    have hm' : P < (m : ℝ) * δ := (div_lt_iff₀ hδ).mp hm
    have hsum_sub : P = (∑ k ∈ range T, G.payoff₂ (s k .row) b₀) -
        ∑ k ∈ range T, G.payoff₂ (s k .row) b' := by
      simp only [P, sum_sub_distrib]
    push_cast at hbr
    nlinarith only [hbr, hm', hsum_sub, hδ]

end Deviations

section TwoByTwo

variable (G : TwoPlayerGame (Fin 2) (Fin 2) ℝ)

/-- Diagonal payoff difference `α = a(0,0) - a(1,0) - a(0,1) + a(1,1)` of the row player
in a 2×2 game.

Reference: Monderer & Shapley, *Fictitious Play Property for Games with Identical
Interests* (1996), §2, Remark 1. -/
@[expose] def rowDiag : ℝ :=
  G.payoff₁ 0 0 - G.payoff₁ 1 0 - G.payoff₁ 0 1 + G.payoff₁ 1 1

/-- Diagonal payoff difference `β = b(0,0) - b(1,0) - b(0,1) + b(1,1)` of the column player
in a 2×2 game.

Reference: Monderer & Shapley, *Fictitious Play Property for Games with Identical
Interests* (1996), §2, Remark 1. -/
@[expose] def colDiag : ℝ :=
  G.payoff₂ 0 0 - G.payoff₂ 1 0 - G.payoff₂ 0 1 + G.payoff₂ 1 1

/-- A 2×2 game is nondegenerate (has the diagonal property) when both players have nonzero
diagonal payoff differences `α ≠ 0` and `β ≠ 0`.

Reference: Monderer & Shapley, *Fictitious Play Property for Games with Identical
Interests* (1996), §2, Remark 1. -/
@[expose] def IsNondegenerate : Prop :=
  G.rowDiag ≠ 0 ∧ G.colDiag ≠ 0

/-- Positive affine transformations per opponent action preserve mixed best responses in a
two-player game. -/
theorem isMixedBestResponseEquiv_of_affine {A B : Type u} [Finite A] [Finite B]
    (G H : TwoPlayerGame A B ℝ) {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (g₁ : B → ℝ) (g₂ : A → ℝ)
    (h₁ : ∀ a b, G.payoff₁ a b = c₁ * H.payoff₁ a b + g₁ b)
    (h₂ : ∀ a b, G.payoff₂ a b = c₂ * H.payoff₂ a b + g₂ a) :
    G.toStrategicGame.IsMixedBestResponseEquiv H.toStrategicGame.payoff := by
  let _ : Fintype A := Fintype.ofFinite A
  let _ : Fintype B := Fintype.ofFinite B
  intro μ i q
  let μH : H.toStrategicGame.mixedExtension.Profile := μ
  cases i with
  | row =>
    let μcol : StdSimplex ℝ B := μ .col
    have hfun (a : A) :
        G.toStrategicGame.expectedPayoff (deviate μ .row (.single a)) .row =
          c₁ * H.toStrategicGame.expectedPayoff (deviate μH .row (.single a)) .row +
            μcol.iConvexComb g₁ := by
      rw [G.expectedPayoff_deviate_row μ a, H.expectedPayoff_deviate_row μH a]
      change μcol.iConvexComb (G.payoff₁ a) =
        c₁ * μcol.iConvexComb (H.payoff₁ a) + μcol.iConvexComb g₁
      simp only [iConvexComb_eq_sum_univ, h₁, mul_add, sum_add_distrib,
        mul_left_comm _ c₁, ← mul_sum]
    have hqG (r : StdSimplex ℝ A) :
        G.toStrategicGame.expectedPayoff (deviate μ .row r) .row =
          c₁ * H.toStrategicGame.expectedPayoff (deviate μH .row r) .row +
            μcol.iConvexComb g₁ := by
      rw [G.toStrategicGame.expectedPayoff_update μ .row r,
        H.toStrategicGame.expectedPayoff_update μH .row r]
      change r.iConvexComb (fun a : A =>
          G.toStrategicGame.expectedPayoff (deviate μ .row (.single a)) .row) =
        c₁ * r.iConvexComb (fun a : A =>
          H.toStrategicGame.expectedPayoff (deviate μH .row (.single a)) .row) +
          μcol.iConvexComb g₁
      simp only [hfun, iConvexComb_eq_sum_univ, mul_add, sum_add_distrib,
        mul_left_comm _ c₁, ← mul_sum, ← sum_mul, StdSimplex.total_of_fintype,
        one_mul]
    refine forall_congr' fun q' => ?_
    change G.toStrategicGame.expectedPayoff (deviate μ .row (q' : StdSimplex ℝ A)) .row ≤
        G.toStrategicGame.expectedPayoff (deviate μ .row (q : StdSimplex ℝ A)) .row ↔
      H.toStrategicGame.expectedPayoff (deviate μH .row (q' : StdSimplex ℝ A)) .row ≤
        H.toStrategicGame.expectedPayoff (deviate μH .row (q : StdSimplex ℝ A)) .row
    rw [hqG q', hqG q, add_le_add_iff_right, mul_le_mul_iff_right₀ hc₁]
  | col =>
    let μrow : StdSimplex ℝ A := μ .row
    have hfun (b : B) :
        G.toStrategicGame.expectedPayoff (deviate μ .col (.single b)) .col =
          c₂ * H.toStrategicGame.expectedPayoff (deviate μH .col (.single b)) .col +
            μrow.iConvexComb g₂ := by
      rw [G.expectedPayoff_deviate_col μ b, H.expectedPayoff_deviate_col μH b]
      change μrow.iConvexComb (fun a => G.payoff₂ a b) =
        c₂ * μrow.iConvexComb (fun a => H.payoff₂ a b) + μrow.iConvexComb g₂
      simp only [iConvexComb_eq_sum_univ, h₂, mul_add, sum_add_distrib,
        mul_left_comm _ c₂, ← mul_sum]
    have hqG (r : StdSimplex ℝ B) :
        G.toStrategicGame.expectedPayoff (deviate μ .col r) .col =
          c₂ * H.toStrategicGame.expectedPayoff (deviate μH .col r) .col +
            μrow.iConvexComb g₂ := by
      rw [G.toStrategicGame.expectedPayoff_update μ .col r,
        H.toStrategicGame.expectedPayoff_update μH .col r]
      change r.iConvexComb (fun b : B =>
          G.toStrategicGame.expectedPayoff (deviate μ .col (.single b)) .col) =
        c₂ * r.iConvexComb (fun b : B =>
          H.toStrategicGame.expectedPayoff (deviate μH .col (.single b)) .col) +
          μrow.iConvexComb g₂
      simp only [hfun, iConvexComb_eq_sum_univ, mul_add, sum_add_distrib,
        mul_left_comm _ c₂, ← mul_sum, ← sum_mul, StdSimplex.total_of_fintype,
        one_mul]
    refine forall_congr' fun q' => ?_
    change G.toStrategicGame.expectedPayoff (deviate μ .col (q' : StdSimplex ℝ B)) .col ≤
        G.toStrategicGame.expectedPayoff (deviate μ .col (q : StdSimplex ℝ B)) .col ↔
      H.toStrategicGame.expectedPayoff (deviate μH .col (q' : StdSimplex ℝ B)) .col ≤
        H.toStrategicGame.expectedPayoff (deviate μH .col (q : StdSimplex ℝ B)) .col
    rw [hqG q', hqG q, add_le_add_iff_right, mul_le_mul_iff_right₀ hc₂]

/-- Every nondegenerate 2×2 game is best-response equivalent in mixed strategies either to an
identical-payoff game or to a nondegenerate zero-sum game.

Reference: Monderer & Shapley, *Fictitious Play Property for Games with Identical
Interests* (1996), §2, Remark 1. -/
theorem IsNondegenerate.identicalInterests_or_zeroSum (h : G.IsNondegenerate) :
    G.toStrategicGame.HasIdenticalInterests ∨
      ∃ Z : ZeroSumGame (Fin 2) (Fin 2) ℝ,
        Z.toTwoPlayerGame.IsNondegenerate ∧
        G.toStrategicGame.IsMixedBestResponseEquiv Z.toStrategicGame.payoff := by
  obtain ⟨hα, hβ⟩ := h
  set α := G.rowDiag
  set β := G.colDiag
  have hα_pos : 0 < |α| := abs_pos.mpr hα
  have hβ_pos : 0 < |β| := abs_pos.mpr hβ
  let a' : Fin 2 → Fin 2 → ℝ := fun i j => G.payoff₁ i j / |α|
  let b' : Fin 2 → Fin 2 → ℝ := fun i j => G.payoff₂ i j / |β|
  -- Build `φ` matching the scaled row differences and signed column differences.
  let sgn : ℝ := if 0 < α * β then 1 else -1
  have hdiag : a' 0 0 - a' 1 0 - a' 0 1 + a' 1 1 =
      sgn * (b' 0 0 - b' 1 0 - b' 0 1 + b' 1 1) := by
    have h1 : a' 0 0 - a' 1 0 - a' 0 1 + a' 1 1 = α / |α| := by
      simp only [a', α, rowDiag]; ring
    have h2 : b' 0 0 - b' 1 0 - b' 0 1 + b' 1 1 = β / |β| := by
      simp only [b', β, colDiag]; ring
    rw [h1, h2]
    rcases lt_or_gt_of_ne hα with hα' | hα' <;> rcases lt_or_gt_of_ne hβ with hβ' | hβ'
    · have hmul : 0 < α * β := mul_pos_of_neg_of_neg hα' hβ'
      simp only [sgn, hmul, ite_true, abs_of_neg hα', abs_of_neg hβ']
      field_simp
    · have hmul : ¬ 0 < α * β := not_lt.mpr (mul_nonpos_of_nonpos_of_nonneg hα'.le hβ'.le)
      simp only [sgn, hmul, ite_false, abs_of_neg hα', abs_of_pos hβ']
      field_simp
    · have hmul : ¬ 0 < α * β := not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos hα'.le hβ'.le)
      simp only [sgn, hmul, ite_false, abs_of_pos hα', abs_of_neg hβ']
      field_simp
    · have hmul : 0 < α * β := mul_pos hα' hβ'
      simp only [sgn, hmul, ite_true, abs_of_pos hα', abs_of_pos hβ']
      field_simp
  let φ : Fin 2 → Fin 2 → ℝ := fun i j =>
    match i, j with
    | 1, 1 => 0
    | 0, 1 => a' 0 1 - a' 1 1
    | 1, 0 => sgn * (b' 1 0 - b' 1 1)
    | 0, 0 => a' 0 0 - a' 1 0 + sgn * (b' 1 0 - b' 1 1)
  let g₁ : Fin 2 → ℝ := fun j => G.payoff₁ 1 j - |α| * φ 1 j
  let g₂ : Fin 2 → ℝ := fun i => G.payoff₂ i 1 - |β| * (sgn * φ i 1)
  have hrow_eq (i j : Fin 2) : G.payoff₁ i j = |α| * φ i j + g₁ j := by
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, φ, g₁, a'] <;> field_simp <;> ring
  have hcol_eq (i j : Fin 2) : G.payoff₂ i j = |β| * (sgn * φ i j) + g₂ i := by
    have hsgn : sgn = 1 ∨ sgn = -1 := by dsimp only [sgn]; split_ifs <;> simp
    have h00 : G.payoff₂ 0 0 = |β| * b' 0 0 := by simp [b']; field_simp
    have h01 : G.payoff₂ 0 1 = |β| * b' 0 1 := by simp [b']; field_simp
    have h10 : G.payoff₂ 1 0 = |β| * b' 1 0 := by simp [b']; field_simp
    have h11 : G.payoff₂ 1 1 = |β| * b' 1 1 := by simp [b']; field_simp
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, φ, g₂]
    · rcases hsgn with hs | hs <;> simp only [hs] at hdiag ⊢
      · have hdiag' := congrArg (|β| * ·) hdiag
        linarith only [hdiag', h00, h01, h10, h11]
      · have hdiag' := congrArg (|β| * ·) hdiag
        linarith only [hdiag', h00, h01, h10, h11]
    · ring
    · rcases hsgn with hs | hs <;> simp only [hs] <;> linarith only [h10, h11]
    · ring
  by_cases hmul : 0 < α * β
  · left
    have hsgn1 : sgn = 1 := by simp [sgn, hmul]
    refine ⟨fun σ => φ (σ .row) (σ .col), ?_⟩
    have hpay : (fun (σ : G.toStrategicGame.Profile) (_ : TwoPlayer) => φ (σ .row) (σ .col)) =
        (TwoPlayerGame.mk φ φ).toStrategicGame.payoff := by
      funext σ i; cases i <;> rfl
    change G.toStrategicGame.IsMixedBestResponseEquiv
      (fun (σ : G.toStrategicGame.Profile) (_ : TwoPlayer) => φ (σ .row) (σ .col))
    rw [hpay]
    exact isMixedBestResponseEquiv_of_affine G ⟨φ, φ⟩ hα_pos hβ_pos g₁ g₂ hrow_eq
      (fun i j => by simpa [hsgn1] using hcol_eq i j)
  · right
    have hsgn1 : sgn = -1 := by simp [sgn, hmul]
    let Z : ZeroSumGame (Fin 2) (Fin 2) ℝ := ⟨fun i j => -φ i j⟩
    refine ⟨Z, ?_, ?_⟩
    · have hφdiag : φ 0 0 - φ 1 0 - φ 0 1 + φ 1 1 = α / |α| := by
        simp only [φ, a', α, rowDiag]; ring
      have hne : α / |α| ≠ 0 := div_ne_zero hα hα_pos.ne'
      refine ⟨?_, ?_⟩
      · change (-(-φ 0 0)) - (-(-φ 1 0)) - (-(-φ 0 1)) + (-(-φ 1 1)) ≠ 0
        simpa [hφdiag] using hne
      · change (-φ 0 0) - (-φ 1 0) - (-φ 0 1) + (-φ 1 1) ≠ 0
        have : (-φ 0 0) - (-φ 1 0) - (-φ 0 1) + (-φ 1 1) = -(α / |α|) := by linarith only [hφdiag]
        rw [this]
        exact neg_ne_zero.mpr hne
    · refine isMixedBestResponseEquiv_of_affine G Z.toTwoPlayerGame hα_pos hβ_pos g₁ g₂ ?_ ?_
      · intro i j
        simpa [Z, ZeroSumGame.toTwoPlayerGame] using hrow_eq i j
      · intro i j
        simpa [Z, ZeroSumGame.toTwoPlayerGame, hsgn1] using hcol_eq i j

/-- **Robinson's theorem.** Every finite zero-sum game has the fictitious play property.

Reference: Monderer & Shapley, *Fictitious Play Property for Games with Identical
Interests* (1996), §2, Remark 1, which cites Robinson (1951). -/
theorem hasFictitiousPlayProperty_zeroSum {A B : Type u} [Finite A] [Finite B]
    (Z : ZeroSumGame A B ℝ) : Z.toStrategicGame.HasFictitiousPlayProperty := by
  have (i : TwoPlayer) : Finite (Z.toStrategicGame.strategy i) := by
    cases i <;> assumption
  refine hasFictitiousPlayProperty_of_sum_eq (k := 0) rfl fun a => ?_
  change ∑ i ∈ ({row, col} : Finset TwoPlayer), _ = _
  rw [sum_pair (by decide)]
  exact neg_add_cancel _

/-- Miyasawa's theorem for nondegenerate 2×2 games: every nondegenerate 2×2 game has the
fictitious play property.

Reference: Monderer & Shapley, *Fictitious Play Property for Games with Identical
Interests* (1996), §2, Remark 1. -/
theorem IsNondegenerate.hasFictitiousPlayProperty (h : G.IsNondegenerate) :
    G.toStrategicGame.HasFictitiousPlayProperty := by
  let _ : ∀ i, Finite (G.toStrategicGame.strategy i) := fun i => by
    cases i <;> exact inferInstanceAs (Finite (Fin 2))
  rcases h.identicalInterests_or_zeroSum with hid | ⟨Z, -, hequiv⟩
  · exact hid.hasFictitiousPlayProperty
  · exact hequiv.hasFictitiousPlayProperty_iff.mpr (hasFictitiousPlayProperty_zeroSum Z)

end TwoByTwo

end

end GameTheoryLib.TwoPlayerGame
