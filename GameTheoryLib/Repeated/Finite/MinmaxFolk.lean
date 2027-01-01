module

public import GameTheoryLib.Repeated.Discounted.NonEquivalentUtilities
public import GameTheoryLib.Repeated.Finite.CredibleFolk
public import GameTheoryLib.Repeated.Finite.PenalCodes

import GameTheoryLib.Repeated.Finite.FolkTheorem
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Data.Fintype.Lattice
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The theorem of Benoît and Krishna

The same game is played `T` times, and threats have to be credible. In
`GameTheoryLib.Repeated.Finite.CredibleFolk`, the threat is a bad equilibrium of the stage game. So
nobody gets less than in this equilibrium. Here the threats are as strong as possible: for large
`T`, almost each feasible payoff vector above the minmax values is possible
(`folk_subgamePerfect_minmax`). The theorem assumes that each player has two equilibria of the stage
game with different payoffs. So each player has something to lose in the last rounds.

**The plan.** There is a main path, and a punishment path for each player `j`. If many rounds are
left, then the punishment path has three phases.

1. All others hold `j` down to the minmax value.
2. The players follow a path that is bad for `j`, but better for all others.
3. In the last rounds, the players take turns with their good equilibria.

If few rounds are left, then the worst equilibrium of `j` is played until the end. A deviation in
the first two phases does not pay, because the rewards in the last phase are lost or because a new
punishment starts. The length of the second phase is a multiple of a fixed number. So a player who
deviates in the first phase of the own punishment cannot win anything from rounding.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), §4.4, after Benoît &
Krishna (1985). The book describes the three phases and leaves out the proof.
-/

namespace GameTheoryLib.FinitelyRepeated

open StrategicGame

variable {N : Type*} [DecidableEq N] {S : StrategicGame N ℝ}

section Paths

variable [Fintype N] [Nonempty N]

/-- The numbers of the construction. The utilities `U` are the payoffs minus the minmax values. The
path `k` leads to the average `X k`. Player `j` is punished with the profile `a (some j)`, and then
with the path `some j`. At the end, the players take turns with the equilibria `β`. For a small
number of rounds, the equilibrium `e k` is played. -/
private structure Design (S : StrategicGame N ℝ) (U : N → S.Profile → ℝ) where
  M : ℝ
  D : ℝ
  g : ℝ
  γ : ℝ
  w : N → ℝ
  X : Option N → N → ℝ
  a : Option N → S.Profile
  y : Option N → ℕ → S.Profile
  e : Option N → S.Profile
  β : N → S.Profile
  /-- The length of the first phase. -/
  Q : ℕ
  /-- The length of the second phase is a multiple of `B`. -/
  B : ℕ
  /-- The smallest length of the second phase. -/
  C : ℕ
  /-- The number of turns in the last phase. -/
  c : ℕ
  M_pos : 0 < M
  D_nonneg : 0 ≤ D
  γ_pos : 0 < γ
  B_pos : 0 < B
  bound : ∀ i b, |U i b| ≤ M
  nash_e : ∀ k i b, U i (deviate (e k) i b) ≤ U i (e k)
  nash_β : ∀ k i b, U i (deviate (β k) i b) ≤ U i (β k)
  worst : ∀ i, U i (e (some i)) = w i
  le_e : ∀ k i, w i ≤ U i (e k)
  le_β : ∀ k i, w i ≤ U i (β k)
  reward : ∀ i, Fintype.card N * w i + g ≤ ∑ j, U i (β j)
  punish : ∀ i b, U i (deviate (a (some i)) i b) ≤ 0
  punish_eq : ∀ i, U i (a (some i)) = 0
  X_pos : ∀ i, γ ≤ X (some i) i
  X_gap : ∀ k i, k ≠ some i → X (some i) i + γ ≤ X k i
  track : ∀ k i (n : ℕ), |∑ s ∈ Finset.range n, U i (y k s) - n * X k i| ≤ D
  hQ : 3 * D + 2 * M ≤ Q * γ
  hB : 2 * D ≤ B * γ
  hC : M * (Q + B + 1) + 2 * D ≤ C * γ
  hc : M * (2 * (Q + B + C) + 2) ≤ c * g

namespace Design

variable {U : N → S.Profile → ℝ} (d : Design S U)

/-- The number of rounds in the last phase. -/
private def R : ℕ := d.c * Fintype.card N

/-- The number of rounds from which on the long paths are used. -/
private def K : ℕ := d.Q + d.B + d.C

/-- The length of the second phase of a path with `n` rounds. -/
private def len (n : ℕ) : ℕ := d.B * ((n - d.Q - d.R) / d.B)

/-- A long path. The three phases have `q`, `m` and `d.R` rounds. -/
private noncomputable def long (k : Option N) (q m s : ℕ) : S.Profile :=
  if s < q then d.a k else if s < q + m then d.y k (s - q) else d.β (turn (s - (q + m)))

/-- The path `k` for `n` rounds. -/
private noncomputable def path (k : Option N) (n : ℕ) : ℕ → S.Profile :=
  if n ≤ d.K + d.R then fun _ => d.e k else d.long k (n - d.R - d.len n) (d.len n)

omit [Nonempty N] in
private theorem len_le {n : ℕ} (hn : d.Q + d.R ≤ n) : d.len n + d.Q + d.R ≤ n := by
  have := Nat.mul_div_le (n - d.Q - d.R) d.B
  unfold len
  omega

omit [Nonempty N] in
private theorem lt_len (n : ℕ) : n < d.len n + d.Q + d.R + d.B := by
  have := Nat.lt_mul_div_succ (n - d.Q - d.R) d.B_pos
  rw [Nat.mul_succ] at this
  unfold len
  omega

omit [Nonempty N] in
private theorem len_mono {n n' : ℕ} (hn : n' ≤ n) :
    d.len n' = d.len n ∨ d.len n' + d.B ≤ d.len n := by
  unfold len
  have h : (n' - d.Q - d.R) / d.B ≤ (n - d.Q - d.R) / d.B := Nat.div_le_div_right (by omega)
  rcases h.eq_or_lt with h | h
  · exact Or.inl (by rw [h])
  · right
    rw [← Nat.mul_succ]
    exact Nat.mul_le_mul_left _ h

omit [Nonempty N] in
private theorem w_le (i : N) : |d.w i| ≤ d.M := by
  rw [← d.worst i]
  exact d.bound i _

/-- The total reward in the last phase. -/
private noncomputable def total (i : N) : ℝ := ∑ s ∈ Finset.range d.R, U i (d.β (turn s))

private theorem le_total (i : N) : d.R * d.w i + d.M * (2 * d.K + 2) ≤ d.total i := by
  have h₁ : d.total i = d.c * ∑ j, U i (d.β j) := sum_turn (fun j => U i (d.β j)) d.c
  have h₂ := mul_le_mul_of_nonneg_left (d.reward i) (Nat.cast_nonneg (α := ℝ) d.c)
  have h₃ := d.hc
  rw [h₁]
  simp only [R, K]
  push_cast
  linarith

omit [Nonempty N] in
private theorem abs_sum_le (i : N) (f : ℕ → S.Profile) (s t : ℕ) :
    |∑ r ∈ Finset.Ico s t, U i (f r)| ≤ (t - s : ℕ) * d.M := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ d.M fun r _ => d.bound i _).trans_eq ?_
  rw [Nat.card_Ico, nsmul_eq_mul]

/-- The payoffs in the last phase. -/
private theorem sum_last (k : Option N) (i : N) (q m : ℕ) :
    ∑ s ∈ Finset.Ico (q + m) (q + m + d.R), U i (d.long k q m s) = d.total i := by
  rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [long, ite_eq_right (by omega), ite_eq_right (by omega), Nat.add_sub_cancel_left]

/-- The payoffs in the rest of the second phase. -/
private theorem sum_second (k : Option N) (i : N) (q : ℕ) {m s : ℕ} (hs : s ≤ m) :
    ∑ t ∈ Finset.Ico (q + s) (q + m), U i (d.long k q m t) =
      ∑ t ∈ Finset.range m, U i (d.y k t) - ∑ t ∈ Finset.range s, U i (d.y k t) := by
  rw [← Finset.sum_Ico_eq_sub _ hs, Finset.sum_Ico_eq_sum_range, Finset.sum_Ico_eq_sum_range,
    Nat.add_sub_add_left]
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [Finset.mem_range] at ht
  rw [long, ite_eq_right (by omega), ite_eq_left (by omega)]
  congr 3
  omega

/-- The payoffs in the rest of the first phase. -/
private theorem sum_first (k : Option N) (i : N) {t q : ℕ} (m : ℕ) :
    ∑ s ∈ Finset.Ico t q, U i (d.long k q m s) = (q - t : ℕ) * U i (d.a k) := by
  rw [Finset.sum_congr rfl fun s hs => by
    rw [long, ite_eq_left (Finset.mem_Ico.1 hs).2], Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]

/-- The payoff of the player who is punished, if many rounds are left. -/
private theorem sum_punish (i : N) {n : ℕ} (hn : d.K + d.R < n) :
    ∑ s ∈ Finset.range n, U i (d.path (some i) n s) =
      ∑ t ∈ Finset.range (d.len n), U i (d.y (some i) t) + d.total i := by
  have h₁ := d.len_le (n := n) (by unfold K at hn; omega)
  simp only [path, ite_eq_right (not_le.2 hn)]
  set m := d.len n
  set q := n - d.R - m with hq
  have hqm : n = q + m + d.R := by omega
  rw [hqm, Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive _ (Nat.zero_le q)
      (show q ≤ q + m + d.R by omega),
    ← Finset.sum_Ico_consecutive _ (show q ≤ q + m by omega) (show q + m ≤ q + m + d.R by omega),
    sum_first, sum_last, d.punish_eq, mul_zero, zero_add]
  have := d.sum_second (some i) i q (Nat.zero_le m)
  rw [add_zero] at this
  rw [this, Finset.sum_range_zero, sub_zero]

/-- The payoff of the player who is punished, if few rounds are left. -/
private theorem sum_punish_short (i : N) {n : ℕ} (hn : n ≤ d.K + d.R) :
    ∑ s ∈ Finset.range n, U i (d.path (some i) n s) = n * d.w i := by
  simp only [path, ite_eq_left hn]
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, d.worst]

/-- No player gains by one deviation from one of the paths. -/
private theorem deters (k : Option N) {n t : ℕ} (ht : t < n) (i : N) (b : S.strategy i) :
    U i (deviate (d.path k n t) i b) +
      ∑ s ∈ Finset.range (n - t - 1), U i (d.path (some i) (n - t - 1) s) ≤
        ∑ s ∈ Finset.Ico t n, U i (d.path k n s) := by
  have hM := d.M_pos
  have hD := d.D_nonneg
  have hγ := d.γ_pos
  have hw := abs_le.1 (d.w_le i)
  have hdev (x : S.Profile) := (abs_le.1 (d.bound i x)).2
  -- Few rounds: an equilibrium is played in each round.
  by_cases hn : n ≤ d.K + d.R
  · rw [d.sum_punish_short i (by omega)]
    simp only [path, ite_eq_left hn]
    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, show n - t = (n - t - 1) + 1 by omega,
      Nat.add_sub_cancel]
    push_cast
    have h₁ := d.nash_e k i b
    have h₂ := mul_le_mul_of_nonneg_left (d.le_e k i) (Nat.cast_nonneg (α := ℝ) (n - t - 1))
    linarith
  rw [not_le] at hn
  have hlen := d.len_le (n := n) (by unfold K at hn; omega)
  have hlen' := d.lt_len n
  have hpath : d.path k n = d.long k (n - d.R - d.len n) (d.len n) := by
    simp only [path, ite_eq_right (not_le.2 hn)]
  have hsmono := d.len_mono (show n - t - 1 ≤ n by omega)
  rw [hpath]
  set m := d.len n
  set q := n - d.R - m with hq
  have hqm : n = q + m + d.R := by omega
  have hqQ : d.Q ≤ q := by omega
  have hqB : q ≤ d.Q + d.B := by omega
  have hmC : d.C ≤ m := by unfold K at hn; omega
  -- The last phase.
  rcases le_or_gt (q + m) t with h₃ | h₃
  · rw [d.sum_punish_short i (by omega), Finset.sum_eq_sum_Ico_succ_bot ht]
    have h₁ : U i (deviate (d.long k q m t) i b) ≤ U i (d.long k q m t) := by
      rw [long, ite_eq_right (by omega), ite_eq_right (by omega)]
      exact d.nash_β _ i b
    have h₂ : ((n - t - 1 : ℕ) : ℝ) * d.w i ≤
        ∑ s ∈ Finset.Ico (t + 1) n, U i (d.long k q m s) := by
      rw [show n - t - 1 = (Finset.Ico (t + 1) n).card by rw [Nat.card_Ico]; omega, ← nsmul_eq_mul]
      refine Finset.card_nsmul_le_sum _ _ _ fun s hs => ?_
      rw [Finset.mem_Ico] at hs
      rw [long, ite_eq_right (by omega), ite_eq_right (by omega)]
      exact d.le_β _ i
    linarith
  have hsum : ∑ s ∈ Finset.Ico t n, U i (d.long k q m s) =
      ∑ s ∈ Finset.Ico t (q + m), U i (d.long k q m s) + d.total i := by
    rw [hqm, ← Finset.sum_Ico_consecutive _ h₃.le (Nat.le_add_right _ _), d.sum_last]
  rw [hsum]
  -- The first two phases, if the remaining rounds are few.
  rcases le_or_gt (n - t - 1) (d.K + d.R) with h₄ | h₄
  · rw [d.sum_punish_short i h₄]
    have h₁ := (abs_le.1 (d.abs_sum_le i (d.long k q m) t (q + m))).1
    have h₂ := d.le_total i
    have h₅ : (n - t - 1 : ℕ) = (q + m - t - 1 : ℕ) + (d.R : ℝ) := by
      rw [← Nat.cast_add]
      congr 1
      omega
    have h₆ : ((q + m - t : ℕ) : ℝ) = (q + m - t - 1 : ℕ) + 1 := by
      rw [← Nat.cast_succ]
      congr 1
      omega
    have h₇ : ((q + m - t - 1 : ℕ) : ℝ) ≤ d.K := by
      exact_mod_cast (show q + m - t - 1 ≤ d.K by omega)
    have h₈ := mul_le_mul_of_nonneg_left hw.2 (Nat.cast_nonneg (α := ℝ) (q + m - t - 1))
    have h₉ := mul_le_mul_of_nonneg_right h₇ hM.le
    have := hdev (deviate (d.long k q m t) i b)
    rw [h₅]
    rw [h₆] at h₁
    linarith
  -- Many rounds are left.
  rw [d.sum_punish i h₄]
  have htr := (abs_le.1 (d.track (some i) i (d.len (n - t - 1)))).2
  have hX := d.X_pos i
  have hlenn := d.len_le (n := n - t - 1) (by unfold K at h₄; omega)
  have hkX : d.X (some i) i ≤ d.X k i := by
    by_cases hk : k = some i
    · rw [hk]
    · linarith [d.X_gap k i hk]
  set m' := d.len (n - t - 1)
  rcases le_or_gt q t with h₅ | h₅
  · -- The second phase.
    obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le h₅
    rw [d.sum_second k i q (by omega)]
    have h₁ := (abs_le.1 (d.track k i m)).1
    have h₂ := (abs_le.1 (d.track k i s)).2
    have h₆ : (m' : ℝ) + d.Q + s ≤ m := by exact_mod_cast (show m' + d.Q + s ≤ m by omega)
    have h₇ : ((m' : ℝ) + d.Q) * d.X (some i) i ≤ (m - s) * d.X k i :=
      mul_le_mul (by linarith) hkX (by linarith) (by
        have := Nat.cast_nonneg (α := ℝ) m'
        have := Nat.cast_nonneg (α := ℝ) d.Q
        linarith)
    have h₈ := mul_le_mul_of_nonneg_left hX (Nat.cast_nonneg (α := ℝ) d.Q)
    have h₉ := d.hQ
    have := hdev (deviate (d.long k q m (q + s)) i b)
    linarith
  -- The first phase.
  have hsum₂ : ∑ s ∈ Finset.Ico t (q + m), U i (d.long k q m s) =
      (q - t : ℕ) * U i (d.a k) + ∑ s ∈ Finset.range m, U i (d.y k s) := by
    rw [← Finset.sum_Ico_consecutive _ h₅.le (Nat.le_add_right q m), d.sum_first]
    have := d.sum_second k i q (Nat.zero_le m)
    rw [add_zero] at this
    rw [this, Finset.sum_range_zero, sub_zero]
  rw [hsum₂]
  have hcur : d.long k q m t = d.a k := by rw [long, ite_eq_left h₅]
  rw [hcur]
  have h₁ := (abs_le.1 (d.track k i m)).1
  by_cases hk : k = some i
  · subst hk
    rw [d.punish_eq, mul_zero, zero_add]
    have h₆ := d.punish i b
    rcases hsmono with h₇ | h₇
    · rw [show m' = m from h₇]
      linarith
    · have h₈ : (m' : ℝ) + d.B ≤ m := by exact_mod_cast h₇
      have h₉ := mul_le_mul_of_nonneg_right h₈ (hγ.le.trans hX)
      have := mul_le_mul_of_nonneg_left hX (Nat.cast_nonneg (α := ℝ) d.B)
      have := d.hB
      linarith
  · have h₆ := d.X_gap k i hk
    have h₇ : (m' : ℝ) ≤ m := by
      rcases hsmono with h | h
      · exact_mod_cast h.le
      · exact_mod_cast (show m' ≤ m by omega)
    have h₈ := mul_le_mul_of_nonneg_right h₇ (hγ.le.trans hX)
    have h₉ := mul_le_mul_of_nonneg_left h₆ (Nat.cast_nonneg (α := ℝ) m)
    have h₁₀ := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 hmC) hγ.le
    have h₁₁ := d.hC
    have h₁₂ : ((q - t : ℕ) : ℝ) ≤ d.Q + d.B := by
      exact_mod_cast (show q - t ≤ d.Q + d.B by omega)
    have h₁₃ := mul_le_mul_of_nonneg_left (abs_le.1 (d.bound i (d.a k))).1
      (Nat.cast_nonneg (α := ℝ) (q - t))
    have h₁₄ := mul_le_mul_of_nonneg_right h₁₂ hM.le
    have := hdev (deviate (d.a k) i b)
    linarith

/-- For a large number of rounds, the average of the path `k` is near `X k`. -/
private theorem abs_sum_path_le (k : Option N) {n : ℕ} (hn : d.K + d.R < n) (i : N)
    (hX : |d.X k i| ≤ d.M) :
    |∑ s ∈ Finset.range n, U i (d.path k n s) - n * d.X k i| ≤
      d.D + 2 * d.M * (d.Q + d.B + d.R) := by
  have h₁ := d.len_le (n := n) (by unfold K at hn; omega)
  have h₂ := d.lt_len n
  simp only [path, ite_eq_right (not_le.2 hn)]
  set m := d.len n
  set q := n - d.R - m with hq
  have hqm : n = q + m + d.R := by omega
  have h₃ := d.sum_second k i q (Nat.zero_le m)
  rw [add_zero, Finset.sum_range_zero, sub_zero] at h₃
  have h₄ := d.abs_sum_le i (d.long k q m) 0 q
  have h₅ := d.abs_sum_le i (d.long k q m) (q + m) (q + m + d.R)
  have h₆ := d.track k i m
  rw [Nat.sub_zero] at h₄
  rw [Nat.add_sub_cancel_left] at h₅
  rw [hqm, Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive _ (Nat.zero_le q)
      (show q ≤ q + m + d.R by omega),
    ← Finset.sum_Ico_consecutive _ (show q ≤ q + m by omega) (show q + m ≤ q + m + d.R by omega),
    h₃]
  have h₇ : (q : ℝ) ≤ d.Q + d.B := by exact_mod_cast (show q ≤ d.Q + d.B by omega)
  have h₈ := mul_le_mul_of_nonneg_right h₇ d.M_pos.le
  have h₉ := abs_le.1 hX
  have h₁₀ := mul_le_mul_of_nonneg_left h₉.1 (Nat.cast_nonneg (α := ℝ) q)
  have h₁₁ := mul_le_mul_of_nonneg_left h₉.2 (Nat.cast_nonneg (α := ℝ) q)
  have h₁₂ := mul_le_mul_of_nonneg_left h₉.1 (Nat.cast_nonneg (α := ℝ) d.R)
  have h₁₃ := mul_le_mul_of_nonneg_left h₉.2 (Nat.cast_nonneg (α := ℝ) d.R)
  rw [abs_le] at h₄ h₅ h₆ ⊢
  push_cast
  constructor <;> linarith [h₄.1, h₄.2, h₅.1, h₅.2, h₆.1, h₆.2]

end Design

end Paths

/-- Finitely many positive numbers have a positive lower bound. -/
private theorem exists_pos_le {ι : Type*} [Finite ι] {f : ι → ℝ} (hf : ∀ i, 0 < f i) :
    ∃ γ > 0, ∀ i, γ ≤ f i := by
  rcases isEmpty_or_nonempty ι with h | h
  · exact ⟨1, one_pos, fun i => isEmptyElim i⟩
  · obtain ⟨i, hi⟩ := Finite.exists_min f
    exact ⟨f i, hf i, hi⟩

public section

/-- **The folk theorem with punishments for each player.** For each player, let the stage game have
two equilibria with different payoffs for this player, and let the minmax value be reached. Let
there be a punishment for each player, with a feasible payoff vector above the minmax values, such
that each player likes the own punishment less than the vector `v` and less than the punishments of
all other players. If the game is repeated often enough, then `v` is within `ε` of the payoffs of a
subgame-perfect plan. -/
theorem folk_subgamePerfect_of_playerSpecific [Finite N] (hb : ∀ i, S.BoundedPayoff i)
    (hm : ∀ i, ∃ a, S.IsPureMinmax i a)
    (hS : ∀ i, ∃ a b, S.IsNashEquilibrium a ∧ S.IsNashEquilibrium b ∧ S.payoff a i < S.payoff b i)
    {v : N → ℝ} (hv : v ∈ S.feasiblePayoffs)
    (hp : RepeatedGame.AllowsPlayerSpecificPunishments S.pureIR v) {ε : ℝ} (hε : 0 < ε) :
    ∃ T₀ : ℕ, ∀ T ≥ T₀, ∃ σ, S.IsSubgamePerfectFor T σ ∧
      ∀ i, |(S.finitelyRepeated T).payoff σ i - v i| < ε := by
  let := Fintype.ofFinite N
  rcases isEmpty_or_nonempty N with hN | hN
  · exact ⟨0, fun T _ => ⟨fun i => isEmptyElim i, fun _ _ _ i => isEmptyElim i,
      fun i => isEmptyElim i⟩⟩
  obtain ⟨M, hM₀, hM⟩ : ∃ M > 0, ∀ i a, |S.payoff a i| ≤ M := by
    choose m hm using hb
    refine ⟨1 + ∑ i, |m i|, by positivity, fun i a => ?_⟩
    have := Finset.single_le_sum (f := fun i => |m i|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)
    linarith [hm i a, le_abs_self (m i)]
  choose a ha haeq using hm
  have hmM (i : N) : |S.pureMinmax i| ≤ M := by
    rw [← haeq i]
    exact hM i _
  choose α β hα hβ hgt using hS
  -- For each player, take the worst one of all these equilibria.
  obtain ⟨e, he, hle, hmin⟩ : ∃ e : N → S.Profile, (∀ i, S.IsNashEquilibrium (e i)) ∧
      (∀ i j, S.payoff (e i) i ≤ S.payoff (e j) i) ∧
      ∀ i j, S.payoff (e i) i + (if j = i then S.payoff (β i) i - S.payoff (α i) i else 0) ≤
        S.payoff (β j) i := by
    let f : N ⊕ N → S.Profile := Sum.elim α β
    choose m hm using fun i => Finite.exists_min fun k : N ⊕ N => S.payoff (f k) i
    have hf : ∀ k, S.IsNashEquilibrium (f k) := by
      rintro (j | j)
      exacts [hα j, hβ j]
    refine ⟨fun i => f (m i), fun i => hf _, fun i j => hm i _, fun i j => ?_⟩
    · split_ifs with h
      · subst h
        have := hm j (.inl j)
        simp only [f, Sum.elim_inl] at this
        linarith
      · rw [add_zero]
        exact hm i (.inr j)
  obtain ⟨g, hg₀, hg⟩ := exists_pos_le fun i => sub_pos.2 (hgt i)
  obtain ⟨x, hx, hxv, hxx⟩ := hp
  let X (k : Option N) : N → ℝ := k.elim v x
  have hXmem (k : Option N) : X k ∈ S.feasiblePayoffs := by
    cases k with
    | none => exact hv
    | some j => exact (hx j).1
  obtain ⟨γ, hγ₀, hγ⟩ := exists_pos_le (ι := N × Option N)
    (f := fun p => if p.2 = some p.1 then x p.1 p.1 - S.pureMinmax p.1 else X p.2 p.1 - x p.1 p.1)
    (by
      rintro ⟨i, k⟩
      dsimp only
      split_ifs with h
      · exact sub_pos.2 ((hx i).2 i)
      · cases k with
        | none => exact sub_pos.2 (hxv i)
        | some j => exact sub_pos.2 (hxx i j fun hij => h (by rw [hij])))
  choose y hy using fun k => exists_path (hXmem k)
  set D := ((Fintype.card N : ℝ) + 1) ^ 2 * M with hD
  have hD₀ : 0 ≤ D := by positivity
  obtain ⟨Q, hQ⟩ := exists_nat_ge ((3 * D + 2 * (2 * M)) / γ)
  obtain ⟨B, hB⟩ := exists_nat_ge (2 * D / γ + 1)
  obtain ⟨C, hC⟩ := exists_nat_ge ((2 * M * (Q + B + 1) + 2 * D) / γ)
  obtain ⟨c, hc⟩ := exists_nat_ge (2 * M * (2 * (Q + B + C) + 2) / g)
  let U (i : N) (b : S.Profile) : ℝ := S.payoff b i - S.pureMinmax i
  let d : Design S U :=
    { M := 2 * M
      D := D
      g := g
      γ := γ
      w := fun i => U i (e i)
      X := fun k i => X k i - S.pureMinmax i
      a := fun k => k.elim (e (Classical.arbitrary N)) a
      y := y
      e := fun k => k.elim (e (Classical.arbitrary N)) e
      β := β
      Q := Q
      B := B
      C := C
      c := c
      M_pos := by linarith
      D_nonneg := hD₀
      γ_pos := hγ₀
      B_pos := by
        have h₁ : 0 ≤ 2 * D / γ := by positivity
        exact_mod_cast (show (0 : ℝ) < B by linarith)
      bound := fun i b => (abs_sub _ _).trans (by linarith [hM i b, hmM i])
      nash_e := fun k i b => sub_le_sub_right (by
        cases k with
        | none => exact he _ i b
        | some j => exact he j i b) _
      nash_β := fun k i b => sub_le_sub_right (hβ k i b) _
      worst := fun i => rfl
      le_e := fun k i => sub_le_sub_right (by
        cases k with
        | none => exact hle i _
        | some j => exact hle i j) _
      le_β := fun k i => sub_le_sub_right (by
        have := hmin i k
        split_ifs at this <;> linarith [hgt i]) _
      reward := fun i => by
        have h₁ := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hmin i j
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          Finset.sum_ite_eq' Finset.univ i, ite_eq_left (Finset.mem_univ i)] at h₁
        simp only [U]
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        linarith [hg i]
      punish := fun i b => sub_nonpos.2 ((ha i b).trans_eq (by rw [deviate_eq_self, haeq i]))
      punish_eq := fun i => sub_eq_zero.2 (haeq i)
      X_pos := fun i => by
        have := hγ (i, some i)
        simp only [↓reduceIte] at this
        exact this
      X_gap := fun k i hk => by
        have := hγ (i, k)
        simp only [hk, ↓reduceIte] at this
        have h : X (some i) i = x i i := rfl
        linarith
      track := fun k i n => by
        have := hy k i M (hM i) n
        simp only [U]
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        refine le_trans (le_of_eq (congrArg abs ?_)) this
        ring
      hQ := (div_le_iff₀ hγ₀).1 hQ
      hB := (div_le_iff₀ hγ₀).1 (by linarith)
      hC := (div_le_iff₀ hγ₀).1 hC
      hc := (div_le_iff₀ hg₀).1 hc }
  have hsum (f : ℕ → S.Profile) (s : Finset ℕ) (i : N) :
      ∑ t ∈ s, S.payoff (f t) i = ∑ t ∈ s, U i (f t) + s.card * S.pureMinmax i := by
    simp only [U]
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, sub_add_cancel]
  have hdet : Deters d.path := fun k n t ht i b => by
    rw [hsum, hsum, Finset.card_range, Nat.card_Ico]
    have h₁ := d.deters k ht i b
    have h₂ : ((n - t : ℕ) : ℝ) = (n - t - 1 : ℕ) + 1 := by
      rw [← Nat.cast_succ]
      congr 1
      omega
    have h₃ : U i (deviate (d.path k n t) i b) =
      S.payoff (deviate (d.path k n t) i b) i - S.pureMinmax i := rfl
    rw [h₂]
    linarith
  have hvM (i : N) : |X none i - S.pureMinmax i| ≤ 2 * M := by
    have : S.feasiblePayoffs ⊆ {u | u i ∈ Set.Icc (-M) M} := by
      refine convexHull_min ?_
        ((convex_Icc (-M) M).linear_preimage (LinearMap.proj (R := ℝ) (φ := fun _ : N => ℝ) i))
      rintro _ ⟨b, rfl⟩
      exact abs_le.1 (hM i b)
    have h := abs_le.2 (this hv)
    exact (abs_sub _ _).trans (by linarith [hmM i, show |X none i| ≤ M from h])
  obtain ⟨T₁, hT₁⟩ := exists_nat_gt ((D + 2 * (2 * M) * (Q + B + d.R)) / ε)
  rw [div_lt_iff₀ hε] at hT₁
  refine ⟨max (d.K + d.R + 1) (T₁ + 1), fun T hT => ?_⟩
  obtain ⟨σ, hσ, hplay⟩ := exists_isSubgamePerfectFor_of_deters hdet T
  refine ⟨σ, hσ, fun i => ?_⟩
  have h₁ := d.abs_sum_path_le none ((le_max_left _ _).trans hT) i (hvM i)
  have hT₀ : (T₁ : ℝ) + 1 ≤ T := by exact_mod_cast (le_max_right _ _).trans hT
  have hTpos : (0 : ℝ) < T := by linarith [Nat.cast_nonneg (α := ℝ) T₁]
  rw [payoff_eq, div_sub' hTpos.ne', abs_div, abs_of_pos hTpos, div_lt_iff₀ hTpos]
  simp only [hplay]
  rw [hsum, Finset.card_range]
  have h₂ : ∑ t ∈ Finset.range T, U i (d.path none T t) + T * S.pureMinmax i - T * v i =
      ∑ t ∈ Finset.range T, U i (d.path none T t) - T * (v i - S.pureMinmax i) := by ring
  rw [h₂]
  refine h₁.trans_lt (hT₁.trans_le ?_)
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (by linarith) hε.le

/-- **The theorem of Benoît and Krishna,** for pure actions. For each player, let the stage game
have two equilibria with different payoffs for this player, and let the minmax value be reached. Let
no two players have equivalent utilities. If the game is repeated often enough, then each feasible
payoff vector above the minmax values is within `ε` of the payoffs of a subgame-perfect plan.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), Proposition 4.4.2. The book
assumes that the set of feasible payoffs has full dimension, and leaves out the proof. -/
theorem folk_subgamePerfect_minmax [Finite N] (hb : ∀ i, S.BoundedPayoff i)
    (hm : ∀ i, ∃ a, S.IsPureMinmax i a)
    (hS : ∀ i, ∃ a b, S.IsNashEquilibrium a ∧ S.IsNashEquilibrium b ∧ S.payoff a i < S.payoff b i)
    (hne : S.NonEquivalentUtilities) {v : N → ℝ} (hv : v ∈ S.pureIR) {ε : ℝ} (hε : 0 < ε) :
    ∃ T₀ : ℕ, ∀ T ≥ T₀, ∃ σ, S.IsSubgamePerfectFor T σ ∧
      ∀ i, |(S.finitelyRepeated T).payoff σ i - v i| < ε :=
  folk_subgamePerfect_of_playerSpecific hb hm hS hv.1
    (RepeatedGame.allowsPlayerSpecificPunishments_pureIR hb hne hv) hε

/-- The theorem of Benoît and Krishna for finitely many actions and a set of feasible payoffs with
full dimension.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), Proposition 4.4.2. -/
theorem folk_subgamePerfect_of_interior [Finite N] [∀ i, Finite (S.strategy i)]
    (hS : ∀ i, ∃ a b, S.IsNashEquilibrium a ∧ S.IsNashEquilibrium b ∧ S.payoff a i < S.payoff b i)
    (hint : (interior S.feasiblePayoffs).Nonempty) {v : N → ℝ} (hv : v ∈ S.pureIR) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ T₀ : ℕ, ∀ T ≥ T₀, ∃ σ, S.IsSubgamePerfectFor T σ ∧
      ∀ i, |(S.finitelyRepeated T).payoff σ i - v i| < ε := by
  have : Nonempty S.Profile :=
    Set.range_nonempty_iff_nonempty.mp (convexHull_nonempty_iff.mp ⟨v, hv.1⟩)
  have hb (i : N) : S.BoundedPayoff i := by
    obtain ⟨M, hM⟩ := (Set.finite_range fun a : S.Profile => |S.payoff a i|).bddAbove
    exact ⟨M, fun a => hM ⟨a, rfl⟩⟩
  let (i : N) : TopologicalSpace (S.strategy i) := ⊥
  have (i : N) : DiscreteTopology (S.strategy i) := ⟨rfl⟩
  exact folk_subgamePerfect_minmax hb
    (fun i => exists_isPureMinmax continuous_of_discreteTopology i) hS
    (nonEquivalentUtilities_of_interior hint) hv hε

end

end GameTheoryLib.FinitelyRepeated
