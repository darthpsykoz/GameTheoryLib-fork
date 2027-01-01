module

public import GameTheoryLib.Information.Bayesian.Defs
public import GameTheoryLib.Repeated.Finite.Defs

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A little irrationality makes players cooperate

The prisoners' dilemma is played a fixed number of times. If all players are rational, and this is
common knowledge, then nobody ever cooperates. Now each player can be *stubborn* with a small
probability. Only the player knows this. A stubborn player cooperates until somebody does not
cooperate, and then never again.

Then it can be an equilibrium that rational players imitate the stubborn ones. All players cooperate
until the last round, even if nobody is stubborn. The reason is that a rational player wants to meet
stubborn opponents in the last round.

The stage game can have any number of players. Each player has an action `e i` that is always the
best one, but all players like the profile `x` at least as much as `e`. The plan is an equilibrium
if and only if the gain from leaving `x` once is not larger than the gain from stubborn opponents in
the last round (`isBayesianEquilibrium_imitation_iff`). This does not depend on the number of
rounds.
-/

namespace GameTheoryLib

namespace FinitelyRepeated

public section

open BayesianGame Convexity Function MathlibExtras Set StrategicGame

variable {N : Type*} {S : StrategicGame N ℝ} {x e : S.Profile} {T : ℕ}

open Classical in
/-- The **trigger strategy**: play `x`, until somebody does not play `x`. Then play `e` forever. -/
@[expose] noncomputable def trigger (x e : S.Profile) (T : ℕ) : (S.finitelyRepeated T).Profile :=
  fun i _ h => if ∀ k, h k = x then x i else e i

/-- A rational player *imitates* the trigger strategy until the last round, and then plays `e`. -/
@[expose] noncomputable def imitation (x e : S.Profile) (T : ℕ) : (S.finitelyRepeated T).Profile :=
  fun i t h => if t + 1 < T then trigger x e T i t h else e i

/-- The actions in the last round. Here `c i` says if player `i` is stubborn. -/
@[expose] def lastRound (x e : S.Profile) (c : N → Bool) : S.Profile :=
  fun i => if c i then x i else e i

open Classical in
/-- The repeated game with stubborn players. Player `i` knows if `c i` is true, that is, if this
player is stubborn. The payoff of a stubborn player is `1` if the player follows the trigger
strategy in all rounds, and `0` otherwise. The other players have the average payoff of the rounds.

Reference: Geanakoplos, *Common Knowledge* (1994), §12, after Kreps, Milgrom, Roberts and Wilson
(1982). -/
@[expose] noncomputable def stubbornGame (S : StrategicGame N ℝ) (x e : S.Profile) (T : ℕ)
    (prior : StdSimplex ℝ (N → Bool)) : BayesianGame N fun _ => Bool where
  action i _ := (S.finitelyRepeated T).strategy i
  prior := prior
  payoff c σ i :=
    if c i then
      if ∀ t < T, S.play (T := T) σ t i = trigger x e T i t fun k => S.play (T := T) σ k then 1
      else 0
    else (S.finitelyRepeated T).payoff σ i

/-- The plan of each type: stubborn players follow the trigger strategy, and the others imitate it.
-/
@[expose] noncomputable def plans (x e : S.Profile) (T : ℕ) (i : N) (stubborn : Bool) :
    (S.finitelyRepeated T).strategy i :=
  if stubborn then trigger x e T i else imitation x e T i

private theorem plans_early {i : N} {b : Bool} {t : ℕ} (ht : t + 1 < T)
    (h : Fin t → S.Profile) : plans x e T i b t h = trigger x e T i t h := by
  cases b <;> simp [plans, imitation, ht]

private theorem trigger_of_eq {i : N} {t : ℕ} {h : Fin t → S.Profile} (hh : ∀ k, h k = x) :
    trigger x e T i t h = x i := by
  rw [trigger, ite_eq_left hh]

private theorem trigger_of_ne {i : N} {t : ℕ} {h : Fin t → S.Profile} {k : Fin t} (hk : h k ≠ x) :
    trigger x e T i t h = e i := by
  rw [trigger, ite_eq_right fun hh => hk (hh k)]

private theorem plans_of_ne {i : N} {b : Bool} {t : ℕ} {h : Fin t → S.Profile} {k : Fin t}
    (hk : h k ≠ x) : plans x e T i b t h = e i := by
  cases b
  · by_cases ht : t + 1 < T <;> simp [plans, imitation, ht, trigger_of_ne hk]
  · simp [plans, trigger_of_ne hk]

private theorem plans_last {c : N → Bool} {t : ℕ} (ht : t + 1 = T) {h : Fin t → S.Profile}
    (hh : ∀ k, h k = x) : (fun i => plans x e T i (c i) t h) = lastRound x e c := by
  funext i
  cases hc : c i <;> simp [plans, imitation, lastRound, ht, hc, trigger_of_eq hh]

/-- **All players cooperate until the last round**, whoever is stubborn.

Reference: Geanakoplos, *Common Knowledge* (1994), §12. -/
theorem play_plans (c : N → Bool) {t : ℕ} (ht : t + 1 < T) :
    S.play (T := T) (fun i => plans x e T i (c i)) t = x := by
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    rw [play_eq]
    funext i
    rw [plans_early ht, trigger_of_eq fun k => ih k k.2 (by omega)]

/-- In the last round, only the stubborn players cooperate. -/
theorem play_plans_last (c : N → Bool) {t : ℕ} (ht : t + 1 = T) :
    S.play (T := T) (fun i => plans x e T i (c i)) t = lastRound x e c := by
  rw [play_eq]
  exact plans_last ht fun k => play_plans c (by omega)

variable [DecidableEq N]

private theorem play_dev (c : N → Bool) (i : N) (τ : (S.finitelyRepeated T).strategy i) (t : ℕ) :
    S.play (T := T) (deviate (G := S.finitelyRepeated T) (fun j => plans x e T j (c j)) i τ) t =
      deviate (fun j => plans x e T j (c j) t fun k : Fin t => S.play (T := T)
        (deviate (G := S.finitelyRepeated T) (fun j => plans x e T j (c j)) i τ) k) i
        (τ t fun k : Fin t => S.play (T := T)
          (deviate (G := S.finitelyRepeated T) (fun j => plans x e T j (c j)) i τ) k) :=
  play_deviate (S := S) (T := T) (fun j => plans x e T j (c j)) i τ t

/-- Before the last round, the path after a deviation does not depend on the types. -/
private theorem play_dev_congr (c c' : N → Bool) (i : N) (τ : (S.finitelyRepeated T).strategy i)
    {t : ℕ} (ht : t + 1 < T) :
    S.play (T := T) (deviate (G := S.finitelyRepeated T) (fun j => plans x e T j (c j)) i τ) t =
      S.play (T := T)
        (deviate (G := S.finitelyRepeated T) (fun j => plans x e T j (c' j)) i τ) t := by
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    have hh : (fun k : Fin t => S.play (T := T)
        (deviate (G := S.finitelyRepeated T) (fun j => plans x e T j (c j)) i τ) k) =
        fun k : Fin t => S.play (T := T)
          (deviate (G := S.finitelyRepeated T) (fun j => plans x e T j (c' j)) i τ) k :=
      funext fun k => ih k k.2 (by omega)
    rw [play_dev, play_dev c', hh]
    simp only [plans_early ht]

omit [DecidableEq N] in
/-- The sum of the payoffs if everybody follows the plan. -/
private theorem payoff_plans {n : ℕ} (c : N → Bool) (i : N) :
    (S.finitelyRepeated (n + 1)).payoff (fun j => plans x e (n + 1) j (c j)) i =
      (n * S.payoff x i + S.payoff (lastRound x e c) i) / (n + 1 : ℕ) := by
  rw [payoff_eq, Finset.sum_range_succ, play_plans_last c rfl,
    Finset.sum_congr rfl fun t ht => by
      rw [play_plans c (Nat.succ_lt_succ (Finset.mem_range.1 ht))]]
  simp

/-- A deviation either has no consequence before the last round, or there is a first round `k`. -/
private theorem payoff_dev {n : ℕ} (he : ∀ i (a : S.Profile), S.payoff a i ≤
    S.payoff (deviate a i (e i)) i) (i : N)
    (τ : (S.finitelyRepeated (n + 1)).strategy i) :
    (∀ c : N → Bool, c i = false → (S.finitelyRepeated (n + 1)).payoff
      (deviate (G := S.finitelyRepeated (n + 1)) (fun j => plans x e (n + 1) j (c j)) i τ) i ≤
        (n * S.payoff x i + S.payoff (lastRound x e c) i) / (n + 1 : ℕ)) ∨
    ∃ k < n, ∃ b, deviate x i b ≠ x ∧ ∀ c : N → Bool, (S.finitelyRepeated (n + 1)).payoff
      (deviate (G := S.finitelyRepeated (n + 1)) (fun j => plans x e (n + 1) j (c j)) i τ) i ≤
        (k * S.payoff x i + S.payoff (deviate x i b) i + (n - k : ℕ) * S.payoff e i) /
          (n + 1 : ℕ) := by
  set y : (N → Bool) → ℕ → S.Profile := fun c => S.play (T := n + 1)
    (deviate (G := S.finitelyRepeated (n + 1)) (fun j => plans x e (n + 1) j (c j)) i τ) with hy
  have hT : (0 : ℝ) < (n + 1 : ℕ) := by positivity
  by_cases hall : ∀ c, ∀ t < n, y c t = x
  · refine .inl fun c hc => ?_
    rw [payoff_eq]
    refine div_le_div_of_nonneg_right ?_ hT.le
    rw [Finset.sum_range_succ, Finset.sum_congr rfl fun t ht => by
      rw [show S.play _ t = x from hall c t (Finset.mem_range.1 ht)], play_dev,
      plans_last rfl fun k => hall c k k.2]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    refine add_le_add_right ((he i _).trans_eq ?_) _
    congr 1
    funext j
    by_cases hj : j = i
    · subst hj
      simp [deviate, lastRound, hc]
    · simp [deviate, hj]
  · push Not at hall
    obtain ⟨c₀, hall⟩ := hall
    classical
    let k := Nat.find hall
    obtain ⟨hkn, hk⟩ : k < n ∧ y c₀ k ≠ x := Nat.find_spec hall
    have hbefore (c : N → Bool) (l : ℕ) (hl : l < k) : y c l = x := by
      have : y c l = y c₀ l := play_dev_congr c c₀ i τ (by omega)
      rw [this]
      by_contra h
      exact Nat.find_min hall hl ⟨hl.trans hkn, h⟩
    have hat (c : N → Bool) : y c k = deviate x i (τ k fun _ => x) := by
      have hh : (fun l : Fin k => y c l) = fun _ => x := funext fun l => hbefore c l l.2
      change S.play _ k = _
      rw [play_dev]
      change deviate (fun j => plans x e (n + 1) j (c j) k fun l : Fin k => y c l) i
        (τ k fun l : Fin k => y c l) = _
      rw [hh]
      simp only [plans_early (T := n + 1) (show k + 1 < n + 1 by omega), trigger_of_eq,
        implies_true]
    have hdev : deviate x i (τ k fun _ => x) ≠ x := hat c₀ ▸ hk
    refine .inr ⟨k, hkn, _, hdev, fun c => ?_⟩
    have hafter (t : ℕ) (ht : k < t) : S.payoff (y c t) i ≤ S.payoff e i := by
      have h₁ : y c t = deviate e i (τ t fun l : Fin t => y c l) := by
        change S.play _ t = _
        rw [play_dev]
        congr 1
        funext j
        exact plans_of_ne (k := ⟨k, ht⟩) (by
          change y c k ≠ x
          rwa [hat c])
      refine (he i _).trans_eq ?_
      rw [h₁]
      congr 1
      funext j
      by_cases hj : j = i
      · subst hj
        simp [deviate]
      · simp [deviate, hj]
    rw [payoff_eq]
    refine div_le_div_of_nonneg_right ?_ hT.le
    change ∑ t ∈ Finset.range (n + 1), S.payoff (y c t) i ≤ _
    rw [← Finset.sum_range_add_sum_Ico _ (show k + 1 ≤ n + 1 by omega), Finset.sum_range_succ,
      Finset.sum_congr rfl fun l hl => by rw [hbefore c l (Finset.mem_range.1 hl)], hat]
    refine add_le_add (by simp) ?_
    refine (Finset.sum_le_card_nsmul _ _ (S.payoff e i) fun t ht =>
      hafter t (Finset.mem_Ico.1 ht).1).trans_eq ?_
    rw [Nat.card_Ico, nsmul_eq_mul, Nat.add_sub_add_right]

/-- The best deviation: leave `x` in the round before the last one, and then play `e`. -/
private theorem exists_payoff_dev {m : ℕ} (i : N) {b : S.strategy i} (hb : deviate x i b ≠ x) :
    ∃ τ : (S.finitelyRepeated (m + 1 + 1)).strategy i, ∀ c : N → Bool,
      (S.finitelyRepeated (m + 1 + 1)).payoff (deviate (G := S.finitelyRepeated (m + 1 + 1))
        (fun j => plans x e (m + 1 + 1) j (c j)) i τ) i =
          (m * S.payoff x i + S.payoff (deviate x i b) i + S.payoff e i) / (m + 1 + 1 : ℕ) := by
  let τ : (S.finitelyRepeated (m + 1 + 1)).strategy i :=
    fun t _ => if t < m then x i else if t = m then b else e i
  refine ⟨τ, fun c => ?_⟩
  set y : ℕ → S.Profile := S.play (T := m + 1 + 1)
    (deviate (G := S.finitelyRepeated (m + 1 + 1)) (fun j => plans x e (m + 1 + 1) j (c j)) i τ)
    with hy
  have hearly (t : ℕ) (ht : t ≤ m) (hh : ∀ l < t, y l = x) :
      y t = deviate x i (if t < m then x i else if t = m then b else e i) := by
    change S.play _ t = _
    rw [play_dev]
    change deviate (fun j => plans x e (m + 1 + 1) j (c j) t fun l : Fin t => y l) i _ = _
    simp only [plans_early (T := m + 1 + 1) (show t + 1 < m + 1 + 1 by omega),
      trigger_of_eq fun l : Fin t => hh l l.2, τ]
  have hbefore (t : ℕ) (ht : t < m) : y t = x := by
    induction t using Nat.strong_induction_on with
    | _ t ih =>
      rw [hearly t ht.le fun l hl => ih l hl (hl.trans ht), ite_eq_left ht, deviate_eq_self]
  have hat : y m = deviate x i b := by
    rw [hearly m le_rfl hbefore, ite_eq_right (lt_irrefl m), ite_eq_left rfl]
  have hafter : y (m + 1) = e := by
    change S.play _ (m + 1) = _
    rw [play_dev]
    have h₁ : (fun j => plans x e (m + 1 + 1) j (c j) (m + 1) fun l : Fin (m + 1) => y l) = e :=
      funext fun j => plans_of_ne (k := Fin.last m) (by
        change y m ≠ x
        rwa [hat])
    have h₂ : τ (m + 1) (fun l : Fin (m + 1) => y l) = e i := by simp [τ]
    change deviate (fun j => plans x e (m + 1 + 1) j (c j) (m + 1) fun l : Fin (m + 1) => y l) i
      (τ (m + 1) fun l : Fin (m + 1) => y l) = e
    rw [h₁, h₂, deviate_eq_self]
  rw [payoff_eq]
  change (∑ t ∈ Finset.range (m + 1 + 1), S.payoff (y t) i) / _ = _
  rw [Finset.sum_range_succ, Finset.sum_range_succ, hat, hafter,
    Finset.sum_congr rfl fun l hl => by rw [hbefore l (Finset.mem_range.1 hl)]]
  simp

omit [DecidableEq N] in
private theorem indicator_mono_of_forall {A : Set (N → Bool)} {f g : (N → Bool) → ℝ}
    {c : N → Bool} (h : c ∈ A → f c ≤ g c) : A.indicator f c ≤ A.indicator g c := by
  by_cases hc : c ∈ A
  · simpa [hc] using h hc
  · simp [hc]

variable [Fintype N] {prior : StdSimplex ℝ (N → Bool)}

/-- What a rational player expects in the last round if everybody follows the plan. This payoff
depends on the probability that the others are stubborn. -/
@[expose] noncomputable def lastPayoff (S : StrategicGame N ℝ) (x e : S.Profile)
    (prior : StdSimplex ℝ (N → Bool)) (i : N) : ℝ :=
  (condOn prior {c | c i = false}).iConvexComb fun c => S.payoff (lastRound x e c) i

open Classical in
/-- **A little irrationality makes players cooperate.** Let `e i` be the best action of each player
`i`, whatever the others do. Let all players like `x` at least as much as `e`. Then, for at least
two rounds, the following is an equilibrium if and only if nobody gains from leaving `x` in the last
but one round: the rational players imitate the stubborn ones until the last round. The condition
does not depend on the number of rounds.

Reference: Geanakoplos, *Common Knowledge* (1994), §12, for the prisoners' dilemma. -/
theorem isBayesianEquilibrium_imitation_iff {n : ℕ} (hn : 1 ≤ n)
    (he : ∀ i (a : S.Profile), S.payoff a i ≤ S.payoff (deviate a i (e i)) i)
    (hx : ∀ i, S.payoff e i ≤ S.payoff x i) :
    (stubbornGame S x e (n + 1) prior).IsBayesianEquilibrium
        ((stubbornGame S x e (n + 1) prior).pure (plans x e (n + 1))) ↔
      ∀ i, (stubbornGame S x e (n + 1) prior).typeWeight i false ≠ 0 →
        ∀ b, deviate x i b ≠ x →
          S.payoff (deviate x i b) i + S.payoff e i ≤ S.payoff x i + lastPayoff S x e prior i := by
  set G := stubbornGame S x e (n + 1) prior with hG
  have hT : (0 : ℝ) < (n + 1 : ℕ) := by positivity
  -- The payoffs of a rational player, for each profile of types.
  have hbase (i : N) (c : N → Bool) (hc : c i = false) :
      G.statePayoff (G.pure (plans x e (n + 1))) i c =
        (n * S.payoff x i + S.payoff (lastRound x e c) i) / (n + 1 : ℕ) := by
    refine (G.statePayoff_pure (plans x e (n + 1)) i c).trans ?_
    change (if c i then _ else _) = _
    rw [hc]
    exact payoff_plans c i
  have hdev (i : N) (c : N → Bool) (hc : c i = false)
      (τ : (S.finitelyRepeated (n + 1)).strategy i) :
      G.statePayoff (G.deviateAt (G.pure (plans x e (n + 1))) i false (.single τ)) i c =
        (S.finitelyRepeated (n + 1)).payoff
          (deviate (G := S.finitelyRepeated (n + 1)) (fun j => plans x e (n + 1) j (c j)) i τ)
            i := by
    have h := G.statePayoff_deviateAt_pure (plans x e (n + 1)) i c τ
    rw [hc] at h
    rw [h]
    change (if c i then _ else _) = _
    rw [hc]
    rfl
  have hind (i : N) (f : (N → Bool) → ℝ) :
      G.prior.iConvexComb ({c | c i = false}.indicator f) =
        G.typeWeight i false * (condOn prior {c | c i = false}).iConvexComb f :=
    (eventWeight_mul_iConvexComb_condOn _ _ _).symm
  have hplan (i : N) : G.prior.iConvexComb ({c | c i = false}.indicator
      (G.statePayoff (G.pure (plans x e (n + 1))) i)) =
        G.typeWeight i false *
          ((n * S.payoff x i + lastPayoff S x e prior i) / (n + 1 : ℕ)) := by
    rw [indicator_congr (g := fun c => ((n + 1 : ℕ) : ℝ)⁻¹ * (S.payoff (lastRound x e c) i +
      n * S.payoff x i)) fun c hc => by rw [hbase i c hc]; ring, hind, iConvexComb_const_mul,
      iConvexComb_add_const, lastPayoff]
    ring
  constructor
  · intro h i hw b hb
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    obtain ⟨τ, hτ⟩ := exists_payoff_dev (e := e) (m := m) i hb
    have h₁ := G.interimPayoff_le_iff.1 (h i false τ)
    rw [hplan, indicator_congr (g := fun _ => (m * S.payoff x i + S.payoff (deviate x i b) i +
      S.payoff e i) / (m + 1 + 1 : ℕ)) fun c hc => by rw [hdev i c hc, hτ], hind,
      iConvexComb_const] at h₁
    have h₂ := le_of_mul_le_mul_left h₁ ((G.typeWeight_nonneg i false).lt_of_ne' hw)
    rw [div_le_div_iff_of_pos_right hT] at h₂
    push_cast at h₂
    linarith
  · intro h i τ a
    cases τ with
    | true =>
      refine G.interimPayoff_le_iff.2 (iConvexComb_mono fun c _ => indicator_mono_of_forall ?_)
      intro hc
      have hc : c i = true := hc
      have h₁ : G.statePayoff (G.pure (plans x e (n + 1))) i c = 1 := by
        refine (G.statePayoff_pure (plans x e (n + 1)) i c).trans ?_
        change (if c i then _ else _) = _
        rw [hc, ite_eq_left rfl]
        refine ite_eq_left fun t _ => ?_
        have := congrFun (play_eq (S := S) (T := n + 1)
          (fun j => plans x e (n + 1) j (c j)) t) i
        rw [this, hc]
        rfl
      have h₂ := G.statePayoff_deviateAt_pure (plans x e (n + 1)) i c a
      rw [hc] at h₂
      rw [h₁, h₂]
      change (if c i then _ else _) ≤ _
      rw [hc, ite_eq_left rfl]
      split_ifs <;> norm_num
    | false =>
      by_cases hw : G.typeWeight i false = 0
      · have h₀ (σ : G.Profile) : G.interimPayoff σ i false = 0 := by
          rw [interimPayoff, hw, div_zero]
        exact (h₀ _).trans_le (h₀ _).ge
      refine G.interimPayoff_le_iff.2 ?_
      rcases payoff_dev (x := x) (n := n) he i a with hall | ⟨k, hk, b, hb, hall⟩
      · refine iConvexComb_mono fun c _ => indicator_mono_of_forall fun hc => ?_
        exact (hdev i c hc a).trans_le ((hall c hc).trans_eq (hbase i c hc).symm)
      · rw [hplan]
        refine (iConvexComb_mono (g := ({c | c i = false} : Set (N → Bool)).indicator fun _ =>
          (k * S.payoff x i + S.payoff (deviate x i b) i + (n - k : ℕ) * S.payoff e i) /
            (n + 1 : ℕ)) fun c _ => indicator_mono_of_forall fun hc => ?_).trans ?_
        · exact (hdev i c hc a).trans_le (hall c)
        · rw [hind, iConvexComb_const]
          refine mul_le_mul_of_nonneg_left ?_ (G.typeWeight_nonneg i false)
          refine div_le_div_of_nonneg_right ?_ hT.le
          obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_lt hk
          have h₁ := h i hw b hb
          have h₂ := mul_le_mul_of_nonneg_left (hx i) (Nat.cast_nonneg (α := ℝ) l)
          rw [show k + l + 1 - k = l + 1 by omega]
          push_cast
          linarith

end

end FinitelyRepeated

end GameTheoryLib
