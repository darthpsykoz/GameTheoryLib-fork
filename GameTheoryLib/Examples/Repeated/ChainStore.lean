module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The chain store

A chain store meets one possible competitor in each of `N` periods. The competitor stays out or
enters, and then the store concedes or fights. Without entry, the store gets `a > 1`. A fight costs
the store `1`, so it prefers to concede once the competitor is there. The competitor gets `0`
outside, `b` if the store concedes, and `b - 1 < 0` in a fight.

* **The paradox.** If everybody knows this, then each competitor enters and the store always
  concedes, for any number of periods (`eq_of_no_doubt`).
* **Reputation.** With the probability `p`, the store is strong and likes to fight. Then there is a
  perfect Bayesian equilibrium (`isPerfectBayesian`) in which the competitors stay out as long as
  more than `log p / log b` periods remain (`enter_eq_zero`). So even a weak store nearly always
  gets `a` (`le_payoff_weak`).
* If a competitor is indifferent, then it must enter with the probability `1 - 1 / a`. The number
  `1 / a` is only right for `a = 2` (`eq_of_isOptimal`).

Reference: Wilson, *Strategic Models of Entry Deterrence*, in: *Handbook of Game Theory* 1 (1992),
ch. 10, §4, after Selten (1978) and Kreps and Wilson (1982).
-/

namespace GameTheoryLib.Examples.ChainStore

public section

/-- What can happen in one period. -/
inductive Move
  /-- The competitor stays out. -/
  | out
  /-- The competitor enters, and the store concedes. -/
  | concede
  /-- The competitor enters, and the store fights. -/
  | fight
deriving DecidableEq

/-- A plan gives the probability of an action after each history. The latest period comes first. For
the competitors, this is the probability of an entry. For the store, it is the probability of a
fight if the next competitor enters. -/
abbrev Plan := List Move → ℝ

/-- All values of a plan are probabilities. -/
@[expose] def IsPlan (x : Plan) : Prop := ∀ h, 0 ≤ x h ∧ x h ≤ 1

/-- The payoffs of a weak store in one period. -/
@[expose] def weakPay (a : ℝ) : Move → ℝ
  | .out => a
  | .concede => 0
  | .fight => -1

/-- The payoffs of a strong store in one period. -/
@[expose] def strongPay (a : ℝ) : Move → ℝ
  | .out => a
  | .concede => -1
  | .fight => 0

/-- The expected sum of the payoffs `r` of the store in the next `n` periods, after the history `h`.
The competitors use the plan `e`, and the store uses the plan `f`. -/
@[expose] def payoff (r : Move → ℝ) (e f : Plan) : ℕ → List Move → ℝ
  | 0, _ => 0
  | n + 1, h => (1 - e h) * (r .out + payoff r e f n (.out :: h)) +
      e h * (f h * (r .fight + payoff r e f n (.fight :: h)) +
        (1 - f h) * (r .concede + payoff r e f n (.concede :: h)))

/-- The expected sum of the payoffs of the store in this period and the next `n` periods, if a
competitor has just entered after the history `h`. -/
@[expose] def entered (r : Move → ℝ) (e f : Plan) (n : ℕ) (h : List Move) : ℝ :=
  f h * (r .fight + payoff r e f n (.fight :: h)) +
    (1 - f h) * (r .concede + payoff r e f n (.concede :: h))

/-- The plan `f` of a store is optimal after each entry, for a market with `N` periods. -/
@[expose] def IsOptimal (r : Move → ℝ) (e f : Plan) (N : ℕ) : Prop :=
  ∀ n h, h.length + n + 1 = N → ∀ f', IsPlan f' → entered r e f' n h ≤ entered r e f n h

/-- A perfect Bayesian equilibrium of a market with `N` periods. The competitors use the plan `e`. A
weak store uses `w`, and a strong store uses `s`. After each history, `β` is the probability of a
strong store in the eyes of the competitors. It follows Bayes' rule whenever this is possible. All
plans are optimal after each history. -/
structure IsPerfectBayesian (a b p : ℝ) (N : ℕ) (e w s β : Plan) : Prop where
  /-- The entries have probabilities. -/
  enter_mem : IsPlan e
  /-- The fights of a weak store have probabilities. -/
  weak_mem : IsPlan w
  /-- The fights of a strong store have probabilities. -/
  strong_mem : IsPlan s
  /-- The beliefs are probabilities. -/
  belief_mem : IsPlan β
  /-- At the start, a store is strong with the probability `p`. -/
  start : β [] = p
  /-- If nobody enters, then the competitors learn nothing. -/
  out : ∀ h, h.length < N → β (.out :: h) = β h
  /-- Bayes' rule after a fight. -/
  fight : ∀ h, h.length < N →
    β (.fight :: h) * (β h * s h + (1 - β h) * w h) = β h * s h
  /-- Bayes' rule if the store concedes. -/
  concede : ∀ h, h.length < N →
    β (.concede :: h) * (β h * (1 - s h) + (1 - β h) * (1 - w h)) = β h * (1 - s h)
  /-- Each competitor maximizes the own payoff. It is `b` minus the probability of a fight. -/
  enter_le : ∀ h, h.length < N → ∀ x, 0 ≤ x → x ≤ 1 →
    x * (b - (β h * s h + (1 - β h) * w h)) ≤ e h * (b - (β h * s h + (1 - β h) * w h))
  /-- A weak store maximizes the own payoff. -/
  weak : IsOptimal (weakPay a) e w N
  /-- A strong store maximizes the own payoff. -/
  strong : IsOptimal (strongPay a) e s N

/-- A plan that is optimal after each entry is also optimal before the entry. -/
theorem IsOptimal.payoff_le {r : Move → ℝ} {e f : Plan} {N : ℕ} (hf : IsOptimal r e f N)
    (he : IsPlan e) {f' : Plan} (hf' : IsPlan f') :
    ∀ n h, h.length + n = N → payoff r e f' n h ≤ payoff r e f n h
  | 0, _, _ => le_rfl
  | n + 1, h, hN => by
    have h₁ := hf.payoff_le he hf' n (.out :: h) (by simp only [List.length_cons]; omega)
    exact add_le_add (mul_le_mul_of_nonneg_left (by linarith) (by linarith [(he h).2]))
      (mul_le_mul_of_nonneg_left (hf n h (by omega) f' hf') (he h).1)

/-! ### The paradox -/

/-- **The chain-store paradox.** If the store is known to be weak, then each competitor enters and
the store always concedes, for any number `N` of periods.

Reference: Wilson, *Strategic Models of Entry Deterrence* (1992), §4, after Selten (1978). -/
theorem eq_of_no_doubt {a b : ℝ} (hb : 0 < b) {N : ℕ} {e f : Plan} (he : IsPlan e)
    (hf : IsPlan f) (hw : IsOptimal (weakPay a) e f N)
    (hE : ∀ h, h.length < N → ∀ x, 0 ≤ x → x ≤ 1 → x * (b - f h) ≤ e h * (b - f h)) :
    ∀ h, h.length < N → e h = 1 ∧ f h = 0 := by
  have key (n : ℕ) : ∀ h : List Move, h.length + n = N → payoff (weakPay a) e f n h = 0 ∧
      (0 < n → e h = 1 ∧ f h = 0) := by
    induction n with
    | zero => exact fun _ _ => ⟨rfl, fun h => absurd h (lt_irrefl _)⟩
    | succ n ih =>
      intro h hN
      have hlen (m : Move) : (m :: h).length + n = N := by
        simp only [List.length_cons]
        omega
      have h₁ := hw n h (by omega) (fun h' => if h' = h then 0 else f h') fun h' => by
        dsimp only
        split_ifs
        · simp
        · exact hf h'
      -- The change only matters now.
      have hsame (f' : Plan) (hf' : IsPlan f') (m : Move) :
          payoff (weakPay a) e f' n (m :: h) ≤ 0 :=
        (hw.payoff_le he hf' n _ (hlen m)).trans_eq (ih _ (hlen m)).1
      have hlate (m : Move) (k : ℕ) : ∀ h' : List Move, h.length < h'.length →
          payoff (weakPay a) e (fun h' => if h' = h then 0 else f h') k h' =
            payoff (weakPay a) e f k h' := by
        induction k with
        | zero => exact fun _ _ => rfl
        | succ k ihk =>
          intro h' hh'
          have hne : h' ≠ h := fun h₂ => (h₂ ▸ hh').false
          have hlt (m : Move) : h.length < (m :: h').length := by
            simp only [List.length_cons]
            omega
          simp only [payoff, hne, ite_false, ihk _ (hlt _)]
      have hz (m : Move) := (hlate m n (m :: h) (by simp)).trans (ih _ (hlen m)).1
      simp only [entered, hz, (ih _ (hlen _)).1, weakPay, ite_true] at h₁
      have hf₀ : f h = 0 := by linarith [(hf h).1]
      have he₁ : e h = 1 := by
        have h₂ := hE h (by omega) 1 zero_le_one le_rfl
        rw [hf₀, sub_zero] at h₂
        exact le_antisymm (he h).2 (le_of_mul_le_mul_right h₂ hb)
      refine ⟨?_, fun _ => ⟨he₁, hf₀⟩⟩
      simp [payoff, he₁, hf₀, weakPay, (ih _ (hlen _)).1]
  exact fun h hh => (key (N - h.length) h (by omega)).2 (by omega)

/-! ### The equilibrium with a strong store -/

/-- The probability of a strong store, after a history. In the last periods, each fight makes the
store look stronger. A store that concedes is weak. -/
@[expose] noncomputable def belief (b p : ℝ) (N : ℕ) : Plan
  | [] => p
  | .out :: h => belief b p N h
  | .concede :: _ => 0
  | .fight :: h => if belief b p N h = 0 then 0
      else max (belief b p N h) (b ^ (N - (h.length + 1)))

/-- A competitor enters if the belief is low. At the limit, it enters with the probability `x`. -/
@[expose] noncomputable def enter (b p x : ℝ) (N : ℕ) : Plan := fun h =>
  if belief b p N h < b ^ (N - (h.length + 1) + 1) then 1
  else if belief b p N h = b ^ (N - (h.length + 1) + 1) then x else 0

/-- A weak store fights if the belief is high. Otherwise, it fights just often enough to make the
next competitor indifferent. -/
@[expose] noncomputable def weakPlan (b p : ℝ) (N : ℕ) : Plan := fun h =>
  if b ^ (N - (h.length + 1)) ≤ belief b p N h then 1
  else belief b p N h * (1 - b ^ (N - (h.length + 1))) /
    ((1 - belief b p N h) * b ^ (N - (h.length + 1)))

/-- A strong store always fights. -/
@[expose] def strongPlan : Plan := fun _ => 1

/-- The value of the next `n` periods for a weak store, if the belief is `q`. -/
@[expose] noncomputable def value (a b : ℝ) : ℕ → ℝ → ℝ
  | 0, _ => 0
  | n + 1, q => if q < b ^ (n + 1) then 0 else if q = b ^ (n + 1) then 1 else a + value a b n q

variable {a b p : ℝ} {N : ℕ}

private theorem value_nonneg (ha : 1 < a) : ∀ n q, 0 ≤ value a b n q
  | 0, _ => le_rfl
  | n + 1, q => by
    have := value_nonneg ha n q
    simp only [value]
    split_ifs <;> linarith

private theorem one_le_value (ha : 1 < a) {n : ℕ} {q : ℝ} (hq : b ^ (n + 1) ≤ q) :
    1 ≤ value a b (n + 1) q := by
  have := value_nonneg (b := b) ha n q
  simp only [value, hq.not_gt, ite_false]
  split_ifs <;> linarith

private theorem value_eq_zero {n : ℕ} {q : ℝ} (hq : q < b ^ n) : value a b n q = 0 := by
  cases n with
  | zero => rfl
  | succ n => simp [value, hq]

private theorem belief_mem (hb : 0 < b) (hb' : b < 1) (hp : 0 ≤ p) (hp' : p < 1) :
    ∀ h, 0 ≤ belief b p N h ∧ belief b p N h ≤ 1 ∧ (h.length < N → belief b p N h < 1)
  | [] => ⟨hp, hp'.le, fun _ => hp'⟩
  | .out :: h => by
    obtain ⟨h₁, h₂, h₃⟩ := belief_mem hb hb' hp hp' h
    exact ⟨h₁, h₂, fun hl => h₃ (by simp only [List.length_cons] at hl; omega)⟩
  | .concede :: h => ⟨le_rfl, zero_le_one, fun _ => zero_lt_one⟩
  | .fight :: h => by
    obtain ⟨h₁, h₂, h₃⟩ := belief_mem hb hb' hp hp' h
    simp only [belief]
    split_ifs with h₀
    · exact ⟨le_rfl, zero_le_one, fun _ => zero_lt_one⟩
    · refine ⟨h₁.trans (le_max_left _ _), max_le h₂ (pow_le_one₀ hb.le hb'.le), fun hl => ?_⟩
      simp only [List.length_cons] at hl
      exact max_lt (h₃ (by omega)) (pow_lt_one₀ hb.le hb' (by omega))

private theorem enter_mem {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) : IsPlan (enter b p x N) := by
  intro h
  simp only [enter]
  split_ifs <;> constructor <;> linarith

private theorem weakPlan_mem (hb : 0 < b) (hb' : b < 1) (hp : 0 ≤ p) (hp' : p < 1) :
    IsPlan (weakPlan b p N) := by
  intro h
  obtain ⟨h₁, -, -⟩ := belief_mem (N := N) hb hb' hp hp' h
  have hpow : 0 < b ^ (N - (h.length + 1)) := pow_pos hb _
  have hpow' : b ^ (N - (h.length + 1)) ≤ 1 := pow_le_one₀ hb.le hb'.le
  simp only [weakPlan]
  split_ifs with hq
  · exact ⟨zero_le_one, le_rfl⟩
  · rw [not_le] at hq
    have hd : 0 < (1 - belief b p N h) * b ^ (N - (h.length + 1)) :=
      mul_pos (by linarith) hpow
    refine ⟨div_nonneg (mul_nonneg h₁ (by linarith)) hd.le, (div_le_one hd).2 ?_⟩
    nlinarith

/-- The probability of a fight, in the eyes of the competitor. -/
private theorem chance_eq (hb : 0 < b) (hb' : b < 1) {h : List Move}
    (hq : belief b p N h < b ^ (N - (h.length + 1))) :
    belief b p N h * 1 + (1 - belief b p N h) * weakPlan b p N h =
      belief b p N h / b ^ (N - (h.length + 1)) := by
  have hpow : 0 < b ^ (N - (h.length + 1)) := pow_pos hb _
  have hpow' : b ^ (N - (h.length + 1)) ≤ 1 := pow_le_one₀ hb.le hb'.le
  have h₁ : 1 - belief b p N h ≠ 0 := by linarith
  simp only [weakPlan, hq.not_ge, ite_false]
  field_simp
  ring

/-- No plan gives a weak store more than the value, and the equilibrium plan reaches it. -/
private theorem payoff_weak (ha : 1 < a) (hb : 0 < b) (hb' : b < 1) (hp : 0 ≤ p) (hp' : p < 1)
    (n : ℕ) : ∀ h : List Move, h.length + n = N → ∀ f, IsPlan f →
      (payoff (weakPay a) (enter b p (1 - 1 / a) N) f n h ≤ value a b n (belief b p N h) ∧
      payoff (weakPay a) (enter b p (1 - 1 / a) N) (weakPlan b p N) n h =
        value a b n (belief b p N h)) ∧ ∀ m, n = m + 1 →
      entered (weakPay a) (enter b p (1 - 1 / a) N) f m h ≤
        entered (weakPay a) (enter b p (1 - 1 / a) N) (weakPlan b p N) m h := by
  have ha₀ : 0 < a := by linarith
  have hx : 0 ≤ 1 - 1 / a := by
    rw [sub_nonneg, div_le_one ha₀]
    exact ha.le
  have hx' : 1 - 1 / a ≤ 1 := by
    have : 0 < 1 / a := by positivity
    linarith
  induction n with
  | zero => exact fun _ _ _ _ => ⟨⟨le_rfl, rfl⟩, fun m hm => absurd hm (by omega)⟩
  | succ n ih =>
    intro h hN f hf
    have hlen (m : Move) : (m :: h).length + n = N := by
      simp only [List.length_cons]
      omega
    obtain ⟨hq, -, hq'⟩ := belief_mem (N := N) hb hb' hp hp' h
    have hq' := hq' (by omega)
    have hn : N - (h.length + 1) = n := by omega
    have hw := weakPlan_mem (N := N) hb hb' hp hp'
    set q := belief b p N h with hq_def
    have hpow : 0 < b ^ n := pow_pos hb n
    have hpow' : b ^ (n + 1) < b ^ n := pow_lt_pow_right_of_lt_one₀ hb hb' (Nat.lt_succ_self n)
    -- The value right after an entry.
    let v : ℝ := if b ^ n ≤ q then value a b n q - 1 else 0
    have hfight : value a b n (belief b p N (.fight :: h)) - 1 ≤ v ∧
        (weakPlan b p N h ≠ 0 → value a b n (belief b p N (.fight :: h)) - 1 = v) := by
      simp only [belief, ← hq_def, hn, v]
      rcases hq.eq_or_lt with h₀ | h₀
      · have h₁ : ¬ b ^ n ≤ q := by linarith
        rw [ite_eq_left h₀.symm, ite_eq_right h₁, value_eq_zero hpow]
        refine ⟨by norm_num, fun h₂ => absurd ?_ h₂⟩
        simp only [weakPlan, ← hq_def, hn, h₁, ite_false]
        simp [← h₀]
      · rw [ite_eq_right h₀.ne']
        split_ifs with h₁
        · rw [max_eq_left h₁]
          exact ⟨le_rfl, fun _ => rfl⟩
        · rw [max_eq_right (not_le.1 h₁).le]
          cases n with
          | zero =>
            refine ⟨by norm_num [value], fun h₂ => absurd ?_ h₂⟩
            simp only [weakPlan, ← hq_def, hn, h₁, ite_false]
            simp
          | succ n => simp [value]
    have hv₀ : 0 ≤ v ∧ (weakPlan b p N h ≠ 1 → v = 0) := by
      simp only [v]
      split_ifs with h₁
      · refine ⟨?_, fun h₂ => absurd ?_ h₂⟩
        · cases n with
          | zero => linarith [pow_zero b]
          | succ n => linarith [one_le_value ha h₁]
        · simp [weakPlan, ← hq_def, hn, h₁]
      · exact ⟨le_rfl, fun _ => rfl⟩
    have hzero : value a b n (belief b p N (.concede :: h)) = 0 := value_eq_zero hpow
    have hle : entered (weakPay a) (enter b p (1 - 1 / a) N) f n h ≤ v := by
      have h₁ := (ih _ (hlen .fight) f hf).1.1
      have h₂ := (ih _ (hlen .concede) f hf).1.1
      rw [hzero] at h₂
      have h₃ := mul_le_mul_of_nonneg_left
        (show -1 + payoff (weakPay a) (enter b p (1 - 1 / a) N) f n (.fight :: h) ≤ v by
          linarith [hfight.1]) (hf h).1
      have h₄ := mul_le_mul_of_nonneg_left
        (show 0 + payoff (weakPay a) (enter b p (1 - 1 / a) N) f n (.concede :: h) ≤ v by
          linarith [hv₀.1]) (sub_nonneg.2 (hf h).2)
      simp only [entered, weakPay]
      linarith
    have heq : entered (weakPay a) (enter b p (1 - 1 / a) N) (weakPlan b p N) n h = v := by
      have h₁ := (ih _ (hlen .fight) _ hw).1.2
      have h₂ := (ih _ (hlen .concede) _ hw).1.2
      simp only [entered, weakPay, h₁, h₂, hzero]
      have h₃ : weakPlan b p N h * (-1 + value a b n (belief b p N (.fight :: h))) =
          weakPlan b p N h * v := by
        by_cases h₄ : weakPlan b p N h = 0
        · simp [h₄]
        · rw [← hfight.2 h₄]
          ring
      have h₅ : (1 - weakPlan b p N h) * v = 0 := by
        by_cases h₄ : weakPlan b p N h = 1
        · simp [h₄]
        · rw [hv₀.2 h₄, mul_zero]
      linarith
    -- Before the entry.
    have hstep : enter b p (1 - 1 / a) N h * v +
        (1 - enter b p (1 - 1 / a) N h) * (a + value a b n q) = value a b (n + 1) q := by
      simp only [enter, ← hq_def, hn, value, v]
      rcases lt_trichotomy q (b ^ (n + 1)) with h₁ | h₁ | h₁
      · have h₂ : ¬ b ^ n ≤ q := by linarith
        simp [h₁, h₂]
      · have h₂ : ¬ b ^ n ≤ q := by linarith
        have h₃ : ¬ q < b ^ (n + 1) := h₁.not_lt
        rw [ite_eq_right h₃, ite_eq_left h₁, ite_eq_right h₂, ite_eq_right h₃, ite_eq_left h₁,
          value_eq_zero (not_le.1 h₂)]
        field_simp
        ring
      · simp [h₁.not_gt, h₁.ne']
    have he := enter_mem (b := b) (p := p) (N := N) hx hx' h
    have hout (g : Plan) (hg : IsPlan g) := (ih _ (hlen .out) g hg).1
    simp only [belief, ← hq_def] at hout
    refine ⟨⟨?_, ?_⟩, fun m hm => ?_⟩
    · rw [← hstep]
      have h₁ := mul_le_mul_of_nonneg_left hle he.1
      have h₂ := mul_le_mul_of_nonneg_left (hout f hf).1 (sub_nonneg.2 he.2)
      simp only [entered, weakPay] at h₁
      simp only [payoff, weakPay]
      linarith
    · rw [← hstep, ← heq, ← (hout _ hw).2]
      simp only [payoff, entered, weakPay]
      ring
    · obtain rfl : n = m := by omega
      exact hle.trans_eq heq.symm

/-- To concede never helps a strong store. -/
private theorem payoff_strong (ha : 0 ≤ a) (hb : 0 < b) {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1)
    (n : ℕ) : ∀ h : List Move, h.length + n = N → ∀ f, IsPlan f →
      (0 ≤ payoff (strongPay a) (enter b p x N) strongPlan n h ∧
      (belief b p N h = 0 → payoff (strongPay a) (enter b p x N) strongPlan n h = 0) ∧
      payoff (strongPay a) (enter b p x N) f n h ≤
        payoff (strongPay a) (enter b p x N) strongPlan n h) ∧ ∀ m, n = m + 1 →
      entered (strongPay a) (enter b p x N) f m h ≤
        entered (strongPay a) (enter b p x N) strongPlan m h := by
  induction n with
  | zero => exact fun _ _ _ _ => ⟨⟨le_rfl, fun _ => rfl, le_rfl⟩, fun m hm => absurd hm (by omega)⟩
  | succ n ih =>
    intro h hN f hf
    have hlen (m : Move) : (m :: h).length + n = N := by
      simp only [List.length_cons]
      omega
    obtain ⟨⟨h₁, h₂, h₃⟩, -⟩ := ih _ (hlen .fight) f hf
    obtain ⟨⟨-, h₄, h₅⟩, -⟩ := ih _ (hlen .concede) f hf
    obtain ⟨⟨h₆, h₇, h₈⟩, -⟩ := ih _ (hlen .out) f hf
    rw [h₄ rfl] at h₅
    have he := enter_mem (b := b) (p := p) (N := N) hx hx' h
    have hle : entered (strongPay a) (enter b p x N) f n h ≤
        entered (strongPay a) (enter b p x N) strongPlan n h := by
      have h₉ := mul_le_mul_of_nonneg_left h₃ (hf h).1
      have h₁₀ := mul_le_mul_of_nonneg_left
        (show -1 + payoff (strongPay a) (enter b p x N) f n (.concede :: h) ≤
          payoff (strongPay a) (enter b p x N) strongPlan n (.fight :: h) by linarith)
        (sub_nonneg.2 (hf h).2)
      simp only [entered, strongPay, strongPlan]
      linarith
    refine ⟨⟨?_, fun hq => ?_, ?_⟩, fun m hm => ?_⟩
    · simp only [payoff, strongPay, strongPlan, sub_self, zero_mul, one_mul, add_zero, zero_add]
      exact add_nonneg (mul_nonneg (sub_nonneg.2 he.2) (add_nonneg ha h₆)) (mul_nonneg he.1 h₁)
    · have he₁ : enter b p x N h = 1 := by simp [enter, hq, pow_pos hb]
      have hq' : belief b p N (.fight :: h) = 0 := by simp [belief, hq]
      simp [payoff, he₁, strongPay, strongPlan, h₂ hq']
    · have h₉ := mul_le_mul_of_nonneg_left hle he.1
      have h₁₀ := mul_le_mul_of_nonneg_left h₈ (sub_nonneg.2 he.2)
      simp only [entered] at h₉
      simp only [payoff]
      linarith
    · obtain rfl : n = m := by omega
      exact hle

/-- **The equilibrium of the chain store.** Let `a > 1`, `0 < b < 1` and `0 ≤ p < 1`, and let an
indifferent competitor enter with the probability `1 - 1 / a`. Then the plans are a perfect Bayesian
equilibrium, for any number of periods. The chapter has the probability `1 / a` instead, and it only
asks for `a > 0`.

Reference: Wilson, *Strategic Models of Entry Deterrence* (1992), §4, corrected. -/
theorem isPerfectBayesian (ha : 1 < a) (hb : 0 < b) (hb' : b < 1) (hp : 0 ≤ p) (hp' : p < 1)
    (N : ℕ) : IsPerfectBayesian a b p N (enter b p (1 - 1 / a) N) (weakPlan b p N) strongPlan
      (belief b p N) := by
  have ha₀ : 0 < a := by linarith
  have hx : 0 ≤ 1 - 1 / a := by
    rw [sub_nonneg, div_le_one ha₀]
    exact ha.le
  have hx' : 1 - 1 / a ≤ 1 := by
    have : 0 < 1 / a := by positivity
    linarith
  have hw := weakPlan_mem (N := N) hb hb' hp hp'
  refine ⟨enter_mem hx hx', hw, fun _ => ⟨zero_le_one, le_rfl⟩,
    fun h => ⟨(belief_mem hb hb' hp hp' h).1, (belief_mem hb hb' hp hp' h).2.1⟩, rfl,
    fun _ _ => rfl, fun h hN => ?_, fun h _ => by simp [belief, strongPlan],
    fun h hN x hx hx' => ?_,
    fun n h hN f hf => (payoff_weak ha hb hb' hp hp' (n + 1) h (by omega) f hf).2 n rfl,
    fun n h hN f hf => (payoff_strong ha₀.le hb hx hx' (n + 1) h (by omega) f hf).2 n rfl⟩
  · have hpow : 0 < b ^ (N - (h.length + 1)) := pow_pos hb _
    simp only [belief, strongPlan]
    split_ifs with h₀
    · simp [h₀]
    · rcases le_or_gt (b ^ (N - (h.length + 1))) (belief b p N h) with hq | hq
      · rw [max_eq_left hq]
        simp [weakPlan, hq]
      · rw [max_eq_right hq.le, chance_eq hb hb' hq, mul_one]
        field_simp
  · have hpow : 0 < b ^ (N - (h.length + 1)) := pow_pos hb _
    obtain ⟨hq₀, -, -⟩ := belief_mem (N := N) hb hb' hp hp' h
    simp only [strongPlan]
    rcases le_or_gt (b ^ (N - (h.length + 1))) (belief b p N h) with hq | hq
    · have h₁ : belief b p N h * 1 + (1 - belief b p N h) * weakPlan b p N h = 1 := by
        simp [weakPlan, hq]
      have h₂ : b ^ (N - (h.length + 1) + 1) < belief b p N h :=
        (pow_lt_pow_right_of_lt_one₀ hb hb' (Nat.lt_succ_self _)).trans_le hq
      rw [h₁, enter, ite_eq_right h₂.not_gt, ite_eq_right h₂.ne', zero_mul]
      exact mul_nonpos_of_nonneg_of_nonpos hx (by linarith)
    · rw [chance_eq hb hb' hq]
      have h₁ : b - belief b p N h / b ^ (N - (h.length + 1)) =
          (b ^ (N - (h.length + 1) + 1) - belief b p N h) / b ^ (N - (h.length + 1)) := by
        rw [eq_div_iff hpow.ne', sub_mul, div_mul_cancel₀ _ hpow.ne', pow_succ']
      rw [h₁, enter]
      rcases lt_trichotomy (belief b p N h) (b ^ (N - (h.length + 1) + 1)) with h₂ | h₂ | h₂
      · rw [ite_eq_left h₂]
        exact mul_le_mul_of_nonneg_right hx' (div_nonneg (by linarith) hpow.le)
      · rw [h₂]
        simp
      · rw [ite_eq_right h₂.not_gt, ite_eq_right h₂.ne', zero_mul]
        exact mul_nonpos_of_nonneg_of_nonpos hx
          (div_nonpos_of_nonpos_of_nonneg (by linarith) hpow.le)

/-- **Nobody dares to enter.** If nobody has entered until now, and `p > b ^ n` for the number
`n` of periods that remain, then the next competitor stays out. So entry only starts when at most
`log p / log b` periods remain, and this number does not depend on `N`.

Reference: Wilson, *Strategic Models of Entry Deterrence* (1992), §4. -/
theorem enter_eq_zero {x : ℝ} {n k : ℕ} (hN : k + (n + 1) = N) (hp : b ^ (n + 1) < p) :
    enter b p x N (List.replicate k .out) = 0 := by
  have h₁ : belief b p N (List.replicate k .out) = p := by
    clear hN
    induction k with
    | zero => rfl
    | succ k ih => exact ih
  have h₂ : N - (k + 1) + 1 = n + 1 := by omega
  simp [enter, h₁, h₂, hp.not_gt, hp.ne']

/-- **The value of a reputation.** If `p > b ^ (k + 1)`, then a weak store gets at least `a` in all
but the last `k` periods. Without doubts, it gets `0` by `eq_of_no_doubt`.

Reference: Wilson, *Strategic Models of Entry Deterrence* (1992), §4. -/
theorem le_payoff_weak (ha : 1 < a) (hb : 0 < b) (hb' : b < 1) (hp' : p < 1) {k : ℕ}
    (hp : b ^ (k + 1) < p) (n : ℕ) :
    n * a ≤ payoff (weakPay a) (enter b p (1 - 1 / a) (k + n)) (weakPlan b p (k + n)) (k + n)
      [] := by
  have hp₀ : 0 ≤ p := (pow_pos hb _).le.trans hp.le
  rw [(payoff_weak (N := k + n) ha hb hb' hp₀ hp' (k + n) [] (by simp) _
    (weakPlan_mem (N := k + n) hb hb' hp₀ hp')).1.2]
  change n * a ≤ value a b (k + n) p
  induction n with
  | zero => simpa using value_nonneg ha k p
  | succ n ih =>
    have h₁ : b ^ (k + n + 1) < p :=
      (pow_le_pow_of_le_one hb.le hb'.le (by omega)).trans_lt hp
    rw [← add_assoc, value, ite_eq_right h₁.not_gt, ite_eq_right h₁.ne']
    push_cast
    linarith

/-- **The probability of an entry must be `1 - 1 / a`.** Let two periods remain and `0 < p < b`. If
a weak store follows the equilibrium plan, then it must be indifferent after an entry. This fixes
the probability `x`. So the number `1 / a` in the chapter only gives an equilibrium for `a = 2`.

Reference: Wilson, *Strategic Models of Entry Deterrence* (1992), §4, p. 321. -/
theorem eq_of_isOptimal (ha : 0 < a) (hb : 0 < b) (hb' : b < 1) (hp : 0 < p) (hp' : p < b)
    {x : ℝ} (h : IsOptimal (weakPay a) (enter b p x 2) (weakPlan b p 2) 2) : x = 1 - 1 / a := by
  have hf : belief b p 2 [.fight] = b := by simp [belief, hp.ne', hp'.le]
  have he : enter b p x 2 [.fight] = x := by simp [enter, hf]
  have he' : enter b p x 2 [.concede] = 1 := by simp [enter, belief, hb]
  have hw : weakPlan b p 2 [.fight] = 0 := by simp [weakPlan, hf, hb']
  have hw' : weakPlan b p 2 [.concede] = 0 := by simp [weakPlan, belief]
  have h₀ : 0 < weakPlan b p 2 [] ∧ weakPlan b p 2 [] < 1 := by
    have h₁ : weakPlan b p 2 [] = p * (1 - b) / ((1 - p) * b) := by
      simp [weakPlan, belief, hp']
    have h₂ : 0 < (1 - p) * b := mul_pos (by linarith) hb
    rw [h₁]
    exact ⟨div_pos (mul_pos hp (by linarith)) h₂, (div_lt_one h₂).2 (by nlinarith)⟩
  have hval (c : ℝ) (hc : 0 ≤ c ∧ c ≤ 1) :
      c * (-1 + (1 - x) * a) ≤ weakPlan b p 2 [] * (-1 + (1 - x) * a) := by
    have h₁ := h 1 [] rfl (fun h' => if h' = [] then c else 0) fun h' => by
      dsimp only
      split_ifs
      · exact hc
      · simp
    simpa [entered, payoff, weakPay, he, he', hw, hw'] using h₁
  have h₁ := hval 0 (by simp)
  have h₂ := hval 1 (by simp)
  have h₃ : 0 ≤ -1 + (1 - x) * a := by nlinarith
  have h₄ : -1 + (1 - x) * a ≤ 0 := by nlinarith
  have h₅ : (1 - x) * a = 1 := by linarith
  rw [eq_sub_iff_add_eq, ← eq_sub_iff_add_eq', div_eq_iff ha.ne', h₅]

end

end GameTheoryLib.Examples.ChainStore
