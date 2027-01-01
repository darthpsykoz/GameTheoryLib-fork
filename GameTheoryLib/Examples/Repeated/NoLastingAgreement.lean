module

public import GameTheoryLib.Examples.Repeated.PaidPenance
public import GameTheoryLib.Repeated.Discounted.StrongRenegotiation

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# A game without a lasting agreement

In the prisoners' dilemma, a player who shirked can do a penance. All payoffs of this plan are
efficient, so no new agreement can replace it.

Another game with four actions has no strongly renegotiation-proof equilibrium. Each player can get
four outcomes: `(4, 2)`, `(0, 3)`, `(3, 0)` and `(2, 4)`. All other outcomes are very bad for some
player. To get `(4, 2)` forever, the players have to threaten with `(0, 3)` forever. But then they
would agree on `(2, 4)` forever instead. This needs the threat `(3, 0)`, and then they would go back
to `(4, 2)`. Each agreement has a threat that another agreement replaces.
-/

namespace GameTheoryLib.Examples.NoLastingAgreement

@[expose] public section

open RepeatedGame

/-- The payoff from the own action in the row and the action of the other player in the column, for
the first and the second player. The very bad payoff is `z`. -/
noncomputable def table (z : ℝ) (i : Bool) : Fin 4 → Fin 4 → ℝ :=
  if i then ![![2, z, z, z], ![z, 3, z, z], ![0, 0, 0, 5], ![z, z, z, 4]]
  else ![![4, z, z, z], ![z, 0, z, z], ![5, 0, 3, 0], ![z, z, z, 2]]

/-- The stage game with four actions for each player.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), Figure 4.6.9. The book
adapts it from Bernheim and Ray (1989). -/
@[reducible]
noncomputable def stage (z : ℝ) : StrategicGame Bool ℝ where
  strategy _ := Fin 4
  payoff a i := table z i (a i) (a !i)

/-- The repeated game with the discount factor `1 / 5`. -/
noncomputable abbrev game (z : ℝ) : RepeatedGame Bool :=
  (stage z).repeated (1 / 5) (by norm_num) (by norm_num)

variable {z : ℝ}

private theorem bounded (z : ℝ) (i : Bool) : (game z).BoundedPayoff i := by
  let : Finite (game z).stage.Profile := inferInstanceAs (Finite (Bool → Fin 4))
  exact (game z).boundedPayoff_of_finite i

private theorem payoff_deviate (a : Bool → Fin 4) (i : Bool) (x : Fin 4) :
    (stage z).payoff (StrategicGame.deviate (G := stage z) a i x) i = table z i x (a !i) := by
  cases i <;> rfl

/-- The agreement: play the action `k` forever. After a deviation, play the action `l` forever. -/
noncomputable def agreement (z : ℝ) (k l : Fin 4) : (game z).Profile :=
  (game z).nashReversion (fun _ => k) fun _ => l

private theorem value (k l : Fin 4) {t : ℕ} (h : (game z).History t) :
    (∀ i, (game z).payoffAt (1 / 5) ((game z).continuation (agreement z k l) h) i =
      table z i k k) ∨
    ∀ i, (game z).payoffAt (1 / 5) ((game z).continuation (agreement z k l) h) i =
      table z i l l := by
  classical
  by_cases hh : ∀ s, h s = fun _ => k
  · refine .inl fun i => ?_
    rw [agreement, payoffAt_continuation_nashReversion _ _ _ (by norm_num) (by norm_num),
      ite_eq_left hh]
  · refine .inr fun i => ?_
    rw [agreement, payoffAt_continuation_nashReversion _ _ _ (by norm_num) (by norm_num),
      ite_eq_right hh]

private theorem payoffAt_start (k l : Fin 4) (i : Bool) :
    (game z).payoffAt (1 / 5) (agreement z k l) i = table z i k k := by
  have h : (game z).outcome (agreement z k l) = fun _ _ => k :=
    funext fun t => outcome_nashReversion _ _ _ t
  unfold payoffAt
  rw [h]
  exact MathlibExtras.discountedAverage_const (by norm_num) (by norm_num) (table z i k k)

private theorem isWeak {k l : Fin 4}
    (hl : ∀ i x, table z i x l ≤ table z i l l)
    (hs : ∀ i x, x ≠ k → (1 - 1 / 5) * table z i x k + 1 / 5 * table z i l l ≤ table z i k k)
    (h₁ : ∃ i, table z i k k ≤ table z i l l) (h₂ : ∃ i, table z i l l ≤ table z i k k) :
    (game z).IsWeaklyRenegotiationProof (agreement z k l) := by
  have hnash : (stage z).IsNashEquilibrium fun _ => l := fun i x => by
    rw [payoff_deviate]
    exact hl i x
  refine ⟨(isSubgamePerfect_iff_forall_isOptimalAt _ _).2 fun i =>
    ((game z).isOptimalAt_nashReversion_iff_of_ne (by norm_num) (by norm_num) (bounded z i)
      hnash).2 fun x hx => ?_, fun t t' h h' H => ?_⟩
  · change (1 - 1 / 5) * (stage z).payoff (StrategicGame.deviate (G := stage z) _ i x) i + _ ≤ _
    rw [payoff_deviate]
    exact hs i x hx
  · change ∀ i, (game z).payoffAt (1 / 5) _ i < (game z).payoffAt (1 / 5) _ i at H
    obtain ⟨i, hi⟩ := h₁
    obtain ⟨j, hj⟩ := h₂
    rcases value k l h with h₃ | h₃ <;> rcases value k l h' with h₄ | h₄
    · exact ((h₃ i).symm.trans_lt ((H i).trans_eq (h₄ i))).false
    · have := (h₃ j).symm.trans_lt ((H j).trans_eq (h₄ j))
      exact this.not_ge hj
    · have := (h₃ i).symm.trans_lt ((H i).trans_eq (h₄ i))
      exact this.not_ge hi
    · exact ((h₃ i).symm.trans_lt ((H i).trans_eq (h₄ i))).false

/-- The players get `(4, 2)` forever, with the threat `(0, 3)`. This is weakly renegotiation proof.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), Example 4.6.5. -/
theorem isWeaklyRenegotiationProof_first (hz : z < -5 / 4) :
    (game z).IsWeaklyRenegotiationProof (agreement z 0 1) := by
  refine isWeak (fun i x => ?_) (fun i x hx => ?_) ⟨true, ?_⟩ ⟨false, ?_⟩
  · cases i <;> fin_cases x <;> simp [table] <;> linarith
  · cases i <;> fin_cases x <;> simp [table] at hx ⊢ <;> linarith
  all_goals norm_num [table]

/-- The players get `(2, 4)` forever, with the threat `(3, 0)`. This is weakly renegotiation proof.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), Example 4.6.5. -/
theorem isWeaklyRenegotiationProof_second (hz : z < -5 / 4) :
    (game z).IsWeaklyRenegotiationProof (agreement z 3 2) := by
  refine isWeak (fun i x => ?_) (fun i x hx => ?_) ⟨false, ?_⟩ ⟨true, ?_⟩
  · cases i <;> fin_cases x <;> simp [table] <;> linarith
  · cases i <;> fin_cases x <;> simp [table] at hx ⊢ <;> linarith
  all_goals norm_num [table]

/-- A bound for a weighted sum of the payoffs in all rounds is a bound for the repeated game. -/
private theorem weighted_le {σ : (game z).Profile} {p q c : ℝ}
    (h : ∀ t, p * (stage z).payoff ((game z).outcome σ t) false +
      q * (stage z).payoff ((game z).outcome σ t) true ≤ c) :
    p * (game z).payoffAt (1 / 5) σ false + q * (game z).payoffAt (1 / 5) σ true ≤ c := by
  refine pathPayoff_mem (G := game z) (K := {v | p * v false + q * v true ≤ c}) (bounded z)
    (isClosed_le (by fun_prop) continuous_const) ?_ h
  intro v hv w hw a b ha hb hab
  have hv : p * v false + q * v true ≤ c := hv
  have hw : p * w false + q * w true ≤ c := hw
  change p * (a * v false + b * w false) + q * (a * v true + b * w true) ≤ c
  have h₁ := mul_le_mul_of_nonneg_left hv ha
  have h₂ := mul_le_mul_of_nonneg_left hw hb
  have h₃ : a * c + b * c = c := by rw [← add_mul, hab, one_mul]
  linarith

/-- **There is no lasting agreement.** Let `z < -5 / 4`. Then no pure plan is strongly renegotiation
proof.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), Example 4.6.5. -/
theorem not_isStronglyRenegotiationProof (hz : z < -5 / 4) (σ : (game z).Profile) :
    ¬ (game z).IsStronglyRenegotiationProof σ := by
  rintro ⟨hσ, hstrong⟩
  let V {t : ℕ} (h : (game z).History t) (i : Bool) : ℝ :=
    (game z).payoffAt (1 / 5) ((game z).continuation σ h) i
  -- The third action gives at least zero.
  have hV₀ {t : ℕ} (h : (game z).History t) (i : Bool) : 0 ≤ V h i := by
    have : Nonempty (game z).stage.Profile := inferInstanceAs (Nonempty (Bool → Fin 4))
    refine (StrategicGame.le_pureMinmax (bounded z i) fun a => ⟨(2 : Fin 4), ?_⟩).trans
      (pureMinmax_le_of_mem_spePayoffs (bounded z) ⟨_, hσ.1.continuation h, rfl⟩ i)
    change 0 ≤ (stage z).payoff (StrategicGame.deviate (G := stage z) a i (2 : Fin 4)) i
    rw [payoff_deviate]
    change Bool → Fin 4 at a
    generalize a (!i) = y
    cases i <;> fin_cases y <;> simp [table]
  have hV₅ {t : ℕ} (h : (game z).History t) (i : Bool) : V h i ≤ 5 := by
    have hle (a : Bool → Fin 4) (j : Bool) : (stage z).payoff a j ≤ 5 := by
      change table z j (a j) (a !j) ≤ 5
      generalize a j = x
      generalize a (!j) = y
      cases j <;> fin_cases x <;> fin_cases y <;> simp [table] <;> linarith
    cases i
    · have := weighted_le (p := 1) (q := 0) (σ := (game z).continuation σ h)
        fun t => by rw [one_mul, zero_mul, add_zero]; exact hle _ false
      rwa [one_mul, zero_mul, add_zero] at this
    · have := weighted_le (p := 0) (q := 1) (σ := (game z).continuation σ h)
        fun t => by rw [one_mul, zero_mul, zero_add]; exact hle _ true
      rwa [one_mul, zero_mul, zero_add] at this
  have hbell {t : ℕ} (h : (game z).History t) (i : Bool) :
      V h i = 4 / 5 * (stage z).payoff ((game z).action σ h) i +
        1 / 5 * V (Fin.snoc h ((game z).action σ h)) i := by
    have h₂ : (game z).outcome ((game z).continuation σ h) 0 = (game z).action σ h := by simp
    have := (game z).payoffAt_eq (by norm_num) (by norm_num) (bounded z i) (δ := 1 / 5)
      (σ := (game z).continuation σ h)
    rw [h₂, ← continuation_snoc] at this
    refine this.trans ?_
    norm_num [V]
  -- So both players always choose the same action.
  have hdiag {t : ℕ} (h : (game z).History t) :
      (game z).action σ h false = (game z).action σ h true := by
    have h₁ := hbell h false
    have h₂ := hbell h true
    have h₃ := hV₀ h false
    have h₄ := hV₀ h true
    have h₅ := hV₅ (Fin.snoc h ((game z).action σ h)) false
    have h₆ := hV₅ (Fin.snoc h ((game z).action σ h)) true
    change V h false = 4 / 5 * table z false ((game z).action σ h false)
      ((game z).action σ h true) + _ at h₁
    change V h true = 4 / 5 * table z true ((game z).action σ h true)
      ((game z).action σ h false) + _ at h₂
    generalize (game z).action σ h false = x at h₁ h₂ ⊢
    generalize (game z).action σ h true = y at h₁ h₂ ⊢
    change Fin 4 at x y
    fin_cases x <;> fin_cases y <;> simp [table] at h₁ h₂ ⊢ <;> linarith
  have hpay {t : ℕ} (h : (game z).History t) (s : ℕ) :
      ∃ k : Fin 4, (∃ (n : ℕ) (h' : (game z).History n), (game z).action σ h' true = k) ∧
        ∀ i, (stage z).payoff ((game z).outcome ((game z).continuation σ h) s) i =
          table z i k k := by
    have he := (game z).action_continuation σ h
      ((game z).playHistory ((game z).continuation σ h) s)
    let h' : (game z).History (t + s) :=
      Fin.append h ((game z).playHistory ((game z).continuation σ h) s)
    have h₁ := hdiag h'
    refine ⟨(game z).action σ h' true, ⟨_, h', rfl⟩, fun i => ?_⟩
    change (stage z).payoff ((game z).action _ _) i = _
    rw [he]
    cases i
    · change table z false ((game z).action σ _ false) ((game z).action σ _ true) = _
      rw [h₁]
    · change table z true ((game z).action σ _ true) ((game z).action σ _ false) = _
      rw [h₁]
  -- If one of the two agreements is better for both players, then the plan is replaced.
  have hfirst {t : ℕ} (h : (game z).History t) : ¬ (V h false < 4 ∧ V h true < 2) := by
    rintro ⟨h₁, h₂⟩
    refine hstrong t h _ (isWeaklyRenegotiationProof_first hz) fun i => ?_
    change V h i < _
    have hv := payoffAt_start (z := z) 0 1 i
    rw [hv]
    cases i
    exacts [h₁, h₂]
  have hsecond {t : ℕ} (h : (game z).History t) : ¬ (V h false < 2 ∧ V h true < 4) := by
    rintro ⟨h₁, h₂⟩
    refine hstrong t h _ (isWeaklyRenegotiationProof_second hz) fun i => ?_
    change V h i < _
    have hv := payoffAt_start (z := z) 3 2 i
    rw [hv]
    cases i
    exacts [h₁, h₂]
  have hbound {t : ℕ} (h : (game z).History t) {p q c : ℝ}
      (hk : ∀ k, p * table z false k k + q * table z true k k ≤ c) :
      p * V h false + q * V h true ≤ c := by
    refine weighted_le fun s => ?_
    obtain ⟨k, -, hk'⟩ := hpay h s
    rw [hk', hk']
    exact hk k
  have hone {t : ℕ} (h : (game z).History t) (i : Bool) (x : Fin 4) :
      4 / 5 * table z i x ((game z).action σ h !i) +
        1 / 5 * V (Fin.snoc h (StrategicGame.deviate ((game z).action σ h) i x)) i ≤ V h i := by
    have h₁ := ((game z).isSubgamePerfect_iff_noOneShotGain (bounded z) σ).1 hσ.1 i t h x
    dsimp only at h₁
    change (1 - 1 / 5) * (stage z).payoff
      (StrategicGame.deviate (G := stage z) ((game z).action σ h) i x) i + 1 / 5 * V _ i ≤ _ at h₁
    rw [payoff_deviate] at h₁
    norm_num at h₁ ⊢
    exact h₁
  -- Nobody can protect the payoffs `(4, 2)`, because the threat would be replaced.
  have hne₀ {t : ℕ} (h : (game z).History t) : (game z).action σ h true ≠ (0 : Fin 4) := by
    intro h₀
    have h₁ := hone h false (2 : Fin 4)
    have h₂ := hbell h false
    change V h false = 4 / 5 * table z false ((game z).action σ h false)
      ((game z).action σ h true) + _ at h₂
    change 4 / 5 * table z false 2 ((game z).action σ h true) + _ ≤ _ at h₁
    rw [hdiag h, h₀] at h₂
    rw [h₀] at h₁
    have h₃ := hbound (Fin.snoc h ((game z).action σ h)) (p := 1) (q := 0) (c := 4)
      fun k => by fin_cases k <;> norm_num [table]
    let h' : (game z).History (t + 1) :=
      Fin.snoc h (StrategicGame.deviate ((game z).action σ h) false (2 : Fin 4))
    have h₄ := hbound h' (p := -1 / 2) (q := 1) (c := 3) fun k => by
      fin_cases k <;> norm_num [table]
    norm_num [table] at h₁ h₂
    exact hsecond h' ⟨by linarith, by linarith⟩
  have hne₃ {t : ℕ} (h : (game z).History t) : (game z).action σ h true ≠ (3 : Fin 4) := by
    intro h₀
    have h₁ := hone h true (2 : Fin 4)
    have h₂ := hbell h true
    change V h true = 4 / 5 * table z true ((game z).action σ h true)
      ((game z).action σ h false) + _ at h₂
    change 4 / 5 * table z true 2 ((game z).action σ h false) + _ ≤ _ at h₁
    rw [hdiag h, h₀] at h₁ h₂
    have h₃ := hbound (Fin.snoc h ((game z).action σ h)) (p := 0) (q := 1) (c := 4)
      fun k => by fin_cases k <;> norm_num [table]
    let h' : (game z).History (t + 1) :=
      Fin.snoc h (StrategicGame.deviate ((game z).action σ h) true (2 : Fin 4))
    have h₄ := hbound h' (p := 1) (q := -1 / 2) (c := 3) fun k => by
      fin_cases k <;> norm_num [table]
    norm_num [table] at h₁ h₂
    exact hfirst h' ⟨by linarith, by linarith⟩
  -- But without these payoffs, one of the two agreements is better.
  have hsum : 1 * V (t := 0) Fin.elim0 false + 1 * V (t := 0) Fin.elim0 true ≤ 3 := by
    refine weighted_le fun s => ?_
    obtain ⟨k, ⟨n, h', rfl⟩, hk'⟩ := hpay (t := 0) Fin.elim0 s
    have h₁ := hne₀ h'
    have h₂ := hne₃ h'
    rw [hk', hk']
    generalize (game z).action σ h' true = k at h₁ h₂ ⊢
    change Fin 4 at k
    fin_cases k
    · exact (h₁ rfl).elim
    · norm_num [table]
    · norm_num [table]
    · exact (h₂ rfl).elim
  have h₁ := hV₀ (t := 0) Fin.elim0 false
  have h₂ := hV₀ (t := 0) Fin.elim0 true
  rcases lt_or_ge (V (t := 0) Fin.elim0 true) 2 with h₃ | h₃
  · exact hfirst _ ⟨by linarith, h₃⟩
  · exact hsecond _ ⟨by linarith, by linarith⟩

/-- **Penance is a lasting agreement.** In the prisoners' dilemma, the plan with one round of
penance is strongly renegotiation proof for `1 / 3 ≤ δ`.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), p. 138. -/
theorem isStronglyRenegotiationProof_penance {δ : ℝ} (h₀ : 0 ≤ δ) (h₁ : δ < 1) (hδ : 1 / 3 ≤ δ) :
    (PaidPenance.dilemma h₀ h₁).IsStronglyRenegotiationProof
      (penance (fun _ => false) (fun i j => j != i) 1) := by
  let G := PaidPenance.dilemma h₀ h₁
  let : Finite G.stage.Profile := inferInstanceAs (Finite (Bool → Bool))
  have hb := G.boundedPayoff_of_finite
  have hcl : IsClosed G.stage.feasiblePayoffs :=
    (Set.finite_range G.stage.payoff).isClosed_convexHull ℝ
  refine (PaidPenance.isWeaklyRenegotiationProof_penance h₀ h₁ hδ).1.isStronglyRenegotiationProof
    hb hcl fun {t} h => ?_
  have hmem := payoffAt_mem_feasiblePayoffs hb hcl
    (G.continuation (penance (fun _ => false) (fun i j => j != i) 1) h)
  have hpay (a : Bool → Bool) (i : Bool) :
      G.stage.payoff a i = PotentialPrisonersDilemma.pairPayoff 3 2 0 (-1) (a i) (a !i) := by
    cases i <;> rfl
  rcases payoffAt_continuation_newAgreement hb (fun _ => false) (fun i j => j != i)
    (fun _ _ => false) 1 h with h₂ | ⟨i, n, -, h₂⟩
  · refine StrategicGame.maximal_of_weights (l := fun _ => 1) (fun _ => one_pos) hmem fun a => ?_
    change Bool → Bool at a
    rw [show G.payoffAt G.discount (G.continuation (penance _ _ 1) h) = _ from h₂]
    rw [Fintype.sum_bool, Fintype.sum_bool, hpay, hpay, hpay, hpay]
    cases h₃ : a false <;> cases h₄ : a true <;>
      norm_num [PotentialPrisonersDilemma.pairPayoff, h₃, h₄]
  · refine StrategicGame.maximal_of_weights (l := fun j => if j = i then 1 else 3)
      (fun j => by split_ifs <;> norm_num) hmem fun a => ?_
    change Bool → Bool at a
    rw [show G.payoffAt G.discount (G.continuation (penance _ _ 1) h) = _ from h₂]
    rw [Fintype.sum_bool, Fintype.sum_bool]
    change _ * G.stage.payoff a true + _ * G.stage.payoff a false ≤ _ *
      ((1 - δ ^ n) * G.stage.payoff (fun j => j != i) true + δ ^ n * G.stage.payoff _ true) +
        _ * ((1 - δ ^ n) * G.stage.payoff (fun j => j != i) false + δ ^ n * G.stage.payoff _ false)
    rw [hpay, hpay, hpay, hpay, hpay, hpay]
    cases i <;> cases h₃ : a false <;> cases h₄ : a true <;>
      norm_num [PotentialPrisonersDilemma.pairPayoff, h₃, h₄] <;> linarith

end

end GameTheoryLib.Examples.NoLastingAgreement
