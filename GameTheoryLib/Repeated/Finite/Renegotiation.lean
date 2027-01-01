module

public import GameTheoryLib.Repeated.Finite.SubgamePerfect

import GameTheoryLib.Repeated.Discounted.SelfGeneration
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Order.Preorder.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Renegotiation for a fixed number of rounds

The same game is played `T` times, and the players can talk again in each round. In the last round,
they play an equilibrium of the stage game that is not worse for everybody than another one. One
round earlier, they know this. So a threat is only credible if it is one of these equilibria. In
this way, we find the possible total payoffs `renegotiationSums T` by backward induction.

* `decomposable W`: what the players can get in one more round if the later payoffs are in `W`.
* `undominated W`: the vectors in `W` such that no vector in `W` is better for all players.
* `exists_isSubgamePerfectFor_of_mem`: all these payoffs come from subgame-perfect plans.
* `exists_le_of_mem_renegotiationSums`: how to add one more round.

The actions are pure.
-/

namespace GameTheoryLib.StrategicGame

public section

variable {N : Type*} [DecidableEq N] (S : StrategicGame N ℝ)

/-- The total payoffs in one more round. The players take the actions `a`, and the later payoffs are
`γ b ∈ W` if they take the actions `b`. No player gains by a deviation from `a`.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), §4.6.1, for pure
actions. -/
@[expose]
def decomposable (W : Set (N → ℝ)) : Set (N → ℝ) :=
  {v | ∃ (a : S.Profile) (γ : S.Profile → N → ℝ), (∀ b, γ b ∈ W) ∧ v = S.payoff a + γ a ∧
    ∀ i x, S.payoff (deviate a i x) i + γ (deviate a i x) i ≤ v i}

/-- The vectors in `W` such that no other vector in `W` is better for all players. -/
@[expose]
def undominated (W : Set (N → ℝ)) : Set (N → ℝ) :=
  {v ∈ W | ∀ w ∈ W, ¬ ∀ i, v i < w i}

/-- The total payoffs of renegotiation-proof plans for `T` rounds.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), Definition 4.6.1. -/
@[expose]
def renegotiationSums : ℕ → Set (N → ℝ)
  | 0 => {0}
  | T + 1 => undominated (S.decomposable (renegotiationSums T))

/-- The average payoffs of renegotiation-proof plans for `T` rounds.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), Definition 4.6.1. -/
@[expose]
noncomputable def renegotiationPayoffs (T : ℕ) : Set (N → ℝ) :=
  (fun v i => v i / T) '' S.renegotiationSums T

variable {S} {W : Set (N → ℝ)} {T : ℕ}

/-- In the last round, an equilibrium of the stage game is played. -/
theorem decomposable_singleton (w : N → ℝ) :
    S.decomposable {w} = {v | ∃ a, S.IsNashEquilibrium a ∧ v = S.payoff a + w} := by
  ext v
  constructor
  · rintro ⟨a, γ, hγ, hv, h⟩
    refine ⟨a, fun i x => ?_, by rw [hv, show γ a = w from hγ a]⟩
    have := h i x
    rw [hv, Pi.add_apply, show γ _ = w from hγ _, show γ a = w from hγ a] at this
    exact le_of_add_le_add_right this
  · rintro ⟨a, ha, rfl⟩
    exact ⟨a, fun _ => w, fun _ => rfl, rfl, fun i x => add_le_add_left (ha i x) _⟩

/-- A constant that is added to all later payoffs does not change the incentives. -/
theorem decomposable_add (c : N → ℝ) (W : Set (N → ℝ)) :
    S.decomposable ((fun w => c + w) '' W) = (fun w => c + w) '' S.decomposable W := by
  ext v
  constructor
  · rintro ⟨a, γ, hγ, rfl, h⟩
    choose g hg hgγ using hγ
    have hgγ (b : S.Profile) : γ b = c + g b := (hgγ b).symm
    refine ⟨S.payoff a + g a, ⟨a, g, hg, rfl, fun i x => ?_⟩, ?_⟩
    · have := h i x
      simp only [hgγ, Pi.add_apply] at this ⊢
      linarith
    · simp only [hgγ]
      abel
  · rintro ⟨_, ⟨a, g, hg, rfl, h⟩, rfl⟩
    refine ⟨a, fun b => c + g b, fun b => ⟨g b, hg b, rfl⟩, by beta_reduce; abel, fun i x => ?_⟩
    have := h i x
    simp only [Pi.add_apply] at this ⊢
    linarith

omit [DecidableEq N] in
/-- A constant does not change which vectors are undominated. -/
theorem undominated_add (c : N → ℝ) (W : Set (N → ℝ)) :
    undominated ((fun w => c + w) '' W) = (fun w => c + w) '' undominated W := by
  ext v
  constructor
  · rintro ⟨⟨w, hw, rfl⟩, h⟩
    refine ⟨w, ⟨hw, fun w' hw' H => h _ ⟨w', hw', rfl⟩ fun i => ?_⟩, rfl⟩
    exact add_lt_add_right (H i) _
  · rintro ⟨w, ⟨hw, h⟩, rfl⟩
    refine ⟨⟨w, hw, rfl⟩, ?_⟩
    rintro _ ⟨w', hw', rfl⟩ H
    exact h w' hw' fun i => lt_of_add_lt_add_left (H i)

omit [DecidableEq N] in
/-- In a finite set, each vector is undominated or worse for all players than an undominated
vector. -/
theorem exists_mem_undominated_le [Nonempty N] (hW : W.Finite) {v : N → ℝ} (hv : v ∈ W) :
    ∃ w ∈ undominated W, v ≤ w := by
  have i : N := Classical.arbitrary N
  obtain ⟨w, ⟨hw, hvw⟩, hmax⟩ :=
    (hW.inter_of_left (Set.Ici v)).exists_maximal ⟨v, hv, le_refl v⟩
  refine ⟨w, ⟨hw, fun w' hw' H => ?_⟩, hvw⟩
  have h₁ : w ≤ w' := fun i => (H i).le
  exact (H i).not_ge (hmax ⟨hw', le_trans hvw h₁⟩ h₁ i)

/-- With finitely many actions, there are finitely many payoffs in one more round. -/
theorem finite_decomposable [Finite S.Profile] (hW : W.Finite) : (S.decomposable W).Finite := by
  refine ((Set.finite_range S.payoff).image2 (fun u w => u + w) hW).subset ?_
  rintro _ ⟨a, γ, hγ, rfl, -⟩
  exact ⟨_, ⟨a, rfl⟩, _, hγ a, rfl⟩

/-- With finitely many actions, there are finitely many renegotiation-proof payoffs. -/
theorem finite_renegotiationSums [Finite S.Profile] (T : ℕ) : (S.renegotiationSums T).Finite := by
  induction T with
  | zero => exact Set.finite_singleton _
  | succ T ih => exact (finite_decomposable ih).subset fun _ h => h.1

/-- No renegotiation-proof payoff is worse for all players than another one. -/
theorem not_forall_lt_of_mem_renegotiationSums [Nonempty N] {v w : N → ℝ}
    (hv : v ∈ S.renegotiationSums T) (hw : w ∈ S.renegotiationSums T) : ¬ ∀ i, v i < w i := by
  cases T with
  | zero =>
    obtain rfl : v = 0 := hv
    obtain rfl : w = 0 := hw
    exact fun h => (h (Classical.arbitrary N)).false
  | succ T => exact hv.2 w hw.1

/-- **One more round.** Let `v` be the payoffs of a renegotiation-proof plan for `T` rounds. Add a
round with the actions `a`. For each player `k`, let `p k` be renegotiation-proof payoffs for `T`
rounds such that `k` does not gain by a deviation from `a` if `p k` follows. Then some
renegotiation-proof payoffs for `T + 1` rounds are at least as good for everybody. -/
theorem exists_le_of_mem_renegotiationSums [Nonempty N] [Finite S.Profile] {v : N → ℝ}
    (hv : v ∈ S.renegotiationSums T) (a : S.Profile) (p : N → N → ℝ)
    (hp : ∀ k, p k ∈ S.renegotiationSums T)
    (h : ∀ k x, S.payoff (deviate a k x) k + p k k ≤ S.payoff a k + v k) :
    ∃ w ∈ S.renegotiationSums (T + 1), S.payoff a + v ≤ w := by
  refine exists_mem_undominated_le (finite_decomposable (finite_renegotiationSums T)) ?_
  let G := S.repeated 0 le_rfl zero_lt_one
  let γ : S.Profile → S.renegotiationSums T := fun b =>
    G.respond a b (⟨v, hv⟩ : S.renegotiationSums T) fun k => ⟨p k, hp k⟩
  have hγ : γ a = ⟨v, hv⟩ := G.respond_self a _ _
  refine ⟨a, fun b => γ b, fun b => (γ b).2, by beta_reduce; rw [hγ], fun k x => ?_⟩
  beta_reduce
  by_cases hx : x = a k
  · subst hx
    rw [deviate_eq_self, hγ]
    rfl
  · rw [show γ (deviate a k x) = ⟨p k, hp k⟩ from G.respond_deviate a _ _ hx]
    exact h k x

/-- **These plans are subgame perfect.** Each vector in `renegotiationSums T` contains the total
payoffs of a subgame-perfect plan for `T` rounds. -/
theorem exists_isSubgamePerfectFor_of_mem [Nonempty S.Profile] {v : N → ℝ}
    (hv : v ∈ S.renegotiationSums T) :
    ∃ σ, S.IsSubgamePerfectFor T σ ∧
      ∀ i, ∑ t ∈ Finset.range T, S.payoff (S.play σ t) i = v i := by
  -- For each number of rounds and each promise, choose actions and the next promises.
  have hd (n : ℕ) (w : N → ℝ) : ∃ (a : S.Profile) (γ : S.Profile → N → ℝ),
      w ∈ S.renegotiationSums (n + 1) → (∀ b, γ b ∈ S.renegotiationSums n) ∧
        w = S.payoff a + γ a ∧
          ∀ i x, S.payoff (deviate a i x) i + γ (deviate a i x) i ≤ w i := by
    by_cases hw : w ∈ S.renegotiationSums (n + 1)
    · obtain ⟨a, γ, h⟩ := hw.1
      exact ⟨a, γ, fun _ => h⟩
    · exact ⟨Classical.arbitrary _, fun _ => 0, fun h => absurd h hw⟩
  choose act next hnext using hd
  -- The promise after each history.
  let prom : ∀ t : ℕ, (Fin t → S.Profile) → N → ℝ := fun t => Nat.rec (fun _ => v)
    (fun t p h => next (T - t - 1) (p fun k => h k.castSucc) (h (Fin.last t))) t
  have hprom (t : ℕ) (h : Fin (t + 1) → S.Profile) : prom (t + 1) h =
      next (T - t - 1) (prom t fun k => h k.castSucc) (h (Fin.last t)) := rfl
  have hmem (t : ℕ) (ht : t ≤ T) (h : Fin t → S.Profile) :
      prom t h ∈ S.renegotiationSums (T - t) := by
    induction t with
    | zero => exact hv
    | succ t ih =>
      have h₁ := ih (by omega) fun k => h k.castSucc
      rw [show T - t = T - t - 1 + 1 by omega] at h₁
      rw [hprom, show T - (t + 1) = T - t - 1 by omega]
      exact (hnext _ _ h₁).1 _
  have hstep (t : ℕ) (ht : t < T) (h : Fin t → S.Profile) :
      prom t h ∈ S.renegotiationSums (T - t - 1 + 1) := by
    rw [show T - t - 1 + 1 = T - t by omega]
    exact hmem t ht.le h
  let σ : (S.finitelyRepeated T).Profile := fun i t h => act (T - t - 1) (prom t h) i
  have hzero (h : Fin T → S.Profile) : prom T h = 0 := by
    have := hmem T le_rfl h
    rwa [Nat.sub_self] at this
  -- This is the payoff of the remaining rounds.
  let W : ∀ t : ℕ, (Fin t → S.Profile) → N → ℝ := fun t h => if t < T then prom t h else 0
  have hW {t : ℕ} (ht : t ≤ T) (h : Fin t → S.Profile) : W t h = prom t h := by
    rcases ht.lt_or_eq with h' | rfl
    · exact ite_eq_left h'
    · rw [hzero]
      exact ite_eq_right (lt_irrefl _)
  refine ⟨σ, FinitelyRepeated.isSubgamePerfectFor_of_value W (fun t ht h i => ?_)
    (fun t ht h i hh => ?_) (fun t ht h i b hh => ?_), fun i => ?_⟩
  · exact congrFun (ite_eq_right (by omega) : W t h = 0) i
  · have h₁ := (hnext _ _ (hstep t ht fun k => h k.castSucc)).2.1
    rw [hW ht.le, hW ht, hprom, hh]
    exact congrFun h₁ i
  · have h₁ := (hnext _ _ (hstep t ht fun k => h k.castSucc)).2.2 i b
    rw [hW ht.le, hW ht, hprom, hh]
    exact h₁
  · have key : ∀ n ≤ T, ∑ t ∈ Finset.range n, S.payoff (S.play σ t) i +
        prom n (fun k => S.play σ k) i = v i := by
      intro n hn
      induction n with
      | zero => simp [prom]
      | succ n ih =>
        have h₁ := (hnext _ _ (hstep n hn fun k => S.play σ k)).2.1
        have h₂ : S.play σ n = act (T - n - 1) (prom n fun k => S.play σ k) :=
          FinitelyRepeated.play_eq σ n
        have h₃ : prom (n + 1) (fun k => S.play σ k) =
            next (T - n - 1) (prom n fun k => S.play σ k) (S.play σ n) := rfl
        rw [← ih (by omega), Finset.sum_range_succ, h₃, add_assoc]
        refine congrArg _ ?_
        rw [h₂]
        exact (congrFun h₁ i).symm
    have := key T le_rfl
    rwa [hzero, Pi.zero_apply, add_zero] at this

end

end GameTheoryLib.StrategicGame
