module

public import GameTheoryLib.Examples.NormalForm.MultipleAntennasFixed
public import GameTheoryLib.NormalForm.Potential.BestResponsePlay

/-!
# Repeated water-filling with several antennas

All users send to the same receiver, and each user treats all others as noise. The users choose the
covariance matrices of their antennas one after the other. Each of them chooses the best matrices
for the present choices of the others, and nobody waits longer than a fixed number of steps.

The game has an exact potential (`isExactPotential`). It is the average sum rate that is possible if
the receiver decodes the users one after the other, not the sum of the payoffs. A profile is an
equilibrium if and only if it maximizes the potential (`isNashEquilibrium_iff_isMaxOn`).

Suppose that each user has only one best reply. Then the potential converges to its maximum from
every start (`tendsto_potential`). There are two cases in which the best replies are unique. The
channel of each single user tells its covariance matrices apart
(`SeparatesEach.hasUniqueReplies`), or the channels are fixed and not zero, and only the power of a
matrix counts for the budget (`hasUniqueReplies_fixed`).

If the channel tells the matrices of all users apart, then the matrices converge to the only
equilibrium (`tendsto_equilibrium`). For fixed channels, there can be many equilibria, but the
covariance matrix of the received signals converges (`tendsto_covariance_fixed`).

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), §8.2.1.1,
pages 213–214, which refers to Yu et al. (2004) for the convergence. The proofs here are our own.
-/

namespace GameTheoryLib.Examples.MultipleAntennas

@[expose] public section

open Convexity Filter Function MathlibExtras Matrix MeasureTheory Set StrategicGame
open scoped ComplexOrder Topology

variable {N S R Ω : Type*} {T : N → Type*} [Fintype N] [Fintype R] [DecidableEq R]
  [∀ i, Fintype (T i)] [DecidableEq N] [Fintype S] [MeasurableSpace Ω] {ν : Measure Ω}
  {H : Ω → ∀ i, Matrix R (T i) ℂ} {p : S → ℝ} {C : ∀ i, Set (S → Matrix (T i) (T i) ℂ)}

/-- **The game in which all users are decoded at the same time.** Each user treats all others as
noise.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), §8.2.1.1. -/
noncomputable abbrev sameTime (ν : Measure Ω) (H : Ω → ∀ i, Matrix R (T i) ℂ) (p : S → ℝ)
    (C : ∀ i, Set (S → Matrix (T i) (T i) ℂ)) :
    ConstrainedGame N (fun i => S → Matrix (T i) (T i) ℂ) ℝ := game ν H p (fun _ _ => 0) C

/-- The average sum rate of all users for the matrices `x`, if the receiver can remove the signals
that it has already decoded. -/
noncomputable def sumRate (ν : Measure Ω) (H : Ω → ∀ i, Matrix R (T i) ℂ) (p : S → ℝ)
    (x : ∀ i, S → Matrix (T i) (T i) ℂ) : ℝ :=
  ∑ s, p s * ∫ ω, logDet (covariance (H ω) Finset.univ fun j => x j s) ∂ν

private theorem payoff_eq (hC : IsRegular ν H C) (σ : (sameTime ν H p C).toStrategicGame.Profile)
    (i : N) : (sameTime ν H p C).toStrategicGame.payoff σ i =
      sumRate ν H p (fun j => (σ j).val) - ∑ s, p s *
        ∫ ω, logDet (covariance (H ω) {j | j ≠ i} fun j => (σ j).val s) ∂ν := by
  have h (I : Finset N) (s : S) :=
    integrable_logDet_covariance hC I fun j => hC.posSemidef j _ (σ j).property s
  change ∑ s, p s * ∫ ω, _ ∂ν = _
  rw [sumRate, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [integral_sub (h _ s) (h _ s), mul_sub]
  simp

/-- **The sum rate is an exact potential.** If a user changes its matrices, then its rate changes by
the same number as the sum rate with successive decoding. -/
theorem isExactPotential (hC : IsRegular ν H C) :
    (sameTime ν H p C).toStrategicGame.IsExactPotential fun σ =>
      sumRate ν H p fun j => (σ j).val := by
  intro σ i a
  rw [payoff_eq hC, payoff_eq hC, sub_sub_sub_comm, eq_comm, sub_eq_self, sub_eq_zero]
  refine Finset.sum_congr rfl fun s _ => ?_
  congr 2
  funext ω
  congr 1
  simp only [covariance]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj : j ≠ i := by simpa using hj
  simp only [signal, deviate, update_of_ne hj]

private theorem isBestResponsePotential (hC : IsRegular ν H C) :
    (sameTime ν H p C).toStrategicGame.IsBestResponsePotential fun σ =>
      sumRate ν H p fun j => (σ j).val :=
  (isExactPotential hC).isOrdinalPotential.isBestResponsePotential

private theorem ae_covariance_eq (hC : IsRegular ν H C) (hp : ∀ s, 0 ≤ p s)
    {σ τ : (sameTime ν H p C).toStrategicGame.Profile}
    (hσ : (sameTime ν H p C).toStrategicGame.IsNashEquilibrium σ)
    (hτ : (sameTime ν H p C).toStrategicGame.IsNashEquilibrium τ) {s : S} (hs : 0 < p s) :
    ∀ᵐ ω ∂ν, covariance (H ω) Finset.univ (fun j => (σ j).val s) =
      covariance (H ω) Finset.univ fun j => (τ j).val s := by
  filter_upwards [sum_signal_eq hC hp (isCorrelatedEquilibrium_single_iff.2 hσ) hτ
    (σ := σ) (by simp) hs] with ω h
  simpa [covariance] using h 0

/-- All equilibria have the same sum rate. -/
theorem sumRate_eq (hC : IsRegular ν H C) (hp : ∀ s, 0 ≤ p s)
    {σ τ : (sameTime ν H p C).toStrategicGame.Profile}
    (hσ : (sameTime ν H p C).toStrategicGame.IsNashEquilibrium σ)
    (hτ : (sameTime ν H p C).toStrategicGame.IsNashEquilibrium τ) :
    (sumRate ν H p fun j => (σ j).val) = sumRate ν H p fun j => (τ j).val := by
  refine Finset.sum_congr rfl fun s _ => ?_
  rcases (hp s).eq_or_lt with hs | hs
  · rw [← hs, zero_mul, zero_mul]
  · congr 1
    exact integral_congr_ae ((ae_covariance_eq hC hp hσ hτ hs).mono fun ω h => by simp only [h])

/-! ### Compact sets of choices -/

private theorem compactSpace (hC : IsRegular ν H C) (i : N) :
    CompactSpace ((sameTime ν H p C).actions i) := isCompact_iff_compactSpace.1 (hC.isCompact i)

private theorem continuous_val {X : Type*} [TopologicalSpace X]
    {g : (∀ i, S → Matrix (T i) (T i) ℂ) → X} (hg : ContinuousOn g (univ.pi C)) :
    Continuous fun σ : ∀ i, (sameTime ν H p C).actions i => g fun j => (σ j).val :=
  hg.comp_continuous (continuous_pi fun i => continuous_subtype_val.comp (continuous_apply i))
    fun σ i _ => (σ i).property

omit [DecidableEq N] in
/-- The sum rate is continuous. -/
theorem continuousOn_sumRate (hC : IsRegular ν H C) :
    ContinuousOn (sumRate ν H p) (univ.pi C) :=
  continuousOn_finsetSum _ fun s _ => continuousOn_const.mul
    (continuousOn_integral_logDet_covariance hC _ s)

/-- **The equilibria are the maxima of the sum rate.** A profile is an equilibrium if and only if no
other feasible profile has a larger sum rate with successive decoding. -/
theorem isNashEquilibrium_iff_isMaxOn (hC : IsRegular ν H C) (hp : ∀ s, 0 ≤ p s)
    (σ : (sameTime ν H p C).toStrategicGame.Profile) :
    (sameTime ν H p C).toStrategicGame.IsNashEquilibrium σ ↔
      ∀ τ : (sameTime ν H p C).toStrategicGame.Profile,
        (sumRate ν H p fun j => (τ j).val) ≤ sumRate ν H p fun j => (σ j).val := by
  constructor
  · intro hσ
    have := compactSpace (p := p) hC
    obtain ⟨μ, -, hμ⟩ := (isCompact_univ (X := ∀ i, (sameTime ν H p C).actions i)).exists_isMaxOn
      ⟨σ, mem_univ _⟩ (continuous_val (continuousOn_sumRate hC)).continuousOn
    have hμ' (τ : (sameTime ν H p C).toStrategicGame.Profile) := isMaxOn_iff.1 hμ τ (mem_univ τ)
    have hN : (sameTime ν H p C).toStrategicGame.IsNashEquilibrium μ :=
      ((isBestResponsePotential hC).isNashEquilibrium_iff μ).2 fun i a => hμ' _
    exact fun τ => (hμ' τ).trans_eq (sumRate_eq hC hp hN hσ)
  · exact fun h => ((isBestResponsePotential hC).isNashEquilibrium_iff σ).2 fun i a => h _

/-! ### One user after the other -/

/-- The channel of each single user tells its covariance matrices apart. This is weaker than
`Separates`, where the users send at the same time. -/
def SeparatesEach (ν : Measure Ω) (H : Ω → ∀ i, Matrix R (T i) ℂ) : Prop :=
  ∀ i, ∀ x : Matrix (T i) (T i) ℂ, (∀ᵐ ω ∂ν, H ω i * x * (H ω i)ᴴ = 0) → x = 0

omit [Fintype R] [DecidableEq R] [DecidableEq N] in
/-- If the channel tells the matrices of all users apart, then also those of each single user. -/
theorem Separates.separatesEach (h : Separates ν H) : SeparatesEach ν H := by
  classical
  intro i x hx
  have h₁ := h (update 0 i x) (hx.mono fun ω hω => ?_)
  · simpa using congrFun h₁ i
  · rw [Finset.sum_eq_single i (fun j _ hj => by simp [signal, update_of_ne hj]) (by simp)]
    simpa [signal] using hω

/-- Fix the matrices of all users except `i`. In this smaller game, the best replies of `i` are the
equilibria. -/
private theorem exists_game_fixed_others (hC : IsRegular ν H C)
    (σ : (sameTime ν H p C).toStrategicGame.Profile) (i : N) :
    ∃ (D : ∀ j, Set (S → Matrix (T j) (T j) ℂ))
      (q : C i → (sameTime ν H p D).toStrategicGame.Profile), IsRegular ν H D ∧ D i = C i ∧
        (∀ c, (q c i).val = c.val) ∧ (∀ c, ∀ j ≠ i, (q c j).val = (σ j).val) ∧
          ∀ c, (sameTime ν H p C).toStrategicGame.IsBestResponse σ i c →
            (sameTime ν H p D).toStrategicGame.IsNashEquilibrium (q c) := by
  let D : ∀ j, Set (S → Matrix (T j) (T j) ℂ) := update (fun j => {(σ j).val}) i (C i)
  have hDi : D i = C i := update_self _ _ _
  have hDj {j : N} (hj : j ≠ i) : D j = {(σ j).val} := update_of_ne hj _ _
  have hD : IsRegular ν H D := by
    refine ⟨hC.measurable, hC.integrable, fun j => ?_, fun j => ?_, fun j x hx s => ?_⟩
    · by_cases hj : j = i
      · subst hj
        rw [hDi]
        exact hC.convex j
      · rw [hDj hj]
        exact convex_singleton _
    · by_cases hj : j = i
      · subst hj
        rw [hDi]
        exact hC.isCompact j
      · rw [hDj hj]
        exact isCompact_singleton
    · by_cases hj : j = i
      · subst hj
        rw [hDi] at hx
        exact hC.posSemidef j x hx s
      · rw [hDj hj, mem_singleton_iff] at hx
        rw [hx]
        exact hC.posSemidef j _ (σ j).property s
  have hself (c : C i) : (deviate (G := (sameTime ν H p C).toStrategicGame) σ i c i).val = c.val :=
    congrArg Subtype.val (update_self i c σ)
  have hother (c : C i) {j : N} (hj : j ≠ i) :
      (deviate (G := (sameTime ν H p C).toStrategicGame) σ i c j).val = (σ j).val :=
    congrArg Subtype.val (update_of_ne hj c σ)
  have hmem (c : C i) (j : N) : (deviate (G := (sameTime ν H p C).toStrategicGame) σ i c j).val ∈
      D j := by
    by_cases hj : j = i
    · subst hj
      rw [hDi]
      exact Subtype.property _
    · rw [hDj hj, hother c hj]
      exact mem_singleton _
  let q (c : C i) : (sameTime ν H p D).toStrategicGame.Profile := fun j => ⟨_, hmem c j⟩
  have hN (c : C i) (hc : (sameTime ν H p C).toStrategicGame.IsBestResponse σ i c) :
      (sameTime ν H p D).toStrategicGame.IsNashEquilibrium (q c) := by
    intro j d
    have hd := d.property
    by_cases hj : j = i
    · subst hj
      have hd' : d.val ∈ C j := by rw [← hDi]; exact hd
      refine le_of_eq_of_le ?_ (hc ⟨d.val, hd'⟩)
      change (sameTime ν H p C).payoff _ j = (sameTime ν H p C).payoff _ j
      congr 1
      funext k
      by_cases hk : k = j
      · subst hk
        exact (congrArg Subtype.val (update_self k d (q c))).trans (hself ⟨d.val, hd'⟩).symm
      · exact (congrArg Subtype.val (update_of_ne hk d (q c))).trans
          ((hother c hk).trans (hother ⟨d.val, hd'⟩ hk).symm)
    · have : d = q c j := by
        refine Subtype.ext ?_
        have h₁ : d.val ∈ ({(σ j).val} : Set _) := by rw [← hDj hj]; exact hd
        have h₂ := hmem c j
        rw [hDj hj] at h₂
        exact h₁.trans h₂.symm
      rw [this, deviate_eq_self]
  exact ⟨D, q, hD, hDi, hself, fun c j hj => hother c hj, hN⟩

/-- **All best replies of a user give the same received signal.** -/
theorem ae_signal_eq_of_isBestResponse (hC : IsRegular ν H C) (hp : ∀ s, 0 ≤ p s)
    {σ : (sameTime ν H p C).toStrategicGame.Profile} {i : N}
    {a b : (sameTime ν H p C).toStrategicGame.strategy i}
    (ha : (sameTime ν H p C).toStrategicGame.IsBestResponse σ i a)
    (hb : (sameTime ν H p C).toStrategicGame.IsBestResponse σ i b) {s : S} (hs : 0 < p s) :
    ∀ᵐ ω ∂ν, H ω i * (a.val s - b.val s) * (H ω i)ᴴ = 0 := by
  obtain ⟨D, q, hD, -, hqi, hqj, hN⟩ := exists_game_fixed_others hC σ i
  filter_upwards [ae_covariance_eq hD hp (hN a ha) (hN b hb) hs] with ω hω
  simp only [covariance, add_right_inj] at hω
  have h₁ : ∑ j, (signal (H ω) (fun j => (q a j).val s) j -
      signal (H ω) (fun j => (q b j).val s) j) = 0 := by
    rw [Finset.sum_sub_distrib, hω, sub_self]
  rw [Finset.sum_eq_single i (fun j _ hj => ?_) (by simp)] at h₁
  · simp only [signal] at h₁
    rw [show (q a i).val = a.val from hqi a, show (q b i).val = b.val from hqi b] at h₁
    simpa only [Matrix.mul_sub, Matrix.sub_mul] using h₁
  · simp only [signal]
    rw [show (q a j).val = (σ j).val from hqj a j hj, show (q b j).val = (σ j).val from
      hqj b j hj, sub_self]

/-- Each user has only one best reply to the matrices of the others. -/
def HasUniqueReplies (ν : Measure Ω) (H : Ω → ∀ i, Matrix R (T i) ℂ) (p : S → ℝ)
    (C : ∀ i, Set (S → Matrix (T i) (T i) ℂ)) : Prop :=
  ∀ (σ : (sameTime ν H p C).toStrategicGame.Profile) i a b,
    (sameTime ν H p C).toStrategicGame.IsBestResponse σ i a →
      (sameTime ν H p C).toStrategicGame.IsBestResponse σ i b → a = b

/-- If the channel of each single user tells its matrices apart, then each user has only one best
reply. -/
theorem SeparatesEach.hasUniqueReplies (hH : SeparatesEach ν H) (hC : IsRegular ν H C)
    (hp : ∀ s, 0 < p s) : HasUniqueReplies ν H p C := fun _ i _ _ ha hb =>
  Subtype.ext (funext fun s => sub_eq_zero.1 (hH i _
    (ae_signal_eq_of_isBestResponse hC (fun s => (hp s).le) ha hb (hp s))))

/-- **Fixed channels.** If no channel is zero and only the power counts for the sets, then each user
has only one best reply. The channels can have a small rank. A user does not waste power in a
direction that does not reach the receiver. -/
theorem hasUniqueReplies_fixed {h : ∀ i, Matrix R (T i) ℂ}
    (hC : IsRegular (Measure.dirac ()) (fun _ => h) C) (hp : ∀ s, 0 < p s)
    (hC' : ∀ i, OnlyPower (C i)) (hh : ∀ i, h i ≠ 0) :
    HasUniqueReplies (Measure.dirac ()) (fun _ : Unit => h) p C := by
  intro σ i a b ha hb
  refine Subtype.ext (funext fun s => sub_eq_zero.1 ?_)
  refine eq_zero_of_signal_eq_zero (g := h i) ((hC.posSemidef i _ a.property s).1.sub
    (hC.posSemidef i _ b.property s).1) (fun u hu => ?_) ?_
  · obtain ⟨D, q, hD, hDi, hqi, -, hN⟩ := exists_game_fixed_others hC σ i
    have h₁ (c : C i) (hc : (sameTime (Measure.dirac ()) (fun _ : Unit => h) p
        C).toStrategicGame.IsBestResponse σ i c) : c.val s *ᵥ u = 0 := by
      have := mulVec_eq_zero_of_isNashEquilibrium hp hD (hN c hc) (by rw [hDi]; exact hC' i)
        (hh i) s hu
      rwa [hqi] at this
    rw [sub_mulVec, h₁ a ha, h₁ b hb, sub_zero]
  · simpa using ae_signal_eq_of_isBestResponse hC (fun s => (hp s).le) ha hb (hp s)

section Play

variable {x : ℕ → (sameTime ν H p C).toStrategicGame.Profile} {m : ℕ → N} {B : ℕ}

/-- A continuous function that has the same value at all equilibria converges to this value, if the
users choose their matrices one after the other. -/
theorem tendsto_of_forall_eq (hC : IsRegular ν H C)
    (hu : HasUniqueReplies ν H p C)
    (hx : (sameTime ν H p C).toStrategicGame.IsTurnPlay x m B) {X : Type*} [TopologicalSpace X]
    {g : (∀ i, S → Matrix (T i) (T i) ℂ) → X} (hg : ContinuousOn g (univ.pi C)) {c : X}
    (hc : ∀ σ, (sameTime ν H p C).toStrategicGame.IsNashEquilibrium σ →
      (g fun j => (σ j).val) = c) :
    Tendsto (fun t => g fun j => (x t j).val) atTop (𝓝 c) := by
  let _ (i : N) : TopologicalSpace ((sameTime ν H p C).toStrategicGame.strategy i) :=
    (inferInstance : TopologicalSpace ((sameTime ν H p C).actions i))
  have _ (i : N) : CompactSpace ((sameTime ν H p C).toStrategicGame.strategy i) :=
    compactSpace hC i
  have _ (i : N) : T2Space ((sameTime ν H p C).toStrategicGame.strategy i) :=
    (inferInstance : T2Space ((sameTime ν H p C).actions i))
  exact hx.tendsto_of_forall_eq (isBestResponsePotential hC)
    (continuous_val (continuousOn_sumRate hC)) hu
      (continuous_val hg) hc

/-- **The sum rate converges to its maximum**, from every start. The users choose their matrices one
after the other, and nobody waits longer than `B` steps.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), §8.2.1.1,
which refers to Yu et al. (2004). -/
theorem tendsto_potential (hC : IsRegular ν H C) (hp : ∀ s, 0 ≤ p s)
    (hu : HasUniqueReplies ν H p C)
    (hx : (sameTime ν H p C).toStrategicGame.IsTurnPlay x m B) :
    ∃ c, IsGreatest (sumRate ν H p '' univ.pi C) c ∧
      Tendsto (fun t => sumRate ν H p fun j => (x t j).val) atTop (𝓝 c) := by
  obtain ⟨σ, hσ⟩ := exists_isNashEquilibrium (r := fun _ _ => 0) hC hp
    fun i => ⟨_, (x 0 i).property⟩
  refine ⟨_, ⟨⟨_, fun i _ => (σ i).property, rfl⟩, ?_⟩, tendsto_of_forall_eq hC hu hx
    (continuousOn_sumRate hC) fun τ hτ => sumRate_eq hC hp hτ hσ⟩
  rintro _ ⟨y, hy, rfl⟩
  exact (isNashEquilibrium_iff_isMaxOn hC hp σ).1 hσ
    fun i => ⟨y i, hy i (mem_univ i)⟩

/-- **The matrices converge to the equilibrium**, from every start, if the channel tells the
matrices of all users apart. Then there is only one equilibrium. -/
theorem tendsto_equilibrium (hC : IsRegular ν H C) (hp : ∀ s, 0 < p s) (hH : Separates ν H)
    (hx : (sameTime ν H p C).toStrategicGame.IsTurnPlay x m B)
    {σ : (sameTime ν H p C).toStrategicGame.Profile}
    (hσ : (sameTime ν H p C).toStrategicGame.IsNashEquilibrium σ) :
    Tendsto (fun t j => (x t j).val) atTop (𝓝 fun j => (σ j).val) := by
  obtain ⟨τ, -, hu⟩ := existsUnique_isNashEquilibrium (r := fun _ _ => 0) hC hp
    (fun i => ⟨_, (x 0 i).property⟩) hH
  exact tendsto_of_forall_eq hC (hH.separatesEach.hasUniqueReplies hC hp) hx (g := id)
    continuousOn_id fun μ hμ => by rw [hu μ hμ, hu σ hσ]; rfl

end Play

/-- **Fixed channels: the received signals converge.** Let no channel be zero, and let only the
power count for the sets of the users. Then the covariance matrix of the received signals converges,
from every start. There can be many equilibria, but all of them have the same received signals. -/
theorem tendsto_covariance_fixed {h : ∀ i, Matrix R (T i) ℂ}
    (hC : IsRegular (Measure.dirac ()) (fun _ => h) C) (hp : ∀ s, 0 < p s)
    (hC' : ∀ i, OnlyPower (C i)) (hh : ∀ i, h i ≠ 0)
    {x : ℕ → (sameTime (Measure.dirac ()) (fun _ : Unit => h) p C).toStrategicGame.Profile}
    {m : ℕ → N} {B : ℕ}
    (hx : (sameTime (Measure.dirac ()) (fun _ : Unit => h) p C).toStrategicGame.IsTurnPlay x m B)
    {σ : (sameTime (Measure.dirac ()) (fun _ : Unit => h) p C).toStrategicGame.Profile}
    (hσ : (sameTime (Measure.dirac ()) (fun _ : Unit => h) p C).toStrategicGame.IsNashEquilibrium σ)
    (s : S) :
    Tendsto (fun t => covariance h Finset.univ fun j => (x t j).val s) atTop
      (𝓝 (covariance h Finset.univ fun j => (σ j).val s)) := by
  refine tendsto_of_forall_eq hC (hasUniqueReplies_fixed hC hp hC' hh) hx
    (g := fun z => covariance h Finset.univ fun j => z j s) (Continuous.continuousOn ?_)
      fun τ hτ => ?_
  · exact continuous_const.add (continuous_finsetSum _ fun j _ =>
      (continuous_const.matrix_mul (continuous_apply_apply j s)).matrix_mul continuous_const)
  · simpa using ae_covariance_eq hC (fun s => (hp s).le) hτ hσ (hp s)

/-- **Repeated water-filling converges**, for all fixed channels that are not zero. Each user has a
budget for the sum of the powers of its antennas. The users choose their covariance matrices one
after the other, and nobody waits longer than `B` steps. From every start, the sum rate converges to
the largest sum rate that the budgets allow.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), §8.2.1.1,
pages 213–214, which refers to Yu et al. (2004). -/
theorem tendsto_potential_budget {h : ∀ i, Matrix R (T i) ℂ} {P : N → ℝ} (hh : ∀ i, h i ≠ 0)
    {x : ℕ → (sameTime (Measure.dirac ()) (fun _ : Unit => h) (fun _ : Unit => 1)
      fun i => budget (fun _ => 1) (P i)).toStrategicGame.Profile} {m : ℕ → N} {B : ℕ}
    (hx : (sameTime (Measure.dirac ()) (fun _ : Unit => h) (fun _ : Unit => 1)
      fun i => budget (fun _ => 1) (P i)).toStrategicGame.IsTurnPlay x m B) :
    ∃ c, IsGreatest (sumRate (Measure.dirac ()) (fun _ : Unit => h) (fun _ : Unit => 1) ''
        univ.pi fun i => budget (fun _ => 1) (P i)) c ∧
      Tendsto (fun t => sumRate (Measure.dirac ()) (fun _ : Unit => h) (fun _ : Unit => 1)
        fun j => (x t j).val) atTop (𝓝 c) := by
  have hC := isRegular_fixed (h := h) (fun i => convex_budget (A := T i) (p := fun _ : Unit => 1)
    (P := P i)) (fun _ => isCompact_budget fun _ => one_pos) fun _ _ hx => hx.1
  exact tendsto_potential hC (fun _ => zero_le_one)
    (hasUniqueReplies_fixed hC (fun _ => one_pos) (fun _ => onlyPower_budget) hh) hx

end

end GameTheoryLib.Examples.MultipleAntennas
