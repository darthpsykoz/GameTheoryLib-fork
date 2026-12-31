module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Real

import GameTheoryLib.MathlibExtras.Atomless
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Prices that sellers advertise

Buyers do not search. Sellers send messages with a price, and each message reaches one random buyer.
A message costs `b`, and the production of a unit costs `c`. A buyer wants one unit, pays at most
`a`, and buys at the lowest price among the received messages.

There are many buyers and many messages. So the number of messages below a price that a buyer
receives has a Poisson law, and the chance to receive none of them is `exp (-m)` if there are `m`
such messages per buyer (`tendsto_chance_no_message`). Sellers enter as long as a message earns more
than it costs. So in an equilibrium, no price earns more than `b`, and all advertised prices earn
exactly `b`.

* There is exactly one equilibrium (`isAdEquilibrium_iff`). For each price `p` between `c + b` and
  `a`, there are `log ((p - c) / b)` messages with a price of at most `p` per buyer
  (`adLaw_real_Iic`). So sellers advertise all prices between `c + b` and `a`.
* The sellers send exactly the number of messages that is best for society
  (`IsAdEquilibrium.adSurplus_lt`). The share
  `b / (a - c)` of the buyers still receives no message
  (`IsAdEquilibrium.exp_neg_measureReal_univ`).

Reference: McMillan & Rothschild, *Search*, Handbook of Game Theory 2 (1994), ch. 27, page 913,
describe this model of Butters (1977) and why sellers advertise all these prices. The formula for
the law and the proofs are our own.
-/

namespace GameTheoryLib.Search

public section

open Filter MeasureTheory Set
open scoped Topology

variable {A : Measure ℝ} {a b c p : ℝ}

/-- Let `n` buyers receive `m n` messages, and let each message reach a random buyer. If there are
`x` messages per buyer in the limit, then the chance of a buyer to receive no message converges to
`exp (-x)`. -/
theorem tendsto_chance_no_message {m : ℕ → ℕ} {x : ℝ}
    (hm : Tendsto (fun n : ℕ => (m n : ℝ) / n) atTop (𝓝 x)) :
    Tendsto (fun n : ℕ => (1 - 1 / (n : ℝ)) ^ m n) atTop (𝓝 (Real.exp (-x))) := by
  have h₁ : Tendsto (fun n : ℕ => (n : ℝ) * Real.log (1 + -1 / (n : ℝ))) atTop (𝓝 (-1)) := by
    refine (Real.tendsto_mul_log_one_add_of_tendsto (g := fun y => -1 / y) ?_).comp
      tendsto_natCast_atTop_atTop
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ne_atTop 0] with y hy
    field_simp
  have h₂ := (Real.continuous_exp.tendsto _).comp (hm.mul h₁)
  rw [mul_neg_one] at h₂
  refine h₂.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with n hn
  have hn' : (1 : ℝ) < n := by exact_mod_cast hn
  have h₃ : 0 < 1 - 1 / (n : ℝ) := by
    rw [sub_pos, div_lt_one (by linarith)]
    exact hn'
  have h₄ : (m n : ℝ) / n * (n * Real.log (1 + -1 / (n : ℝ))) =
      m n * Real.log (1 - 1 / (n : ℝ)) := by
    rw [show 1 + -1 / (n : ℝ) = 1 - 1 / n by ring]
    field_simp
  rw [Function.comp_apply, h₄, Real.exp_nat_mul, Real.exp_log h₃]

/-- The chance to win if a buyer receives other messages with the same price. Their number has a
Poisson law with the mean `m`, and the buyer chooses a random one of the messages. -/
@[expose] noncomputable def tieShare (m : ℝ) : ℝ := if m = 0 then 1 else (1 - Real.exp (-m)) / m

/-- The chance that a message with the price `p` leads to a sale. Here `A s` is the number of
messages per buyer with a price in `s`. -/
@[expose] noncomputable def saleChance (A : Measure ℝ) (p : ℝ) : ℝ :=
  Real.exp (-A.real (Iio p)) * tieShare (A.real {p})

/-- What a message with the price `p` earns, without the cost of the message. -/
@[expose] noncomputable def adRevenue (A : Measure ℝ) (a c p : ℝ) : ℝ :=
  if p ≤ a then (p - c) * saleChance A p else 0

/-- The measure `A` gives the number of messages per buyer. This is an *equilibrium* if no message
earns more than it costs, and almost all messages of the sellers earn exactly what they cost. -/
structure IsAdEquilibrium (A : Measure ℝ) (a b c : ℝ) : Prop where
  /-- There is no gain from another message. -/
  le : ∀ p, adRevenue A a c p ≤ b
  /-- The messages of the sellers earn their cost. -/
  eq : ∀ᵐ p ∂A, adRevenue A a c p = b

/-- The equilibrium messages, sorted by their prices: the message at the position `u` has the price
`c + b * exp u`. -/
@[expose] noncomputable def adLaw (a b c : ℝ) : Measure ℝ :=
  (volume.restrict (Icc 0 (Real.log ((a - c) / b)))).map fun u => c + b * Real.exp u

private theorem exp_neg_le_tieShare {m : ℝ} (hm : 0 ≤ m) : Real.exp (-m) ≤ tieShare m := by
  rw [tieShare]
  split_ifs with h
  · rw [h, neg_zero, Real.exp_zero]
  · have hm' : 0 < m := hm.lt_of_ne' h
    rw [le_div_iff₀ hm']
    have h₁ := Real.add_one_le_exp m
    have h₂ : Real.exp (-m) * Real.exp m = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    nlinarith [Real.exp_pos (-m)]

private theorem tieShare_lt_one {m : ℝ} (hm : 0 < m) : tieShare m < 1 := by
  rw [tieShare, ite_eq_right hm.ne', div_lt_one hm]
  linarith [Real.add_one_lt_exp (neg_ne_zero.2 hm.ne')]

private theorem tieShare_pos {m : ℝ} (hm : 0 ≤ m) : 0 < tieShare m :=
  (Real.exp_pos _).trans_le (exp_neg_le_tieShare hm)

private theorem saleChance_pos (A : Measure ℝ) (p : ℝ) : 0 < saleChance A p :=
  mul_pos (Real.exp_pos _) (tieShare_pos measureReal_nonneg)

private theorem saleChance_of_singleton (h : A.real {p} = 0) :
    saleChance A p = Real.exp (-A.real (Iio p)) := by
  rw [saleChance, h, tieShare, ite_eq_left rfl, mul_one]

private theorem mem_Ioc_of_adRevenue_eq (hb : 0 < b) (h : adRevenue A a c p = b) :
    p ∈ Ioc c a := by
  rw [adRevenue] at h
  split_ifs at h with hpa
  · refine ⟨?_, hpa⟩
    linarith [pos_of_mul_pos_left (h ▸ hb) (saleChance_pos A p).le]
  · exact absurd h hb.ne

section Equilibrium

variable [IsFiniteMeasure A]

/-- No price has a positive number of messages. A slightly lower price would sell more. -/
private theorem IsAdEquilibrium.measureReal_singleton (h : IsAdEquilibrium A a b c) (hb : 0 < b)
    (p : ℝ) : A.real {p} = 0 := by
  by_contra hne
  have hm : 0 < A.real {p} := measureReal_nonneg.lt_of_ne' hne
  have hp : adRevenue A a c p = b := by
    by_contra hp
    refine hne ?_
    rw [measureReal_def, measure_mono_null (t := {p | ¬adRevenue A a c p = b})
      (singleton_subset_iff.2 hp) (ae_iff.1 h.eq), ENNReal.toReal_zero]
  have hmem := mem_Ioc_of_adRevenue_eq hb hp
  have hlim : Tendsto (fun x => (x - c) * Real.exp (-A.real (Iio p))) (𝓝[<] p)
      (𝓝 ((p - c) * Real.exp (-A.real (Iio p)))) :=
    (Continuous.tendsto (by fun_prop) p).mono_left nhdsWithin_le_nhds
  have hle : (p - c) * Real.exp (-A.real (Iio p)) ≤ b := by
    refine le_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsLT hmem.1] with x hx
    refine le_trans ?_ (h.le x)
    rw [adRevenue, ite_eq_left (hx.2.le.trans hmem.2)]
    refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.2 hx.1.le)
    have h₁ : A.real (Iio x) + A.real {x} ≤ A.real (Iio p) := by
      rw [← measureReal_union (by simp) (measurableSet_singleton x)]
      refine measureReal_mono ?_
      rintro y (hy | rfl)
      · exact lt_trans hy hx.2
      · exact hx.2
    calc Real.exp (-A.real (Iio p)) ≤ Real.exp (-A.real (Iio x)) * Real.exp (-A.real {x}) := by
          rw [← Real.exp_add]
          exact Real.exp_le_exp.2 (by linarith)
      _ ≤ _ := mul_le_mul_of_nonneg_left (exp_neg_le_tieShare measureReal_nonneg)
          (Real.exp_pos _).le
  rw [adRevenue, ite_eq_left hmem.2, saleChance, ← mul_assoc] at hp
  have h₂ : 0 < (p - c) * Real.exp (-A.real (Iio p)) :=
    mul_pos (sub_pos.2 hmem.1) (Real.exp_pos _)
  linarith [mul_lt_mul_of_pos_left (tieShare_lt_one hm) h₂]

private theorem measureReal_Iio_eq (h₀ : A.real {p} = 0) : A.real (Iio p) = A.real (Iic p) := by
  rw [← Iio_union_right, measureReal_union (by simp) (measurableSet_singleton p), h₀, add_zero]

/-- **The number of messages up to a price**, in each equilibrium. -/
theorem IsAdEquilibrium.measureReal_Iic (h : IsAdEquilibrium A a b c) (hb : 0 < b)
    (hp : p ∈ Ioc c a) : A.real (Iic p) = max 0 (Real.log ((p - c) / b)) := by
  have h₀ := h.measureReal_singleton hb
  have hrevenue {x : ℝ} (hx : x ≤ a) :
      adRevenue A a c x = (x - c) * Real.exp (-A.real (Iic x)) := by
    rw [adRevenue, ite_eq_left hx, saleChance_of_singleton (h₀ x), measureReal_Iio_eq (h₀ x)]
  have hlog {x : ℝ} (hx : c < x) : (x - c) * Real.exp (-Real.log ((x - c) / b)) = b := by
    have h₁ : 0 < x - c := sub_pos.2 hx
    rw [Real.exp_neg, Real.exp_log (div_pos h₁ hb)]
    field_simp
  refine le_antisymm (le_of_not_gt fun hlt => ?_) (max_le measureReal_nonneg ?_)
  · -- Close below `p`, there are prices with too many cheaper messages.
    have hpos : 0 < A.real (Iic p) := (le_max_left _ _).trans_lt hlt
    obtain ⟨x, hxp, hx, hsmall⟩ :=
      MathlibExtras.exists_measureReal_Ioc_lt h₀ h.eq hpos (sub_pos.2 hlt)
    have hmem := mem_Ioc_of_adRevenue_eq hb hx
    rw [hrevenue hmem.2, ← hlog hmem.1] at hx
    have h₁ := Real.exp_injective (mul_left_cancel₀ (sub_pos.2 hmem.1).ne' hx)
    have h₂ : A.real (Iic p) = A.real (Iic x) + A.real (Ioc x p) := by
      rw [← Iic_union_Ioc_eq_Iic hxp, measureReal_union (by
        rw [Set.disjoint_left]
        exact fun y hy hy' => hy'.1.not_ge hy) measurableSet_Ioc]
    have h₃ : Real.log ((x - c) / b) ≤ Real.log ((p - c) / b) :=
      Real.log_le_log (div_pos (sub_pos.2 hmem.1) hb) (by gcongr)
    linarith [le_max_right 0 (Real.log ((p - c) / b))]
  · have h₁ := h.le p
    rw [hrevenue hp.2] at h₁
    have h₂ := le_of_mul_le_mul_left (h₁.trans_eq (hlog hp.1).symm) (sub_pos.2 hp.1)
    linarith [Real.exp_le_exp.1 h₂]

end Equilibrium

private theorem measurable_adPrice (b c : ℝ) : Measurable fun u => c + b * Real.exp u := by
  fun_prop

/-- In `adLaw`, a buyer receives finitely many messages on average. -/
instance isFiniteMeasure_adLaw : IsFiniteMeasure (adLaw a b c) := by
  unfold adLaw
  infer_instance

private theorem adPrice_lt_iff (hb : 0 < b) (hp : c < p) {u : ℝ} :
    c + b * Real.exp u < p ↔ u < Real.log ((p - c) / b) := by
  rw [Real.lt_log_iff_exp_lt (div_pos (sub_pos.2 hp) hb), lt_div_iff₀ hb]
  constructor <;> intro h <;> linarith

private theorem adLaw_real_singleton (hb : 0 < b) (p : ℝ) : (adLaw a b c).real {p} = 0 := by
  rw [measureReal_def, adLaw,
    Measure.map_apply (measurable_adPrice b c) (measurableSet_singleton p),
    measure_mono_null (t := {Real.log ((p - c) / b)}) ?_ (by simp), ENNReal.toReal_zero]
  intro u hu
  have h₁ : c + b * Real.exp u = p := hu
  rw [mem_singleton_iff, ← h₁, add_sub_cancel_left, mul_div_cancel_left₀ _ hb.ne', Real.log_exp]

/-- **The equilibrium messages.** There are `log ((p - c) / b)` messages per buyer with a price of
at most `p`, for prices `p` from `c + b` to `a`. For prices from `c` to `c + b`, there are none. -/
theorem adLaw_real_Iic (hb : 0 < b) (hp : p ∈ Ioc c a) :
    (adLaw a b c).real (Iic p) = max 0 (Real.log ((p - c) / b)) := by
  rw [← measureReal_Iio_eq (adLaw_real_singleton hb p)]
  have h₁ : ((fun u => c + b * Real.exp u) ⁻¹' Iio p) ∩ Icc 0 (Real.log ((a - c) / b)) =
      Ico 0 (Real.log ((p - c) / b)) := by
    ext u
    have h₂ : Real.log ((p - c) / b) ≤ Real.log ((a - c) / b) :=
      Real.log_le_log (div_pos (sub_pos.2 hp.1) hb) (by
        have := hp.2
        gcongr)
    constructor
    · exact fun h => ⟨h.2.1, (adPrice_lt_iff hb hp.1).1 h.1⟩
    · exact fun h => ⟨(adPrice_lt_iff hb hp.1).2 h.2, h.1, h.2.le.trans h₂⟩
  rw [measureReal_def, adLaw, Measure.map_apply (measurable_adPrice b c) measurableSet_Iio,
    Measure.restrict_apply (measurable_adPrice b c measurableSet_Iio), h₁, Real.volume_Ico,
    sub_zero, ENNReal.toReal_ofReal', max_comm]

/-- The law `adLaw` is an equilibrium. -/
theorem isAdEquilibrium_adLaw (hb : 0 < b) (hca : c < a) : IsAdEquilibrium (adLaw a b c) a b c := by
  have hrevenue {p : ℝ} (hp : p ∈ Ioc c a) : adRevenue (adLaw a b c) a c p =
      (p - c) * Real.exp (-max 0 (Real.log ((p - c) / b))) := by
    rw [adRevenue, ite_eq_left hp.2, saleChance_of_singleton (adLaw_real_singleton hb p),
      measureReal_Iio_eq (adLaw_real_singleton hb p), adLaw_real_Iic hb hp]
  have hlog {x : ℝ} (hx : c < x) : (x - c) * Real.exp (-Real.log ((x - c) / b)) = b := by
    have h₁ : 0 < x - c := sub_pos.2 hx
    rw [Real.exp_neg, Real.exp_log (div_pos h₁ hb)]
    field_simp
  refine ⟨fun p => ?_, ?_⟩
  · by_cases hpa : p ≤ a
    · rcases le_or_gt p c with hpc | hpc
      · rw [adRevenue, ite_eq_left hpa]
        exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) (saleChance_pos _ p).le).trans hb.le
      · rw [hrevenue ⟨hpc, hpa⟩]
        refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg (le_max_right _ _)))
          (sub_nonneg.2 hpc.le)).trans_eq (hlog hpc)
    · rw [adRevenue, ite_eq_right hpa]
      exact hb.le
  · have hsupport : ∀ᵐ p ∂adLaw a b c, p ∈ Icc (c + b) a := by
      refine (ae_map_iff (measurable_adPrice b c).aemeasurable measurableSet_Icc).2 ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
      constructor
      · have := Real.one_le_exp hu.1
        nlinarith
      · have h₁ := Real.exp_le_exp.2 hu.2
        rw [Real.exp_log (div_pos (sub_pos.2 hca) hb), le_div_iff₀ hb] at h₁
        linarith
    filter_upwards [hsupport] with p hp
    have hpc : c < p := by linarith [hp.1]
    have h₁ : 0 ≤ Real.log ((p - c) / b) := by
      refine Real.log_nonneg ?_
      rw [le_div_iff₀ hb]
      linarith [hp.1]
    rw [hrevenue ⟨hpc, hp.2⟩, max_eq_right h₁, hlog hpc]

/-- **There is exactly one equilibrium.** In it, sellers advertise all prices from `c + b` to `a`.

Reference: McMillan & Rothschild, *Search* (1994), page 913, who show in words that sellers
advertise all these prices. -/
theorem isAdEquilibrium_iff [IsFiniteMeasure A] (hb : 0 < b) (hca : c < a) :
    IsAdEquilibrium A a b c ↔ A = adLaw a b c := by
  refine ⟨fun h => ?_, fun h => h ▸ isAdEquilibrium_adLaw hb hca⟩
  have h' := isAdEquilibrium_adLaw hb hca
  have hlow {B : Measure ℝ} (hB : IsAdEquilibrium B a b c) {p : ℝ} (hp : p ≤ c) :
      B (Iic p) = 0 :=
    measure_eq_zero_iff_ae_notMem.2 (hB.eq.mono fun x hx hxp =>
      ((mem_Ioc_of_adRevenue_eq hb hx).1.trans_le (mem_Iic.1 hxp)).not_ge hp)
  have hhigh {B : Measure ℝ} (hB : IsAdEquilibrium B a b c) {p : ℝ} (hp : a ≤ p) :
      B (Iic p) = B (Iic a) :=
    measure_congr (hB.eq.mono fun x hx =>
      ⟨fun _ => (mem_Ioc_of_adRevenue_eq hb hx).2, fun hxa => le_trans hxa hp⟩)
  have hmid {p : ℝ} (hp : p ∈ Ioc c a) : A (Iic p) = adLaw a b c (Iic p) := by
    rw [← measureReal_eq_measureReal_iff, h.measureReal_Iic hb hp, h'.measureReal_Iic hb hp]
  refine Measure.ext_of_Iic _ _ fun p => ?_
  rcases le_or_gt p c with hpc | hpc
  · rw [hlow h hpc, hlow h' hpc]
  · rcases le_total p a with hpa | hpa
    · exact hmid ⟨hpc, hpa⟩
    · rw [hhigh h hpa, hhigh h' hpa, hmid ⟨hca, le_rfl⟩]

/-- The number of messages per buyer in the equilibrium. -/
theorem IsAdEquilibrium.measureReal_univ [IsFiniteMeasure A] (h : IsAdEquilibrium A a b c)
    (hb : 0 < b) (hca : c < a) : A.real univ = max 0 (Real.log ((a - c) / b)) := by
  rw [← h.measureReal_Iic hb ⟨hca, le_rfl⟩]
  exact measureReal_congr (h.eq.mono fun x hx =>
    ⟨fun _ => (mem_Ioc_of_adRevenue_eq hb hx).2, fun _ => mem_univ x⟩)

/-- In the equilibrium, the share `b / (a - c)` of the buyers receives no message, although all of
them want the good. -/
theorem IsAdEquilibrium.exp_neg_measureReal_univ [IsFiniteMeasure A] (h : IsAdEquilibrium A a b c)
    (hb : 0 < b) (hbca : b ≤ a - c) : Real.exp (-A.real univ) = b / (a - c) := by
  have hac : 0 < a - c := hb.trans_le hbca
  rw [h.measureReal_univ hb (sub_pos.1 hac),
    max_eq_right (Real.log_nonneg ((one_le_div hb).2 hbca)), Real.exp_neg,
    Real.exp_log (div_pos hac hb), inv_div]

/-- The surplus of society per buyer, if there are `n` messages per buyer. The share
`1 - exp (-n)` of the buyers receives a message. Each of them gets a good that is worth `a - c` more
than its production. -/
@[expose] noncomputable def adSurplus (a b c n : ℝ) : ℝ := (a - c) * (1 - Real.exp (-n)) - b * n

/-- **The sellers send the best number of messages for society**, and no other number is as good.

This is a well-known result of Butters (1977), which the source does not state. The proof is our
own. -/
theorem IsAdEquilibrium.adSurplus_lt [IsFiniteMeasure A] (h : IsAdEquilibrium A a b c)
    (hb : 0 < b) (hca : c < a) {n : ℝ} (hn : 0 ≤ n) (hne : n ≠ A.real univ) :
    adSurplus a b c n < adSurplus a b c (A.real univ) := by
  rw [h.measureReal_univ hb hca] at hne ⊢
  have hac : 0 < a - c := sub_pos.2 hca
  rcases le_total 0 (Real.log ((a - c) / b)) with h₀ | h₀
  · rw [max_eq_right h₀] at hne ⊢
    set N := Real.log ((a - c) / b)
    have hN : a - c = b * Real.exp N := by
      rw [Real.exp_log (div_pos hac hb)]
      field_simp
    have h₁ : Real.exp N * Real.exp (-N) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have h₂ : Real.exp N * Real.exp (-n) = Real.exp (N - n) := by
      rw [← Real.exp_add, sub_eq_add_neg]
    have h₃ := Real.add_one_lt_exp (sub_ne_zero.2 hne.symm)
    have h₄ (m : ℝ) : adSurplus a b c m =
        b * (Real.exp N - Real.exp N * Real.exp (-m) - m) := by
      rw [adSurplus, hN]
      ring
    rw [h₄, h₄, h₁, h₂]
    exact mul_lt_mul_of_pos_left (by linarith) hb
  · rw [max_eq_left h₀] at hne ⊢
    have h₁ : a - c ≤ b := by
      have := Real.exp_le_exp.2 h₀
      rwa [Real.exp_log (div_pos hac hb), Real.exp_zero, div_le_one hb] at this
    have hn' : 0 < n := hn.lt_of_ne' hne
    have h₂ := Real.add_one_lt_exp (neg_ne_zero.2 hne)
    have h₃ : (a - c) * (1 - Real.exp (-n)) < (a - c) * n :=
      mul_lt_mul_of_pos_left (by linarith) hac
    have h₄ := mul_le_mul_of_nonneg_right h₁ hn
    rw [adSurplus, adSurplus, neg_zero, Real.exp_zero]
    linarith

end

end GameTheoryLib.Search
