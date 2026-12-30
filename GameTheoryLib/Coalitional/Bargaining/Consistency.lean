module

public import GameTheoryLib.Coalitional.Bargaining.KalaiSmorodinsky
public import GameTheoryLib.Coalitional.Bargaining.Nash

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith

/-!
# Renegotiation among some of the players

After an agreement, some players may want to bargain again about their own payoffs, while all other
players keep what they have. The Nash solution is consistent: if the smaller group uses it again,
then nothing changes.
-/

open Set

namespace GameTheoryLib

namespace BargainingGame

variable {N : Type*} {G : BargainingGame N} {x : N → ℝ}

@[expose] public section

open Classical in
/-- The payoffs `y` for the players in `S`, and `x` for all others. -/
noncomputable def combine (S : Set N) (x : N → ℝ) (y : S → ℝ) (i : N) : ℝ :=
  if h : i ∈ S then y ⟨i, h⟩ else x i

@[simp]
theorem combine_coe (S : Set N) (x : N → ℝ) (y : S → ℝ) (i : S) : combine S x y i = y i :=
  dite_eq_left i.2

theorem combine_of_notMem {S : Set N} (x : N → ℝ) (y : S → ℝ) {i : N} (hi : i ∉ S) :
    combine S x y i = x i := dite_eq_right hi

theorem combine_restrict (S : Set N) (x : N → ℝ) : combine S x (fun i => x i) = x := by
  funext i
  unfold combine
  split <;> rfl

/-- The players in `S` bargain again, and all others keep their payoffs from the agreement `x`.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed., 2020), Definition 16.36. -/
noncomputable def renegotiate (G : BargainingGame N) (hG : G.IsComprehensive) (x : N → ℝ)
    (hx : x ∈ G.alternatives) (hlt : ∀ i, G.disagreement i < x i) (S : Set N) :
    BargainingGame S where
  alternatives := {y | combine S x y ∈ G.alternatives}
  disagreement i := G.disagreement i
  isCompact := by
    have hclosed : IsClosed {z : N → ℝ | ∀ i ∉ S, z i = x i} := by
      simp only [ofPred_forall]
      exact isClosed_iInter fun i => isClosed_iInter fun _ =>
        isClosed_eq (continuous_apply i) continuous_const
    convert (G.isCompact.inter_right hclosed).image
      (f := fun z (i : S) => z i) (by fun_prop) using 1
    ext y
    refine ⟨fun h => ⟨_, ⟨h, fun i => combine_of_notMem x y⟩, funext (combine_coe S x y)⟩, ?_⟩
    rintro ⟨z, ⟨hz, hzx⟩, rfl⟩
    have : combine S x (fun i => z i) = z := funext fun i => by
      by_cases hi : i ∈ S
      · exact combine_coe S x _ ⟨i, hi⟩
      · rw [combine_of_notMem x _ hi, hzx i hi]
    exact mem_ofPred_eq ▸ this.symm ▸ hz
  convex := by
    intro y hy z hz s t hs ht hst
    have : combine S x (s • y + t • z) = s • combine S x y + t • combine S x z := by
      funext i
      by_cases hi : i ∈ S
      · lift i to S using hi
        simp
      · simp [combine_of_notMem x _ hi, ← add_mul, hst]
    exact mem_ofPred_eq ▸ this ▸ G.convex hy hz hs ht hst
  disagreement_mem := by
    refine (hG x hx).2 _ (fun i => ?_) fun i => ?_ <;> by_cases hi : i ∈ S
    · exact (combine_coe S x (fun i => G.disagreement i) ⟨i, hi⟩).ge
    · exact (combine_of_notMem x _ hi).symm ▸ (hlt i).le
    · exact (combine_coe S x (fun i => G.disagreement i) ⟨i, hi⟩).trans_le (hlt i).le
    · exact (combine_of_notMem x _ hi).le
  exists_lt := ⟨fun i => x i, mem_ofPred_eq ▸ (combine_restrict S x).symm ▸ hx, fun i => hlt i⟩

/-- In the game among the players in `S`, too, the players can give up a part of their gains. -/
theorem renegotiate_isComprehensive (hG : G.IsComprehensive) (hx : x ∈ G.alternatives)
    (hlt : ∀ i, G.disagreement i < x i) (S : Set N) :
    (G.renegotiate hG x hx hlt S).IsComprehensive := by
  intro y hy
  obtain ⟨hd, h⟩ := hG _ hy
  refine ⟨fun i => (hd i).trans_eq (combine_coe S x y i), fun z hz hzy => h _ (fun i => ?_)
    fun i => ?_⟩ <;> by_cases hi : i ∈ S
  · exact (hz ⟨i, hi⟩).trans_eq (combine_coe S x z ⟨i, hi⟩).symm
  · exact (combine_of_notMem x z hi).symm ▸ (hlt i).le
  · exact (combine_coe S x z ⟨i, hi⟩).trans_le ((hzy ⟨i, hi⟩).trans_eq
      (combine_coe S x y ⟨i, hi⟩).symm)
  · rw [combine_of_notMem x _ hi, combine_of_notMem x _ hi]

/-- **The Nash solution is consistent.** If some players bargain again while the others keep their
payoffs from the Nash solution, then the Nash solution gives them the same payoffs as before.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed., 2020), Theorem 16.38, the part that is
about the properties of the Nash solution. -/
theorem nashSolution_renegotiate [Fintype N] (hG : G.IsComprehensive) (S : Set N) [Fintype S] :
    (G.renegotiate hG G.nashSolution G.isNashSolution_nashSolution.1
      G.isNashSolution_nashSolution.lt S).nashSolution = fun i : S => G.nashSolution i := by
  classical
  have h := G.isNashSolution_nashSolution
  symm
  refine isNashSolution_iff_eq.1 ⟨?_, fun i => (h.lt i).le, fun y hy hd => ?_⟩
  · exact mem_ofPred_eq ▸ (combine_restrict S G.nashSolution).symm ▸ h.1
  · have hsplit (z : S → ℝ) : G.nashProduct (combine S G.nashSolution z) =
        (∏ i : S, (z i - G.disagreement i)) *
          ∏ i : {i // i ∉ S}, (G.nashSolution i - G.disagreement i) := by
      rw [nashProduct, ← Fintype.prod_subtype_mul_prod_subtype (· ∈ S)]
      congr 1
      · exact Finset.prod_congr (by ext; simp) fun i _ => by rw [combine_coe S _ z i]
      · exact Finset.prod_congr rfl fun i _ => by rw [combine_of_notMem _ z i.2]
    have hmax := h.2.2 _ hy fun i => by
      by_cases hi : i ∈ S
      · exact (hd ⟨i, hi⟩).trans_eq (combine_coe S _ y ⟨i, hi⟩).symm
      · exact (combine_of_notMem _ y hi).symm ▸ (h.lt i).le
    rw [hsplit, ← combine_restrict S G.nashSolution, hsplit, combine_restrict] at hmax
    exact le_of_mul_le_mul_right hmax (Finset.prod_pos fun i _ => sub_pos.2 (h.lt i))

end

end BargainingGame

end GameTheoryLib
