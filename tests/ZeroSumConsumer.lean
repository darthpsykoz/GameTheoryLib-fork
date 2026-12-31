import GameTheoryLib.NormalForm.ZeroSum

open GameTheoryLib

example {U W : Type u} {C : Type v} [AddGroup C] [Preorder C] [AddLeftMono C] [AddRightMono C]
    (G : ZeroSumGame U W C) (u : U) (w : W) :
    G.IsSaddlePoint u w ↔
      G.toStrategicGame.IsNashEquilibrium (G.toTwoPlayerGame.profile u w) :=
  G.isSaddlePoint_iff_isNashEquilibrium u w

section ZeroSum

variable {U : Type u} {W : Type v} {C : Type w} (G : ZeroSumGame U W C) {u u' : U} {w w' : W}

example [Preorder C] (h : IsSaddlePointOn Set.univ Set.univ G.cost u w)
    (h' : G.IsSaddlePoint u' w') : G.IsSaddlePoint u w' ∧ G.IsSaddlePoint u' w :=
  ((G.isSaddlePoint_iff_isSaddlePointOn u w).mpr h).interchange h'

example [PartialOrder C] (h : G.IsSaddlePoint u w) (h' : G.IsSaddlePoint u' w') :
    G.cost u w' = G.cost u w :=
  (h.interchange h').1.cost_eq h

example [PartialOrder C] [Neg C] :
    G.toTwoPlayerGame.IsStackelbergResponse .optimistic u w ↔
      G.toTwoPlayerGame.IsStackelbergResponse .pessimistic u w :=
  (G.isStackelbergResponse_iff _ u w).trans (G.isStackelbergResponse_iff _ u w).symm

variable [Finite U] [Nonempty U] [Finite W] [Nonempty W]

example [Lattice C] (h : G.IsSaddlePoint u w) : G.lowerValue = G.upperValue :=
  h.values_eq.1.trans h.values_eq.2.symm

example [LinearOrder C] : ∃ u w, G.lowerValue ≤ G.cost u w ∧ G.cost u w ≤ G.upperValue := by
  obtain ⟨u, hu⟩ := G.exists_cost_le_upperValue
  obtain ⟨w, hw⟩ := G.exists_lowerValue_le_cost
  exact ⟨u, w, hw u, hu w⟩

example [LinearOrder C] {c : C} (hu : ∃ u, ∀ w, G.cost u w ≤ c)
    (hw : ∃ w, ∀ u, c ≤ G.cost u w) : ∃ u w, G.IsSaddlePoint u w ∧ G.cost u w = c := by
  have hl := G.le_lowerValue_iff.mpr hw
  have hh := G.upperValue_le_iff.mpr hu
  obtain ⟨u, w, h⟩ := G.lowerValue_eq_upperValue_iff.mp
    (le_antisymm G.lowerValue_le_upperValue (hh.trans hl))
  obtain ⟨h₁, h₂⟩ := h.values_eq
  exact ⟨u, w, h, le_antisymm (h₂.ge.trans hh) (hl.trans h₁.le)⟩

variable [AddGroup C] [LinearOrder C] [AddLeftMono C] [AddRightMono C]

example (rule : TieBreaking) (h : G.IsSaddlePoint u w) :
    G.toTwoPlayerGame.IsStackelbergEquilibrium rule u w :=
  (G.isStackelbergEquilibrium_iff rule u w).mpr
    ⟨((G.isSaddlePoint_iff u w).mp h).2, h.values_eq.2.symm⟩

-- A Stackelberg commitment secures the upper value against every column.
example {rule : TieBreaking} (h : G.toTwoPlayerGame.IsStackelbergEquilibrium rule u w) :
    ∀ y, G.cost u y ≤ G.upperValue := by
  obtain ⟨hw, heq⟩ := (G.isStackelbergEquilibrium_iff rule u w).mp h
  exact fun y => (hw y).trans_eq heq

example : G.toTwoPlayerGame.stackelbergValue .optimistic =
    G.toTwoPlayerGame.stackelbergValue .pessimistic := by
  rw [G.stackelbergValue_eq_neg_upperValue, G.stackelbergValue_eq_neg_upperValue]

end ZeroSum

section Mixed

open Convexity

variable {U : Type u} {W : Type v} (G : ZeroSumGame U W ℝ) (p : MixedStrategy U) (q : MixedStrategy W)

example (u : U) (w : W) : G.mixedExtension.cost (.single u) (.single w) = G.cost u w := by
  simp

example [Fintype U] [Fintype W] :
    G.mixedExtension.cost p q = ∑ u, ∑ w, p.weights u * q.weights w * G.cost u w :=
  G.expectedCost_eq_sum p q

example (w : W) : G.expectedCost p (.single w) = p.iConvexComb fun u => G.cost u w := by
  rw [G.expectedCost_eq_iConvexComb_right, iConvexComb_single]

example {ι : Type*} (r : MixedStrategy ι) (rows : ι → MixedStrategy U) :
    G.expectedCost (r.iConvexComb rows) q = r.iConvexComb fun i => G.expectedCost (rows i) q :=
  (G.isAffineMap_expectedCost_left q).map_iConvexComb r rows

example {ι : Type*} (r : MixedStrategy ι) (cols : ι → MixedStrategy W) :
    G.expectedCost p (r.iConvexComb cols) = r.iConvexComb fun i => G.expectedCost p (cols i) :=
  (G.isAffineMap_expectedCost_right p).map_iConvexComb r cols

example : G.mixedExtension.IsSaddlePoint p q ↔
    (∀ u ∈ p.weights.support, ∀ u',
      G.expectedCost (.single u) q ≤ G.expectedCost (.single u') q) ∧
    (∀ w ∈ q.weights.support, ∀ w',
      G.expectedCost p (.single w') ≤ G.expectedCost p (.single w)) := by
  rw [G.mixedExtension.isSaddlePoint_iff]
  exact and_congr (G.minimizes_expectedCost_iff p q) (G.maximizes_expectedCost_iff p q)

example (h : G.mixedExtension.IsSaddlePoint p q) {u v : U}
    (hlt : G.expectedCost (.single v) q < G.expectedCost (.single u) q) :
    p.weights u = 0 := by
  have hmin := ((G.mixedExtension.isSaddlePoint_iff p q).mp h).1
  by_contra hu
  exact hlt.not_ge ((G.minimizes_expectedCost_iff p q).mp hmin u
    (Finsupp.mem_support_iff.mpr hu) v)

end Mixed

section Minimax

variable {U : Type u} {W : Type v}

example {C : Type*} [ConditionallyCompleteLattice C] {G : ZeroSumGame U W C}
    {u : U} {w : W} (h : G.IsSaddlePoint u w)
    (hrow : ∀ x, BddAbove (Set.range (G.cost x)))
    (hcol : ∀ y, BddBelow (Set.range fun x => G.cost x y)) :
    (⨆ y, ⨅ x, G.cost x y) = ⨅ x, ⨆ y, G.cost x y :=
  (h.iSup_iInf_eq hcol).trans (h.iInf_iSup_eq hrow).symm

variable (G : ZeroSumGame U W ℝ)

-- A cost continuous on the feasible product supplies both slice hypotheses.
example [TopologicalSpace U] [AddCommGroup U] [Module ℝ U]
    [IsTopologicalAddGroup U] [ContinuousSMul ℝ U]
    [TopologicalSpace W] [AddCommGroup W] [Module ℝ W]
    [IsTopologicalAddGroup W] [ContinuousSMul ℝ W]
    {X : Set U} {Y : Set W} (hX : X.Nonempty) (kX : IsCompact X)
    (hY : Y.Nonempty) (kY : IsCompact Y)
    (hc : ContinuousOn (Function.uncurry G.cost) (X ×ˢ Y))
    (hconv : ∀ w ∈ Y, ConvexOn ℝ X (fun u => G.cost u w))
    (hconc : ∀ u ∈ X, ConcaveOn ℝ Y (G.cost u)) :
    ∃ u : X, ∃ w : Y, ∀ x : X, ∀ y : Y,
      G.cost u y ≤ G.cost u w ∧ G.cost u w ≤ G.cost x w := by
  obtain ⟨u, hu, w, hw, h⟩ := G.exists_isSaddlePointOn hX kX hY kY
    (fun w hw => hc.comp (Continuous.prodMk_left w).continuousOn fun _ hx => ⟨hx, hw⟩)
    (fun u hu => hc.comp (Continuous.prodMk_right u).continuousOn fun _ hy => ⟨hu, hy⟩)
    hconv hconc
  exact ⟨⟨u, hu⟩, ⟨w, hw⟩, fun x y => ⟨h u hu y y.2, h x x.2 w hw⟩⟩

variable [Finite U] [Finite W]

example (p : MixedStrategy U) : Continuous (G.expectedCost p) :=
  G.continuous_expectedCost.uncurry_left p

example {p : MixedStrategy U} {q : MixedStrategy W} (h : G.mixedExtension.IsSaddlePoint p q) :
    G.expectedCost p q = ⨅ x, ⨆ y, G.expectedCost x y :=
  (G.mixed_values_eq h).2.symm

variable [Nonempty U] [Nonempty W]

example : ∃ p q, ∀ p' q',
    G.expectedCost p q' ≤ G.expectedCost p q ∧ G.expectedCost p q ≤ G.expectedCost p' q := by
  obtain ⟨p, q, h⟩ := G.exists_mixed_saddlePoint
  exact ⟨p, q, fun p' q' => ⟨h p q', h p' q⟩⟩

example : (⨆ q, ⨅ p, G.mixedExtension.cost p q) = ⨅ p, ⨆ q, G.mixedExtension.cost p q :=
  G.mixed_minimax

end Minimax

section Quadratic

open Matrix ZeroSumGame

example {m p : Type*} [Fintype m] [Fintype p] [DecidableEq m] [DecidableEq p]
    (G : QuadraticGame m p) (hR : G.rowQuad.PosDef) (hS : G.colQuad.PosDef) :
    IsUnit G.saddleMatrix ∧ G.toZeroSumGame.IsSaddlePoint G.saddleRow G.saddleCol :=
  ⟨G.isUnit_saddleMatrix hR hS, G.isSaddlePoint_saddleRow_saddleCol hR hS⟩

example {m p : Type*} [Fintype m] [Fintype p]
    (G : QuadraticGame m p) (hR : G.rowQuad.PosDef) (hS : G.colQuad.PosDef) :
    ∃! q : (m → ℝ) × (p → ℝ), G.toZeroSumGame.IsSaddlePoint q.1 q.2 :=
  G.existsUnique_isSaddlePoint hR hS

example {m p : Type*} [Fintype m] [Fintype p] [DecidableEq m] [DecidableEq p]
    (G : QuadraticGame m p) (hR : G.rowQuad.PosDef) (hS : G.colQuad.PosDef) :
    G.cost G.saddleRow G.saddleCol =
      G.const - Sum.elim G.rowLin G.colLin ⬝ᵥ G.saddleMatrix⁻¹ *ᵥ Sum.elim G.rowLin G.colLin :=
  G.cost_saddleRow_saddleCol_eq_sub_inv hR hS

example {m p : Type*} [Fintype m] [Fintype p] [DecidableEq m] [DecidableEq p]
    (G : QuadraticGame m p) (hR : G.rowQuad.PosDef) (hS : G.colQuad.PosDef) :
    G.saddleCol =
      G.schurComplement⁻¹ *ᵥ (G.colLin - G.crossᵀ *ᵥ (G.rowQuad⁻¹ *ᵥ G.rowLin)) :=
  G.saddleCol_eq_schurComplement hR hS

example {n m p : Type*} [Fintype n] [Fintype m] [Fintype p]
    [DecidableEq n] [DecidableEq m] [DecidableEq p]
    (G : StateQuadraticGame n m p) (hR : G.rowQuad.PosDef) (hS : G.colQuad.PosDef)
    (hQ : G.stateQuad.IsSymm) (x : n → ℝ) :
    (G.atState x).toZeroSumGame.IsSaddlePoint (G.rowGain *ᵥ x) (G.colGain *ᵥ x) ∧
      (G.atState x).cost (G.rowGain *ᵥ x) (G.colGain *ᵥ x) = G.valueMatrix.toQuadraticForm' x ∧
      G.valueMatrix.IsSymm :=
  ⟨G.isSaddlePoint_gains hR hS x,
    G.cost_gains_eq_toQuadraticForm' hR hS x,
    G.isSymm_valueMatrix hR.isHermitian.isSymm hS.isHermitian.isSymm hQ⟩

example {n m p : Type*} [Fintype n] [Fintype m] [Fintype p] [DecidableEq m] [DecidableEq p]
    (G : StateQuadraticGame n m p) (hR : G.rowQuad.PosDef) (hS : G.colQuad.PosDef)
    (hQ : G.stateQuad.IsSymm) (hzero : ∀ x u, 0 ≤ (G.atState x).cost u 0) :
    G.valueMatrix.PosSemidef :=
  G.posSemidef_valueMatrix_of_nonneg_zero hR hS hQ hzero

example {m p : Type*} {G₁ G₂ : QuadraticGame m p}
    (hR : G₁.rowQuad = G₂.rowQuad) (hS : G₁.colQuad = G₂.colQuad)
    (hM : G₁.cross = G₂.cross) (hr : G₁.rowLin = G₂.rowLin)
    (hs : G₁.colLin = G₂.colLin) (hc : G₁.const = G₂.const) : G₁ = G₂ := by
  ext1 <;> assumption

example {n m p : Type*} {G₁ G₂ : StateQuadraticGame n m p}
    (hR : G₁.rowQuad = G₂.rowQuad) (hS : G₁.colQuad = G₂.colQuad)
    (hM : G₁.cross = G₂.cross) (hLu : G₁.rowState = G₂.rowState)
    (hLw : G₁.colState = G₂.colState) (hQ : G₁.stateQuad = G₂.stateQuad) : G₁ = G₂ := by
  ext1 <;> assumption

end Quadratic

section MatrixValue

open MatrixGame

-- Matching pennies has the value one half.
example : IsValue (fun u w : Bool => if u = w then (1 : ℝ) else 0) (1 / 2) := by
  refine ⟨⟨fun _ => 1 / 2, fun _ => by norm_num, by norm_num, fun w => ?_⟩,
    fun _ => 1 / 2, fun _ => by norm_num, by norm_num, fun u => ?_⟩
  · cases w <;> norm_num
  · cases u <;> norm_num

end MatrixValue

section AnalyticCost

open MeasureTheory

-- For the cost `1 / (1 + (u - w) ^ 2)`, all optimal random choices use finitely many numbers.
example (μ ν : ProbabilityMeasure (Set.Icc (0 : ℝ) 1))
    (h : (ZeroSumGame.difference (fun x => (1 + x ^ 2)⁻¹) (Set.Icc 0 1)
      (Set.Icc 0 1)).measureExtension.IsSaddlePoint μ ν) :
    ∃ s : Finset (Set.Icc (0 : ℝ) 1), (μ : Measure (Set.Icc (0 : ℝ) 1)) (↑s : Set _)ᶜ = 0 :=
  ((ZeroSumGame.exists_isSaddlePoint_difference
    (fun _ _ => (analyticAt_const.add (analyticAt_id.pow 2)).inv (by dsimp; positivity))
    (fun x => inv_pos.2 (by positivity : 0 < 1 + x ^ 2))
    (Filter.tendsto_atTop_add_const_left _ _
      (Filter.tendsto_pow_atTop two_ne_zero)).inv_tendsto_atTop
    isCompact_Icc isCompact_Icc (by simp) (by simp)).2 μ ν h).2.1

end AnalyticCost

section CompletelyMixed

open MatrixGame

variable {U W : Type*} [Fintype U] [Fintype W]

-- With more columns than rows, some player has an optimal mixture that does not use all actions.
example {M : Matrix U W ℝ} {v : ℝ} (h : Fintype.card U < Fintype.card W) :
    ¬ IsCompletelyMixed M v := fun hM => h.ne hM.card_eq

-- The value of a completely mixed game is a ratio of the determinant and the sum of the cofactors.
example [DecidableEq U] {M : Matrix U U ℝ} {v : ℝ} (hM : IsCompletelyMixed M v) (hv : v ≠ 0) :
    v = M.det / ∑ u, ∑ w, M.adjugate u w := by
  have h := hM.mul_sum_adjugate
  have h₀ : ∑ u, ∑ w, M.adjugate u w ≠ 0 := fun h₀ =>
    (hM.det_ne_zero hv).1 (by rw [← h, h₀, mul_zero])
  rw [eq_div_iff h₀, h]

end CompletelyMixed

section OptimalDimension

open MatrixGame

variable {U W : Type*} [Fintype U] [Fintype W]

-- If all actions are useful and there are more columns than rows, then the column player has at
-- least two optimal mixtures.
example {M : Matrix U W ℝ} {v : ℝ} (hM : IsValue M v) (hU : usefulRows M v = Set.univ)
    (hW : usefulColumns M v = Set.univ) (h : Fintype.card U < Fintype.card W) :
    ∃ y y', IsOptimalColumn M v y ∧ IsOptimalColumn M v y' ∧ y ≠ y' := by
  by_contra! huniq
  have := hM.ncard_usefulColumns_le huniq
  rw [hU, hW, Set.ncard_univ, Set.ncard_univ, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card] at this
  omega

end OptimalDimension

section FewActions

-- For a convex cost on an interval, two random actions of the other player are enough.
example {W : Type*} [TopologicalSpace W] [CompactSpace W] [Nonempty W] {G : ZeroSumGame ℝ W ℝ}
    (hconv : ∀ w, ConvexOn ℝ (Set.Icc 0 1) fun u => G.cost u w)
    (hcont : ∀ w, Continuous fun u => G.cost u w) (hW : ∀ u, Continuous (G.cost u)) :
    ∃ (v : ℝ) (u : ℝ) (a : Fin 2 → W) (q : Fin 2 → ℝ), (∀ i, 0 ≤ q i) ∧ q 0 + q 1 = 1 ∧
      (∀ w, G.cost u w ≤ v) ∧
        ∀ u' ∈ Set.Icc (0 : ℝ) 1, v ≤ q 0 * G.cost u' (a 0) + q 1 * G.cost u' (a 1) := by
  have h := G.exists_optimal_mixture isCompact_Icc ⟨0, by simp⟩ hconv
    (fun w => (hcont w).continuousOn) fun u _ => hW u
  rw [Module.finrank_self] at h
  obtain ⟨v, u, a, q, -, hq, hq₁, hle, hopt, -⟩ := h
  exact ⟨v, u, a, q, hq, by simpa [Fin.sum_univ_two] using hq₁, hle,
    fun u' hu' => by simpa [Fin.sum_univ_two] using hopt u' hu'⟩

end FewActions

section Separable

-- A polynomial of degree 2 in `u`: three actions are enough for each player.
example (f₀ f₁ f₂ : Set.Icc (0 : ℝ) 1 → ℝ) (h₀ : Continuous f₀) (h₁ : Continuous f₁)
    (h₂ : Continuous f₂) :
    let G : ZeroSumGame (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 1) ℝ :=
      ⟨fun u w => f₀ w + f₁ w * u + f₂ w * (u : ℝ) ^ 2⟩
    ∃ (v : ℝ) (b : Fin 3 → Set.Icc (0 : ℝ) 1) (p : Fin 3 → ℝ) (a : Fin 3 → Set.Icc (0 : ℝ) 1)
      (q : Fin 3 → ℝ), ((∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1) ∧ ((∀ i, 0 ≤ q i) ∧ ∑ i, q i = 1) ∧
        (∀ w, ∑ i, p i * G.cost (b i) w ≤ v) ∧ ∀ u, v ≤ ∑ i, q i * G.cost u (a i) := by
  intro G
  have h := G.exists_optimal_mixtures (E := ℝ × ℝ) (φ := fun u => ((u : ℝ), (u : ℝ) ^ 2))
    (by fun_prop)
    (fun w => (f₁ w • LinearMap.fst ℝ ℝ ℝ + f₂ w • LinearMap.snd ℝ ℝ ℝ).toAffineMap +
      AffineMap.const ℝ _ (f₀ w))
    (fun u w => by
      change f₀ w + f₁ w * u + f₂ w * (u : ℝ) ^ 2 = f₁ w * u + f₂ w * (u : ℝ) ^ 2 + f₀ w
      ring)
    (fun u => by
      change Continuous fun w => f₀ w + f₁ w * u + f₂ w * (u : ℝ) ^ 2
      fun_prop)
  rwa [Module.finrank_prod, Module.finrank_self] at h

-- If the actions form an interval, then one action is enough for the cost `u * w`.
example : ∃ (v : ℝ) (u w : Set.Icc (-1 : ℝ) 1),
    (∀ w' : Set.Icc (-1 : ℝ) 1, (u : ℝ) * w' ≤ v) ∧
      ∀ u' : Set.Icc (-1 : ℝ) 1, v ≤ (u' : ℝ) * w := by
  let G : ZeroSumGame (Set.Icc (-1 : ℝ) 1) (Set.Icc (-1 : ℝ) 1) ℝ := ⟨fun u w => u * w⟩
  have : Fact ((-1 : ℝ) ≤ 1) := ⟨by norm_num⟩
  have : ConnectedSpace (Set.Icc (-1 : ℝ) 1) :=
    isConnected_iff_connectedSpace.1 (isConnected_Icc (by norm_num))
  obtain ⟨v, b, p, a, q, ⟨-, hp⟩, ⟨-, hq⟩, h₁, h₂⟩ := G.exists_optimal_mixtures_of_connected
    (n := 1) one_pos (f := fun u _ => u) (g := fun w _ => w) (by fun_prop) (by fun_prop)
    (fun u w => by simp [G])
  simp only [Fin.sum_univ_one] at hp hq h₁ h₂
  exact ⟨v, b 0, a 0, by simpa [hp, G] using h₁, by simpa [hq, G] using h₂⟩

-- For other compact sets, one more action can be necessary. Here the cost `u * w` depends on one number, but one action is not
-- enough.
example : ∀ u ∈ ({-1, 1} : Set ℝ), ∃ w ∈ ({-1, 1} : Set ℝ), 0 < u * w := by
  rintro u (rfl | rfl)
  · exact ⟨-1, by simp, by norm_num⟩
  · exact ⟨1, by simp, by norm_num⟩

end Separable

section MeasureExtension

open MeasureTheory

variable {U : Type u} {W : Type v} [MeasurableSpace U] [MeasurableSpace W]

-- If each action has the same average cost, then the measures are a saddle point.
example {G : ZeroSumGame U W ℝ} (hG : Measurable (Function.uncurry G.cost))
    (hC : ∀ u w, |G.cost u w| ≤ 1) {μ : ProbabilityMeasure U} {ν : ProbabilityMeasure W}
    (hμ : ∀ w, ∫ u, G.cost u w ∂(μ : Measure U) = 0)
    (hν : ∀ u, ∫ w, G.cost u w ∂(ν : Measure W) = 0) :
    G.measureExtension.IsSaddlePoint μ ν :=
  ((ZeroSumGame.isSaddlePoint_measureExtension_iff hG hC).2
    ⟨fun w => (hμ w).le, fun u => (hν u).ge⟩).1

end MeasureExtension

section SemiInfinite

-- The minimizer can come close to the value, but needs a closed set of costs to reach it.
example : ∃ (v : ℝ) (p : MixedStrategy Unit),
    (∀ q, v ≤ (⟨fun n _ => 1 / ((n : ℝ) + 1)⟩ : ZeroSumGame ℕ Unit ℝ).expectedCost q p) ∧
      ∀ ε > 0, ∃ q, ∀ p',
        (⟨fun n _ => 1 / ((n : ℝ) + 1)⟩ : ZeroSumGame ℕ Unit ℝ).expectedCost q p' ≤ v + ε :=
  ZeroSumGame.exists_value_of_bddBelow (i₀ := ()) ⟨0, by
    rintro _ ⟨n, rfl⟩
    positivity⟩

-- With finitely many actions of both players, the minimizer needs at most as many as the maximizer.
example {Y I : Type*} [Finite Y] [Nonempty Y] [Fintype I] [Nonempty I]
    (G : ZeroSumGame Y I ℝ) : ∃ q p, G.mixedExtension.IsSaddlePoint q p ∧
      q.weights.support.card ≤ Fintype.card I :=
  ZeroSumGame.exists_isSaddlePoint_card_support_le (fun _ => (Set.finite_range _).bddBelow)
    ((Set.finite_range _).isCompact_convexHull ℝ).isClosed

end SemiInfinite

section Timeliness

open Timeliness

-- Any other random inspection time has at least the same cost against the best violation.
example (μ : MeasureTheory.ProbabilityMeasure unitInterval) :
    Real.exp (-1) ≤ hiddenGame.measureExtension.cost μ violation :=
  isSaddlePoint_hiddenGame.2.symm.trans_le (isSaddlePoint_hiddenGame.1 μ violation)

-- With four visible inspections, the violation is found after a quarter of the time.
example (q : MixedStrategy (Fin 4)) : (visibleGame 4).cost (equalDistances 4) q ≤ 1 / 4 :=
  (isSaddlePoint_visibleGame.1 _ q).trans_eq (by exact_mod_cast isSaddlePoint_visibleGame.2)

end Timeliness
