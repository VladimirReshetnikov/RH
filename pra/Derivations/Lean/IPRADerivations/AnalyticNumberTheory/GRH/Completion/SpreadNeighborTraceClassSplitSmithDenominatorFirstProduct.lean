import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithDenominatorRow

/-! The first row of the inverse split frame is primitive over the integers. -/

set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Denominator

open_ipra exports
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open GaussianRationalHorner (qmul qadd qzero canonical ofGaussian subst_qmul subst_qadd)
open GaussianRationalMetric (qsub subst_qsub)
open GaussianRationalSyntheticDivision (qone qmul_congr qadd_congr qsub_congr)
open GaussianRationalNaturalScale (naturalPoint natural_point_mul natural_point_add natural_point_one subst_naturalPoint)
open ComplexLogarithmRemainder (oneCode)
open SpreadCodedKroneckerDeterminant
open SpreadMatrixTrace (same row read chain flip pre post assoc subst_same)
open SpreadCodedMatrixAlgebra
open SpreadCodedAdaptedNeighbor (integerCells_rightMap)
open SpreadNeighborSplitChart
open SpreadNeighborSplitWeak (width)
open SpreadCodedLatticeGeometry (diagSplit subst_diagSplit splitDiagVal splitDiagVal_lt splitDiagVal_mid
  splitDiagVal_tail subst_splitDiagVal rightMap_diagSplit_right_at)
open SpreadCodedTowerHenselSeed (qmul_naturalPoint_ofGaussian_oneCode)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {A B D N X Y U V L R K H J i j a b c p k q l u x y w : PTm n}




open GaussianRationalNaturalScale (natural_point_zero)

theorem first_product (D X H K : PTm n) (hX : Γ ⊢[PRAAx] canonicalCells X two two)
    (hk : Γ ⊢[PRAAx] le k u) (ha : Γ ⊢[PRAAx] lt a two)
    (hi : Γ ⊢[PRAAx] lt i u) (hj : Γ ⊢[PRAAx] lt j u) :
    let m := two*u
    Γ ⊢[PRAAx] cell (rightMap (unchart X H K u k) (doubled D u) m m m)
        (place u k zero i) (u*a+j) ≐
      qmul (cell X zero a) (cell (rightMap H D u u u) i j) := by
  have z : Γ ⊢[PRAAx] lt zero two := lo
  have h := first_row (kron X H two two u u) (kron X K two two u u) hk hi
  have g : Γ ⊢[PRAAx] matchesCol (doubled D u) (doubled D u) (u*a+j) (u*a+j) (two*u) := by
    unfold matchesCol
    ipra_enter [_ht]
    exact .eqRefl _
  have v := select_product (first_place hk hi).andE₁ (flat_lt ha hj) (flat_lt z hi) (flat_lt ha hj) h g
  have t := tensor_product (kron_isKron (Γ := Γ) X H two two u u)
    (kron_isKron (matId two) D two two u u)
  exact v.eqTrans ((isKron_read t z hi ha hj).eqTrans
    (qmul_congr (read (rightMap_id_right _ _ _ hX) z ha) (.eqRefl _)))

theorem primitive_back (x w : PTm n) (h : Γ ⊢[PRAAx] canonical A)
    (a : Γ ⊢[PRAAx] isIntCell (qmul (cell (SpreadNeighborSplitChart.back x w) zero zero) A))
    (b : Γ ⊢[PRAAx] isIntCell (qmul (cell (SpreadNeighborSplitChart.back x w) zero one) A)) :
    Γ ⊢[PRAAx] isIntCell A := by
  have z : Γ ⊢[PRAAx] lt zero two := lo
  have t : Γ ⊢[PRAAx] lt one two := hi
  have r : Γ ⊢[PRAAx] cell (SpreadNeighborSplitChart.back x w) zero zero ≐ qsub qzero (naturalPoint w) :=
    (matSub_at _ _ _ _ _ _ z z).eqTrans (qsub_congr ((four00 _ _ _ _).eqTrans natural_point_zero)
      (four00 _ _ _ _))
  have e : Γ ⊢[PRAAx] naturalPoint (x*w+one) ≐ qadd (qmul (naturalPoint x) (naturalPoint w)) qone :=
    (natural_point_add _ _).eqSymm.eqTrans (qadd_congr (natural_point_mul _ _).eqSymm natural_point_one)
  have s : Γ ⊢[PRAAx] cell (SpreadNeighborSplitChart.back x w) zero one ≐
      qsub (qadd (qmul (naturalPoint x) (naturalPoint w)) qone) qzero :=
    (matSub_at _ _ _ _ _ _ z t).eqTrans (qsub_congr ((four01 _ _ _ _).eqTrans e)
      ((four01 _ _ _ _).eqTrans natural_point_zero))
  refine isIntCell_congr ?_ (isIntCell_qadd b (isIntCell_qmul (isIntCell_natural x) a))
  refine (qadd_congr (qmul_congr s (.eqRefl _))
    (qmul_congr (.eqRefl _) (qmul_congr r (.eqRefl _)))).eqTrans ?_
  ipra_gauss_eq with [h]

#print axioms first_product
#print axioms primitive_back

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Denominator
