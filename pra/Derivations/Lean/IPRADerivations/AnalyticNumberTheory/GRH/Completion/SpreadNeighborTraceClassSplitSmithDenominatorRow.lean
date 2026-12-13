import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithDenominatorFirst

/-! Strip the inverse split diagonal on the first packet. -/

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




open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianReciprocalHorner (qmul_one_right)
open SpreadCodedLatticeGeometry (rightMap_diagSplit_left_at)

theorem undo_left (hp : Γ ⊢[PRAAx] le one p) (x : Γ ⊢[PRAAx] canonical X)
    (d : Γ ⊢[PRAAx] lt i k ⋎ le (k+k) i)
    (h : Γ ⊢[PRAAx] isIntCell (qmul (splitDiagVal (ofGaussian oneCode p) (naturalPoint p) qone k i) X)) :
    Γ ⊢[PRAAx] isIntCell X := by
  ipra_cases d as [a,b] with [hp,x,h]
  · exact undo_reciprocal hp x (isIntCell_congr
      ((qmul_congr (splitDiagVal_lt _ _ _ _ _ a) (.eqRefl _)).eqTrans (qmul_commutative _ _)) h)
  · exact isIntCell_congr ((qmul_congr (splitDiagVal_tail _ _ _ _ _ b) (.eqRefl _)).eqTrans
      ((qmul_commutative _ _).eqTrans (qmul_one_right _ x))) h

theorem left_at (hp : Γ ⊢[PRAAx] le one p) (hk : Γ ⊢[PRAAx] le k u)
    (hi : Γ ⊢[PRAAx] lt i u) (hj : Γ ⊢[PRAAx] lt j (two*u))
    (h : Γ ⊢[PRAAx] integerCells (rightMap (inward p k (two*u)) (rightMap J X (two*u) (two*u) (two*u))
      (two*u) (two*u) (two*u)) (two*u)) :
    Γ ⊢[PRAAx] isIntCell (cell (rightMap J X (two*u) (two*u) (two*u)) (place u k zero i) j) := by
  have t := first_place hk hi
  exact undo_left hp (canonical_at (rightMap_canonical _ _ _ _ _) t.andE₁ hj) t.andE₂.andE₁
    (isIntCell_congr (rightMap_diagSplit_left_at _ _ _ _ _ _ _ _ t.andE₁ hj)
      (integerCells_at h t.andE₁ hj))

theorem left_real_at (hp : Γ ⊢[PRAAx] le one p) (hk : Γ ⊢[PRAAx] le k u)
    (hi : Γ ⊢[PRAAx] lt i u) (hj : Γ ⊢[PRAAx] lt j (two*u))
    (a : Γ ⊢[PRAAx] integerCells J (two*u)) (b : Γ ⊢[PRAAx] integerCells B (two*u))
    (f : Γ ⊢[PRAAx] same X (matAdd A B (two*u) (two*u)) (two*u) (two*u))
    (h : Γ ⊢[PRAAx] integerCells (rightMap (inward p k (two*u)) (rightMap J X (two*u) (two*u) (two*u))
      (two*u) (two*u) (two*u)) (two*u)) :
    Γ ⊢[PRAAx] isIntCell (cell (rightMap J A (two*u) (two*u) (two*u)) (place u k zero i) j) := by
  have t := (first_place hk hi).andE₁
  have d := chain (pre J (two*u) f) (rightMap_add_right _ _ _ _ _ _)
  exact remove_add (canonical_at (rightMap_canonical _ _ _ _ _) t hj)
    (integerCells_at (integerCells_rightMap a b) t hj)
    (isIntCell_congr ((read d t hj).eqTrans (matAdd_at _ _ _ _ _ _ t hj)) (left_at hp hk hi hj h))

#print axioms undo_left
#print axioms left_at
#print axioms left_real_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Denominator
