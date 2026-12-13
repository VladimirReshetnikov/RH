import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithBoxes

/-! Scaling a pair of CM coefficients commutes with both realification
and passage to the trace form. Apply this to the cleared transport. -/

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith

open_ipra exports
open LeanProofs.IPRA.Analysis
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalNaturalScale (naturalPoint natural_point_mul subst_naturalPoint)
open GaussianRationalHorner (qmul)
open GaussianRationalSyntheticDivision (qmul_congr qsub_congr)
open SpreadCodedMatrixAlgebra
open SpreadMatrixTrace (same chain flip pre post assoc read subst_same)
open SpreadNeighborSplitChart (halfRank progression)
open SpreadNeighborSplitWeak (width modulus)
open SpreadNeighborTraceForm (pull compose)
open SpreadCodedKroneckerDeterminant (integerCells integerRow integerCells_at isIntCell_congr
  subst_integerCells subst_isIntCell isIntCell_natural isIntCell_qmul isIntCell_qone)
open SpreadCodedTowerHenselSeed (towerLatticeInv point_naturalPoint qmul_naturalPoint_ofGaussian_oneCode)
open SpreadCodedCyclotomicGramInverse (towerLattice)
open SpreadCodedHermitianNewton (pull_congr)
open SpreadCodedAdaptedNeighbor (integerCells_rightMap)
open SpreadOrthogonalProjector (adjoint)
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open RationalSupMetric (numeratorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)} {N X Y Z A B E F G H c p k q j i : PTm n}
open SpreadCodedTraceFamily (omegaMat omegaMat_canonical codedRealify matZero matZero_canonical
  matZero_at codedTraceForm codedTraceForm_inj codedTraceForm_pull matScale_kron_right
  tower_lattice_eq_codedTraceForm tower_commute_of_two_forms codedRealify_of_commute_omegaMat
  okPull0 okPull1 okPull0_canonical okPull1_canonical unrealify0 unrealify1
  unrealify0_integer unrealify1_integer)
open SpreadNeighborSplitChart (residual)

theorem real_scale (c A B W : PTm n) :
    let N := two * W
    Γ ⊢[PRAAx] same (matScale c (codedRealify A B W) N N)
      (codedRealify (matScale c A W W) (matScale c B W W) W) N N :=
  chain (matScale_add _ _ _ _ _) (matAdd_congr (matScale_kron_right _ _ _ _ _)
    (matScale_kron_right _ _ _ _ _))

theorem trace_scale (c A B W : PTm n) :
    let N := two * W
    Γ ⊢[PRAAx] same (matScale c (codedTraceForm A B W) N N)
      (codedTraceForm (matScale c A W W) (matScale c B W W) W) N N :=
  chain (flip (rightMap_scale_right _ _ _ _ _ _)) (pre _ _ (real_scale _ _ _ _))

theorem zero_scale (c W : PTm n) :
    Γ ⊢[PRAAx] same (matScale c (matZero W W) W W) (matZero W W) W W := by
  unfold same SpreadMatrixTrace.row
  ipra_enter [hi,hj] using [subst_matScale,SpreadCodedTraceFamily.subst_matZero,subst_cell]
  exact (matScale_at _ _ _ _ _ _ hi hj).eqTrans
    ((qmul_congr (.eqRefl _) (matZero_at _ _ _ _ hi hj)).eqTrans
      ((GaussianRationalSyntheticDivision.qmul_zero_right _).eqTrans (matZero_at _ _ _ _ hi hj).eqSymm))

theorem cleared_real (s e c : PTm n)
    (can : Γ ⊢[PRAAx] canonicalCells X (width s e) (width s e))
    (h : Γ ⊢[PRAAx] same (pull (towerLattice s e) X (width s e)) (towerLattice s e)
      (width s e) (width s e))
    (u : Γ ⊢[PRAAx] same (pull (basePartner s e) X (width s e)) (basePartner s e)
      (width s e) (width s e)) :
    let W := halfRank s e
    let N := width s e
    let Y := clearMap X c N
    Γ ⊢[PRAAx] same Y (codedRealify (unrealify0 Y W) (unrealify1 Y W) W) N N := by
  intro W N Y
  have a := tower_commute_of_two_forms s e (towerLattice s e) X (omegaMat W) can
    (omegaMat_canonical _) h u
  exact codedRealify_of_commute_omegaMat (matScale_canonical _ _ _ _)
    (chain (rightMap_scale_left _ _ _ _ _ _)
      (chain (matScale_congr (.eqRefl _) a) (flip (rightMap_scale_right _ _ _ _ _ _))))

#print axioms real_scale
#print axioms trace_scale
#print axioms zero_scale
#print axioms cleared_real

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith
