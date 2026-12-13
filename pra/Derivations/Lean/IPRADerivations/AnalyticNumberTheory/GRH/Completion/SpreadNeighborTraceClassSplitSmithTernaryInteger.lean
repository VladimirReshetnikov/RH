import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithTernaryDifference

/-! Cancel the common denominator 3t+1 of a matrix quotient D
using D = (3t+1)D − t(3D), entry by entry. -/

set_option autoImplicit false
set_option maxHeartbeats 360000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Ternary

open_ipra exports
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_congr zabs_scale zabs_tri zabs_neg subst_zabs)
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm)
open RationalSupMetric (numeratorOf subst_numeratorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)}


open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open GaussianRationalHorner (qmul qadd subst_qmul subst_qadd)
open GaussianRationalMetric (qsub subst_qsub)
open GaussianRationalSyntheticDivision (qmul_congr qadd_congr qsub_congr)
open SpreadCodedKroneckerDeterminant (isIntCell isIntCell_congr integerCells integerRow integerCells_at
  subst_integerCells subst_integerRow subst_isIntCell isIntCell_signed eq_signed_of_isIntCell)
open SpreadMatrixTrace (same row read chain flip pre post assoc subst_same)
open SpreadCodedMatrixAlgebra
open SourceCoefficientReductionSignedScalar (signed signed_add signed_mul signed_neg signed_congr subst_signed)
open SpreadCodedAdaptedNeighbor (integerCells_rightMap)

variable {A B D N X Y U V i j a b : PTm n}
local notation "triple" => signed (num 3) zero
open GaussianRationalNaturalScale (naturalPoint subst_naturalPoint natural_point_mul natural_point_add natural_point_one)
open GaussianRationalHorner (canonical)
open GaussianRationalSyntheticDivision (qone)
open SpreadCodedKroneckerDeterminant (isIntCell_natural isIntCell_qadd isIntCell_qnegative isIntCell_qmul)
open SpreadNeighborCoefficientCount (natural_signed)

variable {c t : PTm n}

theorem one_more (h : Γ ⊢[PRAAx] c ≐ t*num 3+one) :
    Γ ⊢[PRAAx] naturalPoint c ≐ qadd (qmul (naturalPoint t) triple) qone := by
  ipra_rw [h] using [subst_naturalPoint]
  exact (natural_point_add _ _).eqSymm.eqTrans (qadd_congr
    ((natural_point_mul _ _).eqSymm.eqTrans (qmul_congr (.eqRefl _) (natural_signed _)))
    natural_point_one)

theorem subtract_cell (h : Γ ⊢[PRAAx] c ≐ t*num 3+one) (d : Γ ⊢[PRAAx] canonical D)
    (u : Γ ⊢[PRAAx] isIntCell (qmul (naturalPoint c) D))
    (v : Γ ⊢[PRAAx] isIntCell (qmul triple D)) : Γ ⊢[PRAAx] isIntCell D := by
  have i := isIntCell_qadd u (isIntCell_qnegative (isIntCell_qmul (isIntCell_natural t) v))
  refine isIntCell_congr ?_ i
  refine (qsub_congr (qmul_congr (one_more h) (.eqRefl _)) (.eqRefl _)).eqTrans ?_
  ipra_gauss_eq with [d]

theorem integral_third (h : Γ ⊢[PRAAx] c ≐ t*num 3+one)
    (d : Γ ⊢[PRAAx] canonicalCells D N N) (u : Γ ⊢[PRAAx] integerCells (clearMap D c N) N)
    (a : Γ ⊢[PRAAx] integerCells A N) (b : Γ ⊢[PRAAx] integerCells B N)
    (f : Γ ⊢[PRAAx] diff N D A B) : Γ ⊢[PRAAx] integerCells D N := by
  unfold integerCells integerRow
  ipra_enter [hi,hj] with [h,d,u,a,b,f] using [subst_canonicalCells,subst_diff,subst_cell,
    subst_integerCells,subst_isIntCell,subst_clearMap]
  refine subtract_cell h (canonical_at d hi hj) (isIntCell_congr (matScale_at _ _ _ _ _ _ hi hj)
    (integerCells_at u hi hj)) ?_
  have y := (matSub_at _ _ _ _ _ _ hi hj).eqSymm.eqTrans ((read f hi hj).eqTrans
    (matScale_at _ _ _ _ _ _ hi hj))
  exact isIntCell_congr y (isIntCell_qadd (integerCells_at a hi hj) (isIntCell_qnegative (integerCells_at b hi hj)))

#print axioms one_more
#print axioms subtract_cell
#print axioms integral_third

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Ternary
