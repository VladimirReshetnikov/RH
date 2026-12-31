import IPRADerivations.Analysis.LinearAlgebra.Gram.SpreadMatrixEquality
import IPRADerivations.Analysis.LinearAlgebra.Gram.SpreadProjectorImage

/-! The column projection Q of A has a computed expression A T. It fixes each product A B on the left. Both identities use rectangular maps before passing to traces. -/

set_option autoImplicit false
set_option maxHeartbeats 210000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborTraceReduction

open_ipra
open LeanProofs.IPRA.Analysis

open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalRightMapRank (rightMap subst_rightMap right_map_cell)
open GaussianRationalRightMapComposition (dot_column columnVector)
open GaussianRationalRightMapRank (right_map_dot)
open GaussianRationalRowElimination (subst_shape)
open GaussianRationalRankNullityCriterion (rank)
open GaussianRationalFullRowInverse (inverse)
open GaussianRationalPivotRowBasis (pivotRows)
open SpreadProjectorSize (onto subst_onto)
open SpreadProjectorImage (fixed_image)
open SpreadMatrixTrace (same subst_same assoc flip chain)

variable {n : ℕ} {Γ : List (Fm PTm n)} {i j A M N K : PTm n}

def solver (A M N : PTm n) :=
  let r := rank A M N
  let F := SpreadPivotCoordinates.frame A M N
  rightMap (inverse (pivotRows A M N) r N) (SpreadOrthogonalProjector.dual F M r) N r M

theorem presented (A M N : PTm n) :
    Γ ⊢[PRAAx] same (onto A M N) (rightMap A (solver A M N) M N M) M M :=
  assoc A _ _ M N (rank A M N) M

theorem preserved (B : PTm n) (hA : Γ ⊢[PRAAx] GaussianRationalRowElimination.shape A M N)
    (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j K) :
    Γ ⊢[PRAAx] cell (rightMap (rightMap (onto A M N) A M M N) B M N K) i j ≐
      cell (rightMap A B M N K) i j := by
  let y := columnVector B N j
  refine (right_map_cell _ _ _ _ _ _ _ hi hj).eqTrans
    ((dot_column _ _ _ _ _).eqSymm.eqTrans ((right_map_dot _ _ _ _ _ y _ hi).eqTrans ?_))
  exact (fixed_image A M N y i hA hi).eqTrans
    ((dot_column _ _ _ _ _).eqTrans (right_map_cell _ _ _ _ _ _ _ hi hj).eqSymm)

theorem preserves (B K : PTm n) (hA : Γ ⊢[PRAAx] GaussianRationalRowElimination.shape A M N) :
    Γ ⊢[PRAAx] same (rightMap (onto A M N) (rightMap A B M N K) M M K)
      (rightMap A B M N K) M K := by
  refine chain (flip (assoc _ _ _ _ _ _ _)) ?_
  ipra_enter [hi,hj] with [hA] using [subst_cell,subst_shape,subst_rightMap,subst_onto]
  exact preserved _ hA hi hj

#print axioms preserved
#print axioms presented
#print axioms preserves

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborTraceReduction
