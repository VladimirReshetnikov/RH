import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBasisAction
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalHilbertSchmidtVector
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixExpressions
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSquaredDefect
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalUnitaryScale

/-! # Hilbert–Schmidt distance in a positive metric

The squared distance between two isometries is at most four times
the dimension. Vanishing squared distance implies matrix equality,
including for rectangular maps with different positive metrics. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 20000

namespace LeanProofs.IPRA.Analysis.RationalMetricTraceInequalities

open_ipra
open GaussianRationalSyntheticBounds (natCode natCode_add natCode_multiply natCode_congr)
open RationalAlgebra (add_congr multiply_congr)
open RationalArgmin (rationalLE rationalLE_congr subst_rationalLE antisymm reflexive transitive)
open RationalBlockTriangular (zeroMat subst_zeroMat matMul_zero_left)
open RationalDivision (multiply_zero_left)
open RationalGaussianEmbedding (scalarZero subst_scalarZero)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub matEq_of_matSub_zero)
open RationalOrderLaws (rationalLE_mul_nonneg)
open RationalOrthogonalBasis (quadForm_zero_iff_vecZero vecZero_matEq)
open RationalPositiveDefiniteInverse (quadForm_nonneg)
open RationalStarAlgebraTraceForm (subst_stdCol)
open RationalSymmetricFactorization (symmetric positivePivots subst_symmetric subst_positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)} {G H U V A m s : PTm n}

theorem hsNormSq_sub_unitaries
    (sg : Γ ⊢[PRAAx] symmetric G m) (pg : Γ ⊢[PRAAx] positivePivots G m)
    (u : Γ ⊢[PRAAx] isMetricIsometry G U m) (v : Γ ⊢[PRAAx] isMetricIsometry G V m) :
    Γ ⊢[PRAAx] rationalLE (hsNormSq G G (matSub U V m m) m m) (natCode (num 4*m)) := by
  have neg : Γ ⊢[PRAAx] isMetricIsometry G (matSub (matSub U V m m) U m m) m := by
    unfold isMetricIsometry at v ⊢
    refine matEq_trans ?_ v
    ipra_mat_expr
  refine rationalLE_congr (.eqRefl _) ?_ (hsNormSq_via_defect U (matSub U V m m) sg pg sg pg)
  refine (multiply_congr (.eqRefl _) ((add_congr (hsNormSq_unitary sg pg u)
    (hsNormSq_unitary sg pg neg)).eqTrans (natCode_add m m))).eqTrans ?_
  exact (natCode_multiply two (m+m)).eqTrans (natCode_congr (by ipra_ring))

theorem zero_of_metric_hsNormSq
    (sg : Γ ⊢[PRAAx] symmetric G m) (pg : Γ ⊢[PRAAx] positivePivots G m)
    (sh : Γ ⊢[PRAAx] symmetric H s) (ph : Γ ⊢[PRAAx] positivePivots H s)
    (h : Γ ⊢[PRAAx] rationalLE (hsNormSq G H A m s) scalarZero) :
    Γ ⊢[PRAAx] matEq A (zeroMat m s) m s := by
  apply matEq_of_action
  unfold sameAction
  ipra_enter [_hi] with [sg,pg,sh,ph,h] using [subst_symmetric,subst_positivePivots,
    subst_rationalLE,subst_hsNormSq,subst_scalarZero,subst_zeroMat,subst_matEq,subst_matMul,subst_stdCol]
  refine matEq_trans ?_ (matEq_symm (matMul_zero_left _ _ _ _))
  apply vecZero_matEq
  refine (quadForm_zero_iff_vecZero _ _ _ sg pg).iffMp (antisymm ?_ (quadForm_nonneg _ _ _ sg pg))
  refine transitive (quadForm_le_hsNormSq _ _ _ _ _ _ sg pg sh ph) ?_
  exact rationalLE_congr (.eqRefl _) (multiply_zero_left _)
    (rationalLE_mul_nonneg (hsNormSq_nonneg _ _ _ _ _ sg pg sh ph)
      (quadForm_nonneg _ _ _ sh ph) h (reflexive _))

theorem matEq_of_metric_distance
    (sg : Γ ⊢[PRAAx] symmetric G m) (pg : Γ ⊢[PRAAx] positivePivots G m)
    (sh : Γ ⊢[PRAAx] symmetric H s) (ph : Γ ⊢[PRAAx] positivePivots H s)
    (h : Γ ⊢[PRAAx] rationalLE (hsNormSq G H (matSub U V m s) m s) scalarZero) :
    Γ ⊢[PRAAx] matEq U V m s :=
  matEq_of_matSub_zero (zero_of_metric_hsNormSq sg pg sh ph h)

#print axioms hsNormSq_sub_unitaries
#print axioms zero_of_metric_hsNormSq
#print axioms matEq_of_metric_distance

end LeanProofs.IPRA.Analysis.RationalMetricTraceInequalities
