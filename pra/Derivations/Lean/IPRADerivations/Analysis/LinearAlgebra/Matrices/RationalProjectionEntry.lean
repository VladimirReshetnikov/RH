import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalColumnSquareBound
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCoordinateProjection
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCyclicColumns
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalIdentityMetric
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPositiveDefiniteEquivalence

/-! # Entry bounds for a rational symmetric idempotent

Project a standard coordinate vector. Its squared norm starts at one
and can only decrease. Each entry of the resulting column therefore
has absolute value at most one. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 21000

namespace LeanProofs.IPRA.Analysis.RationalMetricTraceInequalities

open_ipra
open GaussianEuclideanDistanceName (subst_fraction)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalMetric (bounded)
open GaussianRationalReciprocal (bound_congr)
open RationalArgmin (rationalEq rationalLE_congr subst_rationalLE)
open RationalBlockAlgebraLiftExchange (ratInv_identityMat)
open RationalCoordinateProjection (orthogonal_of_symmetric)
open RationalCyclicAction (standard_column)
open RationalDivision (rationalEq_of_eq rationalEq_trans)
open RationalGaussianEmbedding (embed embed_congr scalarOne)
open RationalIdentityMetric (sym pivots)
open RationalIndependentColumns (idempotent)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram matTrace_congr_matEq)
open RationalOrderLaws (rationalLE_of_rationalEq_right)
open RationalOrthogonalBasis (colVec colVec_at colVec_identityMat_eq_stdBasisVec matTrace_one)
open RationalPositiveDefiniteEquivalence (quadForm_stdBasisVec)
open RationalPositiveDefiniteInverse (quadForm quadForm_congr_vec)
open RationalSymmetricFactorization (symmetric)

variable {n : ℕ} {Γ : List (Fm PTm n)} {P m i j : PTm n}

theorem hsNormSq_column (G V m : PTm n) :
    Γ ⊢[PRAAx] rationalEq (hsNormSq G (identityMat one) V m one) (quadForm G V m) := by
  let A := metricGram G V m one
  have h := matEq_trans (matMul_congr_left A one one one (ratInv_identityMat (Γ := Γ) one))
    (matMul_id_left A one one)
  exact rationalEq_trans (rationalEq_of_eq ((hsNormSq_eq_metricGram G (identityMat one) V m one).eqTrans
    (matTrace_congr_matEq h))) (matTrace_one A)

theorem axis_energy (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] rationalEq
      (hsNormSq (identityMat m) (identityMat one) (colVec (identityMat m) m j) m one)
      scalarOne := by
  let I := identityMat m
  exact ipra_chain rationalEq_trans [hsNormSq_column I (colVec I m j) m,
    quadForm_congr_vec (H := I) (colVec_identityMat_eq_stdBasisVec m j hj),
    quadForm_stdBasisVec I m j hj,rationalEq_of_eq (identityMat_diag m j j hj hj (.eqRefl _))]

theorem projector_column (pr : Γ ⊢[PRAAx] orthProjector (identityMat m) P m)
    (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] energyBound (colVec P m j) m one one := by
  let I := identityMat m
  have h := hsNormSq_left_projector_le I (identityMat one) P (colVec I m j) m one
    (sym m) (pivots m) (sym one) (pivots one) pr
  unfold energyBound
  ipra_rw [one_mul one] using [subst_rationalLE,subst_fraction]
  exact rationalLE_of_rationalEq_right (axis_energy hj)
    (rationalLE_congr (hsNormSq_congr_matEq (standard_column P m m j hj)) (.eqRefl _) h)

theorem projector_entry (hp : Γ ⊢[PRAAx] idempotent P m) (hs : Γ ⊢[PRAAx] symmetric P m)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] bounded (embed (cell P i j)) one one := by
  have e := projector_column (orthogonal_of_symmetric hp hs) hj
  exact bound_congr (embed_congr (colVec_at P m j i hi)) (.eqRefl _) (.eqRefl _)
    (energyBound.entry (le_refl one) e hi)

#print axioms hsNormSq_column
#print axioms axis_energy
#print axioms projector_column
#print axioms projector_entry

end LeanProofs.IPRA.Analysis.RationalMetricTraceInequalities
