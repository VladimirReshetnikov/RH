import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalDifferenceRight
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalKernelTwist
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTracePowerForm


/-! # Removing a field scalar from both metrics of a constrained pairing

Only the second generator map, the frame transition and the second
constraint matrix have to intertwine the scalar actions. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 9600

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants

open_ipra
open GaussianRationalL1 (scalarAbs)
open GaussianRationalSyntheticBounds (natCode)
open RationalArgmin (rationalEq)
open RationalBlockAlgebraDeterminant (isRatField isRatField_comm isBlockAlgMat isBlockAlgMat_sub
  isBlockAlgMat_matMul)
open RationalBlockRank (reg_commute)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram)
open RationalMetricGraph (blockMetric_nonzero)
open RationalPositiveDefiniteInverse (ratInv)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalStarAlgebraTraceForm (blockMetric inRegAlg)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {E a h k u v W Δ P P' H U V J J' K A B R S L T r : PTm n}

theorem kernel_scalar (field : Γ ⊢[PRAAx] isRatField E a h)
    (hw : Γ ⊢[PRAAx] inRegAlg E a h W)
    (hΔ : Γ ⊢[PRAAx] le one Δ)
    (size : Γ ⊢[PRAAx] rationalEq (scalarAbs (determinant W h)) (natCode Δ))
    (hu : Γ ⊢[PRAAx] isBlockAlgMat E a k k h U)
    (hv : Γ ⊢[PRAAx] isBlockAlgMat E a k k h V)
    (hb : Γ ⊢[PRAAx] isBlockAlgMat E a k u h B)
    (hk : Γ ⊢[PRAAx] isBlockAlgMat E a u u h K)
    (hs : Γ ⊢[PRAAx] isBlockAlgMat E a v u h S) :
    let b := k*h
    let d := u*h
    let s := v*h
    let Z := blockMetric W u h
    let D := blockMetric W v h
    (Γ ⊢[PRAAx] matEq (metricGram P U b b) H b b) →
    (Γ ⊢[PRAAx] matEq P (matMul P' (blockMetric W k h) b b b) b b) →
    (Γ ⊢[PRAAx] matEq J (matMul J' Z d d d) d d) →
    (Γ ⊢[PRAAx] differenceIdentity P H U V A B J K R S L T d b r s) →
    (Γ ⊢[PRAAx] differenceIdentity P' (metricGram P' U b b) U V A B J' K R S
      (matMul L (ratInv Z d) r d d) (matMul T (ratInv D s) d s s) d b r s) := by
  intro b d s Z D iso ps js eq
  have alg := isRatField_comm field
  have act := reg_commute alg hw (isBlockAlgMat_matMul alg.andE₁ (isBlockAlgMat_sub hu hv) hb)
  exact kernel_twist eq js (difference_right A iso ps act) (reg_commute alg hw hk)
    (matEq_symm (reg_commute alg hw hs)) (blockMetric_nonzero hΔ size) (blockMetric_nonzero hΔ size)

#print axioms kernel_scalar

end LeanProofs.IPRA.Analysis.PairedDiscriminants
