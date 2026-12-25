import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPairingRetraction
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockAlgebraDeterminant

/-! # A field criterion for rectangular transport

Suppose L J = I and K R(x) = R(Jx) J. If R(Jx) vanishes, evaluation
at the ambient unit gives Jx = 0. Otherwise L (R(Jx)⁻¹ K) is a left
inverse of R(x). This covers both K = J and K = R(Je) J. -/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 950000

namespace LeanProofs.IPRA.Analysis.RationalRegularTransport

open_ipra
open RationalBlockAlgebraDeterminant (isRatField subst_isRatField isRatField_zero_or_nonzero_regRep)
open RationalBlockTriangular (zeroMat subst_zeroMat matMul_zero_left matMul_zero_right)
open RationalMatrixAlgebra
open RationalMetricPairing (nonzero_det_of_left_inverse)
open RationalPositiveDefiniteInverse (ratInv ratInv_mul_left)
open RationalPrimeValuation (nonzero subst_nonzero)
open RationalStarAlgebraTraceForm (isCommRatAlg regRep subst_regRep algNorm subst_algNorm
  algCoords_regRep regRep_congr_matEq regRep_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e F a J K L d h x : PTm n}

def transportAt (E F J K d h x : PTm n) :=
  matEq (matMul K (regRep E d x) h d d)
    (matMul (regRep F h (matMul J x h d one)) J h h d) h d

ipra_subst transportAt [subst_matEq,subst_matMul,subst_regRep]

theorem rectangular_field_test (fld : Γ ⊢[PRAAx] isRatField F a h)
    (left : Γ ⊢[PRAAx] matEq (matMul L J d h d) (identityMat d) d d)
    (eq : Γ ⊢[PRAAx] transportAt E F J K d h x) :
    Γ ⊢[PRAAx] matEq (regRep E d x) (zeroMat d d) d d ⋎ nonzero (algNorm E d x) := by
  unfold transportAt at eq
  have read := algCoords_regRep F a h (matMul J x h d one) fld.andE₁.andE₁
  ipra_cases isRatField_zero_or_nonzero_regRep fld (matMul J x h d one) as [hz,nz]
    with [read,left,eq]
  · have z := ipra_chain matEq_trans [
      matEq_symm read, matMul_congr_left a h h one hz, matMul_zero_left h h one a]
    have hx := ipra_chain matEq_trans [
      matEq_symm (matMul_inverse_pair_left x one left),
      matMul_congr_right L d h one z, matMul_zero_right d h one L]
    exact .orI₁ (matEq_trans (regRep_congr_matEq hx) (regRep_zero E d))
  · let H := regRep F h (matMul J x h d one)
    let V := ratInv H h
    have undo := matEq_trans (matMul_replace_right V h eq)
      (matMul_inverse_pair_left J d (ratInv_mul_left H h nz))
    exact .orI₂ (nonzero_det_of_left_inverse (matMul L (matMul V K h h d) d h d)
      (regRep E d x) d (matEq_trans (matMul_replace_right L d undo) left))

theorem field_of_transport (src : Γ ⊢[PRAAx] isCommRatAlg E e d)
    (fld : Γ ⊢[PRAAx] isRatField F a h)
    (left : Γ ⊢[PRAAx] matEq (matMul L J d h d) (identityMat d) d d)
    (law : Γ ⊢[PRAAx] Fm.all (transportAt (Syn.shift E) (Syn.shift F) (Syn.shift J)
      (Syn.shift K) (Syn.shift d) (Syn.shift h) (var 0))) :
    Γ ⊢[PRAAx] isRatField E e d := by
  refine .andI src ?_
  ipra_enter [] with [fld,left] using [subst_isRatField,subst_matEq,subst_matMul,
    subst_identityMat,subst_zeroMat,subst_regRep,subst_nonzero,subst_algNorm]
  exact rectangular_field_test fld left law.allOpen

#print axioms subst_transportAt
#print axioms rectangular_field_test
#print axioms field_of_transport

end LeanProofs.IPRA.Analysis.RationalRegularTransport
