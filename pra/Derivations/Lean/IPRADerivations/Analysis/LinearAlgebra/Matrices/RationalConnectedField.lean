import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRegularImage
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalIdempotentTrace
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockAlgebraDeterminant

/-! # A positive trace algebra is a field exactly when its idempotents are trivial -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalImageProjector

open_ipra

open RationalBlockAlgebraDeterminant (isRatField subst_isRatField isRatField_zero_or_nonzero_inRegAlg)
open RationalBlockTriangular (zeroMat subst_zeroMat)
open RationalIndependentColumns (idempotent subst_idempotent)
open RationalMatrixAlgebra
open RationalPositiveDefiniteInverse (ratInv ratInv_mul_left)
open RationalPrimeValuation (nonzero subst_nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalStarAlgebraTraceForm (isStarAlg subst_isStarAlg basisTraceGram subst_basisTraceGram
  basisTraceGram_symmetric regRep subst_regRep inRegAlg subst_inRegAlg algNorm subst_algNorm)
open RationalSymmetricFactorization (positivePivots subst_positivePivots symmetric_positive_nonzero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E u C h P : PTm n}

def trivialIdempotent (P h : PTm n) :=
  matEq P (zeroMat h h) h h ⋎ matEq P (identityMat h) h h

ipra_subst trivialIdempotent [subst_matEq,subst_zeroMat,subst_identityMat]

def connected (E u h : PTm n) :=
  Fm.all (inRegAlg (Syn.shift E) (Syn.shift u) (Syn.shift h) (var 0) ⟶
    idempotent (var 0) (Syn.shift h) ⟶ trivialIdempotent (var 0) (Syn.shift h))

ipra_subst connected [RationalMatrixAlgebra.subst_up_shift,subst_inRegAlg,subst_idempotent,subst_trivialIdempotent]

theorem connected_at (ok : Γ ⊢[PRAAx] connected E u h)
    (reg : Γ ⊢[PRAAx] inRegAlg E u h P) (idem : Γ ⊢[PRAAx] idempotent P h) :
    Γ ⊢[PRAAx] trivialIdempotent P h := by
  ipra_elim ok at P with [reg,idem] using [connected,subst_inRegAlg,subst_idempotent,subst_trivialIdempotent]

theorem zero_or_invertible (x : PTm n) (star : Γ ⊢[PRAAx] isStarAlg E u C h)
    (piv : Γ ⊢[PRAAx] positivePivots (basisTraceGram E C h) h)
    (ok : Γ ⊢[PRAAx] connected E u h) :
    Γ ⊢[PRAAx] matEq (regRep E h x) (zeroMat h h) h h ⋎ nonzero (algNorm E h x) := by
  have sym := basisTraceGram_symmetric _ _ _ _ star
  have pr := image (regRep E h x) h sym piv
  have reg := regular_image star (symmetric_positive_nonzero _ _ sym piv) pr
  have cases := connected_at ok reg pr.andE₁.andE₁
  unfold trivialIdempotent at cases
  ipra_rcases cases as z | i with [pr]
  · exact .orI₁ (zero_image pr z)
  · exact .orI₂ (full_image pr i)

theorem field (star : Γ ⊢[PRAAx] isStarAlg E u C h)
    (piv : Γ ⊢[PRAAx] positivePivots (basisTraceGram E C h) h)
    (ok : Γ ⊢[PRAAx] connected E u h) : Γ ⊢[PRAAx] isRatField E u h := by
  refine .andI star.andE₁ ?_
  ipra_enter [] with [star,piv,ok] using [subst_isStarAlg,subst_positivePivots,
    subst_basisTraceGram,subst_connected]
  exact zero_or_invertible _ star piv ok

theorem invertible_idempotent (e : Γ ⊢[PRAAx] idempotent P h)
    (nz : Γ ⊢[PRAAx] nonzero (determinant P h)) :
    Γ ⊢[PRAAx] matEq P (identityMat h) h h := by
  have inv := ratInv_mul_left P h nz
  refine matEq_trans (matEq_symm (matMul_id_left P h h)) ?_
  exact matEq_trans (matMul_congr_left _ _ _ _ (matEq_symm inv))
    (matEq_trans (matMul_assoc _ _ _ _ _ _ _) (matEq_trans (matMul_congr_right _ _ _ _ e) inv))

theorem field_connected (f : Γ ⊢[PRAAx] isRatField E u h) : Γ ⊢[PRAAx] connected E u h := by
  unfold connected
  ipra_enter [reg,idem] with [f] using [subst_isRatField,subst_inRegAlg,subst_idempotent,
    subst_trivialIdempotent]
  ipra_rcases isRatField_zero_or_nonzero_inRegAlg f reg as z | nz with [idem]
  · exact .orI₁ z
  · exact .orI₂ (invertible_idempotent idem nz)

#print axioms field
#print axioms field_connected

end LeanProofs.IPRA.Analysis.RationalImageProjector
