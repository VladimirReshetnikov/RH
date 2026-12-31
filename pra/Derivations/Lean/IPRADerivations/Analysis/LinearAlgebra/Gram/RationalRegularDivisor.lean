import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalNormRows
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalNormDivisibility
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockAlgebraDeterminant

/-! # Regularity of a matrix quotient

If BA = kI with positive k, every solution of AY = X equals BX/k.
Thus local divisibility already gives a regular block quotient whenever
B and X are regular block matrices. -/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.Analysis.RationalNormRows

open_ipra
open RationalBlockAlgebraDeterminant (isBlockAlgMat subst_isBlockAlgMat isBlockAlgMat_matMul
  isBlockAlgMat_scale isBlockAlgMat_congr_matEq)
open RationalDivision (positive_nonzero rationalEq_refl reciprocal subst_reciprocal)
open RationalMatrixAlgebra
open RationalMatrixScaling (scaleMat subst_scaleMat scaleMat_mul_right scaleMat_congr_matEq
  matEq_scaleMat_reciprocal)
open RationalMatrixValuation (leftDivides subst_leftDivides)
open RationalRepresentationOrder (positive_natCode_of_pos)
open RationalSignedInteger (natCode subst_natCode)
open RationalStarAlgebraTraceForm (isRatAlg subst_isRatAlg)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E a A B X Y k r m U V h : PTm n}

def regularDivides (E a p A X r m U V h : PTm n) :=
  let s := fun z : PTm n => Syn.shift z
  Fm.ex (integralRect (s p) (var 0) (s r) (s m) ⋏
    matEq (s X) (matMul (s A) (var 0) (s r) (s r) (s m)) (s r) (s m) ⋏
    isBlockAlgMat (s E) (s a) (s U) (s V) (s h) (var 0))

ipra_subst regularDivides [subst_integralRect,subst_matEq,subst_matMul,subst_isBlockAlgMat]

theorem quotient_eq (hk : Γ ⊢[PRAAx] le one k) (ba : Γ ⊢[PRAAx] factor B A r k)
    (eq : Γ ⊢[PRAAx] matEq X (matMul A Y r r m) r m) :
    Γ ⊢[PRAAx] matEq (scaleMat (reciprocal (natCode k)) (matMul B X r r m) r m) Y r m := by
  have prod := matEq_trans (matMul_congr_right B r r m eq) (matMul_replace_left Y m ba)
  refine matEq_symm (matEq_scaleMat_reciprocal (positive_nonzero (positive_natCode_of_pos hk))
    (matEq_symm (matEq_trans prod ?_)))
  exact matEq_trans (scaleMat_mul_right (natCode k) (identityMat r) Y r r m)
    (scaleMat_congr_matEq (rationalEq_refl _) (matMul_id_left Y r m))

theorem regular_divides (p : PTm n)
    (alg : Γ ⊢[PRAAx] isRatAlg E a h)
    (er : Γ ⊢[PRAAx] r ≐ U*h) (em : Γ ⊢[PRAAx] m ≐ V*h)
    (hk : Γ ⊢[PRAAx] le one k) (ba : Γ ⊢[PRAAx] factor B A r k)
    (rb : Γ ⊢[PRAAx] isBlockAlgMat E a U U h B)
    (rx : Γ ⊢[PRAAx] isBlockAlgMat E a U V h X) :
    Γ ⊢[PRAAx] Fm.iff (leftDivides p A X r m) (regularDivides E a p A X r m U V h) := by
  refine .iffI ?_ ?_
  · ipra_enter [d] with [alg,er,em,hk,ba,rb,rx]
    unfold leftDivides at d
    ipra_obtain ⟨iy,e⟩ := d with [alg,er,em,hk,ba,rb,rx] using
      [subst_regularDivides,subst_isRatAlg,subst_factor,subst_isBlockAlgMat]
    unfold regularDivides
    ipra_witness (var 0) using [subst_integralRect,subst_matEq,subst_matMul,subst_isBlockAlgMat]
    have eq := quotient_eq hk ba e
    ipra_rw [er,em] at eq using [subst_matEq,subst_scaleMat,subst_reciprocal,subst_natCode,subst_matMul]
    exact .andI iy (.andI e (isBlockAlgMat_congr_matEq eq
      (isBlockAlgMat_scale _ (isBlockAlgMat_matMul alg rb rx))))
  · ipra_enter [d]
    unfold regularDivides at d
    ipra_obtain ⟨iy,e,_⟩ := d using [subst_leftDivides]
    unfold leftDivides
    ipra_witness (var 0) using [subst_integralRect,subst_matEq,subst_matMul]
    exact .andI iy e

#print axioms subst_regularDivides
#print axioms quotient_eq
#print axioms regular_divides

end LeanProofs.IPRA.Analysis.RationalNormRows
