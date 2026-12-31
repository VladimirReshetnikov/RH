import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalNormRows
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalImageTransport
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPrecisionCongruence

/-! # Gaussian norm factors from an integral complex structure

For J² = −I the matrices xI + yJ and xI − yJ multiply in either order
to (x² + y²)I. The construction works in any dimension. -/

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace LeanProofs.IPRA.Analysis.RationalNormRows

open_ipra
open RationalBlockTriangular (matAdd subst_matAdd matNeg matAdd_congr_matEq)
open RationalDivision (rationalEq_of_eq)
open RationalImageTransport (integer_scale)
open RationalIntegralBlocks (integerRect integer_identity integer_add integer_neg)
open RationalLocalInversion (scaleMat subst_scaleMat scaleMat_comm scaleMat_congr_matEq)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub subst_matSub)
open RationalMatrixValuation (nat_scale_mul nat_scale_add)
open RationalSignedInteger (natCode subst_natCode natCode_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def gaussian (J h x y : PTm n) :=
  matAdd (scaleMat (natCode x) (identityMat h) h h) (scaleMat (natCode y) J h h) h h

def gaussianBar (J h x y : PTm n) :=
  matSub (scaleMat (natCode x) (identityMat h) h h) (scaleMat (natCode y) J h h) h h

ipra_subst gaussian [subst_matAdd,subst_scaleMat,subst_natCode,subst_identityMat]
ipra_subst gaussianBar [subst_matSub,subst_scaleMat,subst_natCode,subst_identityMat]

theorem gaussian_pair {J h x y N : PTm n}
    (ij : Γ ⊢[PRAAx] integerRect J h h)
    (sq : Γ ⊢[PRAAx] matEq (matMul J J h h h) (matNeg (identityMat h) h h) h h)
    (nrm : Γ ⊢[PRAAx] x*x+y*y ≐ N) :
    Γ ⊢[PRAAx] pair (gaussian J h x y) (gaussianBar J h x y) h N := by
  have ix := integer_scale (Γ := Γ) x (integer_identity h)
  have jy := integer_scale y ij
  have mixed := scaleMat_comm (Γ := Γ) (natCode x) (natCode y) J h h
  have squares := matEq_trans (matAdd_congr_matEq (nat_scale_mul x x (identityMat h) h h)
    (nat_scale_mul y y (identityMat h) h h)) (matEq_trans (nat_scale_add _ _ _ _ _)
      (scaleMat_congr_matEq (rationalEq_of_eq (natCode_congr nrm)) (matEq_refl _ _ _)))
  refine .andI (integer_add ix jy) (.andI (integer_add ix (integer_neg jy)) (.andI ?_ ?_))
  all_goals
    unfold factor gaussian gaussianBar
    refine matEq_trans ?_ squares
    ipra_mat_expr [sq,mixed]

#print axioms subst_gaussian
#print axioms subst_gaussianBar
#print axioms gaussian_pair

end LeanProofs.IPRA.Analysis.RationalNormRows
