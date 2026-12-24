import IPRADerivations.Analysis.LinearAlgebra.Local.RationalScalarInterpolation
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalStarAlgebraTraceForm

/-! # Interpolating toward the unit of an algebra

The integral column X + a(e − X) represents the matrix L + a(I − L)
when e is the unit and L is multiplication by X. -/

set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 9000

namespace LeanProofs.IPRA.Analysis.RationalRegularInterpolation

open_ipra
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open RationalBlockTriangular (matAdd subst_matAdd matAdd_congr_matEq)
open RationalBorderScale (border)
open RationalDivision (rationalEq_refl)
open RationalImageTransport (integer_scale)
open RationalIntegralBlocks (integerRect integer_add integer_neg)
open RationalLocalInversion (scaleMat subst_scaleMat scaleMat_congr_matEq scaleMat_one)
open RationalMatrixAlgebra (identityMat matEq matEq_refl matEq_symm matEq_trans)
open RationalMatrixTraceAndProjectors (matSub subst_matSub matSub_congr_matEq)
open RationalScalarInterpolation (blend)
open RationalStarAlgebraTraceForm (regRep regRep_congr_matEq regRep_add regRep_sub regRep_scale
  isRatAlg isRatAlg_leftUnit)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e m X Y Z s : PTm n}

def interpolate (e m X a : PTm n) : PTm n :=
  matAdd X (scaleMat (natCode a) (matSub e X m one) m one) m one

ipra_subst interpolate [subst_matAdd, subst_scaleMat, subst_natCode, subst_matSub]

theorem integer (a : PTm n) (ie : Γ ⊢[PRAAx] integerRect e m one)
    (ix : Γ ⊢[PRAAx] integerRect X m one) :
    Γ ⊢[PRAAx] integerRect (interpolate e m X a) m one :=
  integer_add ix (integer_scale a (integer_add ie (integer_neg ix)))

/-- The regular representation preserves a shift by any rational multiple
of a column. Linearity alone suffices. -/
theorem reg_shift (E : PTm n)
    (rel : Γ ⊢[PRAAx] matEq Y (matAdd X (scaleMat s Z m one) m one) m one) :
    Γ ⊢[PRAAx] matEq (regRep E m Y)
      (matAdd (regRep E m X) (scaleMat s (regRep E m Z) m m) m m) m m :=
  matEq_trans (regRep_congr_matEq (E := E) rel)
    (matEq_trans (regRep_add E m X (scaleMat s Z m one))
      (matAdd_congr_matEq (matEq_refl (regRep E m X) m m) (regRep_scale s E m Z)))

theorem reg_interpolate (X a : PTm n) (alg : Γ ⊢[PRAAx] isRatAlg E e m) :
    Γ ⊢[PRAAx] matEq (regRep E m (interpolate e m X a)) (blend (regRep E m X) m a) m m := by
  have unit : Γ ⊢[PRAAx] matEq (regRep E m e) (border one m) m m :=
    matEq_trans (isRatAlg_leftUnit alg) (matEq_symm (scaleMat_one (identityMat m) m m))
  have sub := matEq_trans (regRep_sub E m e X)
    (matSub_congr_matEq unit (matEq_refl (regRep E m X) m m))
  refine matEq_trans (reg_shift E (X := X) (s := natCode a) (Z := matSub e X m one)
    (matEq_refl (interpolate e m X a) m one)) ?_
  exact matAdd_congr_matEq (matEq_refl (regRep E m X) m m)
    (scaleMat_congr_matEq (rationalEq_refl (natCode a)) sub)

#print axioms integer
#print axioms reg_shift
#print axioms reg_interpolate

end LeanProofs.IPRA.Analysis.RationalRegularInterpolation
