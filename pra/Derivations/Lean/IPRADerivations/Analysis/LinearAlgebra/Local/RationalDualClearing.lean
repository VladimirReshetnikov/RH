import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLevelBasis
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalNaturalScaling

/-! # Integralizing a rational family by a change of basis

Impose the common denominator as the modulus on the cleared matrix.
The quotient is then the original matrix in the new coordinates. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalLevelBasis

open_ipra
open GaussianRationalSyntheticBounds (natCode)
open RationalDivision (rationalEq_refl reciprocal)
open RationalIntegralBlocks (integerRect)
open RationalKernelProduct (levelRestriction)
open RationalLocalInversion (scaleMat scaleMat_congr_matEq scaleMat_mul_right)
open RationalMatrixAlgebra
open RationalNaturalScaling (divide_scale)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {M A B S R U p q : PTm n}

theorem cancel_scale (hm : Γ ⊢[PRAAx] le one M)
    (h : Γ ⊢[PRAAx] matEq (scaleMat (natCode M) A q p) (scaleMat (natCode M) B q p) q p) :
    Γ ⊢[PRAAx] matEq A B q p :=
  matEq_trans (matEq_symm (divide_scale M A q p hm))
    (matEq_trans (scaleMat_congr_matEq (rationalEq_refl (reciprocal (natCode M))) h)
      (divide_scale M B q p hm))

theorem unscale (hm : Γ ⊢[PRAAx] le one M)
    (h : Γ ⊢[PRAAx] levelRestriction M S p q (scaleMat (natCode M) A q p) R U q) :
    Γ ⊢[PRAAx] matEq (matMul A S q p p) R q p :=
  cancel_scale hm (matEq_trans (matEq_symm (scaleMat_mul_right _ A S q p p))
    h.andE₂.andE₂.andE₂.andE₂.andE₁)

#print axioms unscale

end LeanProofs.IPRA.Analysis.RationalLevelBasis
