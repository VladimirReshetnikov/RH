import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalRegularIntegral
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalDeterminantTransfer
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalImageTransport

/-! # Dilation of the absolute norm in an integral basis

The regular representation has normalized entries. Thus integrality of
the original column suffices even if the scaled column uses other codes. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalAbsoluteProduct (abs_congr)
open RationalDeterminantTransfer (absolute_weight scaled_weight)
open RationalDivision (rationalEq_symm rationalEq_trans)
open RationalImageTransport (integer_scale)
open RationalIntegralAdjugate (weight)
open RationalIntegralBlocks (integerBasis integerRect integer_regular wellFormedRect_regRep)
open RationalLocalInversion (scaleMat)
open RationalMatrixAlgebra (matEq matEq_trans determinant_congr_matEq)
open RationalOrthogonalBasis (natCode_inj)
open RationalResidualBlock (integer_of_matEq)
open RationalSignedInteger (natCode)
open RationalStarAlgebraTraceForm (regRep regRep_congr_matEq regRep_scale)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E d X Y c : PTm n}

theorem norm_scale (basis : Γ ⊢[PRAAx] integerBasis E d)
    (iy : Γ ⊢[PRAAx] integerRect Y d one)
    (eq : Γ ⊢[PRAAx] matEq X (scaleMat (natCode c) Y d one) d one) :
    Γ ⊢[PRAAx] weight (regRep E d X) d ≐ pw c d * weight (regRep E d Y) d := by
  have reg := regRep_congr_matEq (E := E) eq
  have ix := integer_of_matEq (wellFormedRect_regRep E d X) reg
    (integer_regular basis (integer_scale c iy))
  have det := determinant_congr_matEq _ _ d (matEq_trans reg (regRep_scale _ _ _ _))
  exact natCode_inj (rationalEq_trans (rationalEq_symm (absolute_weight ix))
    (rationalEq_trans (abs_congr det) (scaled_weight c (integer_regular basis iy))))

#print axioms norm_scale

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
