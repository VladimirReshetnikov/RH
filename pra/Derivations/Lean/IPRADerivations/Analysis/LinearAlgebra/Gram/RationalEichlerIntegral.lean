import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalSplitColumnLevel
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalEichlerSymmetry
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalDualRetraction
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalImageTransport

/-! # Integral corrections for Eichler transformations

The linear blocks of the shear carry one copy of the level and
the quadratic block carries two. Removing one common copy leaves
an integral matrix. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalSplitColumn

open_ipra
open GaussianRationalRowIndependence (transpose)
open GaussianRationalSyntheticBounds (natCode)
open RationalBlockTriangular (matAdd)
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalDualRetraction (integer_transpose)
open RationalImageTransport (integer_scale)
open RationalIntegralBlocks (integerRect integer_mul integer_add)
open RationalLocalInversion (scaleMat)
open RationalMatrixAlgebra (identityMat matEq)
open RationalMatrixTraceAndProjectors (metricGram)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem integral_symmetrization {H b : PTm n} (ih : Γ ⊢[PRAAx] integerMatrix H b) :
    Γ ⊢[PRAAx] integerMatrix (matAdd (transpose H b b) H b b) b :=
  integer_add (integer_transpose ih) ih

theorem eichler_level {M G E H p b : PTm n} (ig : Γ ⊢[PRAAx] integerMatrix G b)
    (ih : Γ ⊢[PRAAx] integerMatrix H b) (ie : Γ ⊢[PRAAx] integerRect E b p) :
    let D := dual G E b p
    let C := scaleMat (natCode M) (metricGram H E b p) p p
    let q := p+(b+p)
    Γ ⊢[PRAAx] integerRect (delta D C E p b) q q ⋏
      matEq (shear (scaleMat (natCode M) D p b) (scaleMat (natCode M) C p p)
        (scaleMat (natCode M) E b p) p b)
        (matAdd (identityMat q) (scaleMat (natCode M) (delta D C E p b) q q) q q) q q := by
  have et := integer_transpose ie
  exact level (integer_mul et ig) (integer_scale M (integer_mul (integer_mul et ih) ie)) ie

#print axioms integral_symmetrization
#print axioms eichler_level

end LeanProofs.IPRA.Analysis.RationalSplitColumn
