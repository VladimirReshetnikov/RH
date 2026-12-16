import IPRADerivations.Analysis.LinearAlgebra.Local.RationalKernelCoordinates
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalStarAlgebraTraceForm

/-! # Recovering a unitary element from an isometry of the trace form

Cancel the trace metric after moving the left multiplier across it.
Evaluating the resulting identity of regular representations at the
algebra unit recovers the equality of elements. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalSelectedTests

open_ipra
open GaussianRationalRowIndependence (transpose)
open RationalKernelProduct (cancel_left)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalStarAlgebraTraceForm (algMul algStar algCoords_regRep basisTraceGram
  basisTraceGram_adjoint_regRep isStarAlg regRep)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E a C h u v : PTm n}

theorem star_unit_of_pairing (star : Γ ⊢[PRAAx] isStarAlg E a C h)
    (nz : Γ ⊢[PRAAx] nonzero (determinant (basisTraceGram E C h) h))
    (pair : Γ ⊢[PRAAx] matEq (matMul (matMul (transpose (regRep E h u) h h)
      (basisTraceGram E C h) h h h) (regRep E h v) h h h) (basisTraceGram E C h) h h) :
    Γ ⊢[PRAAx] matEq (algMul E h (algStar C h u) v) a h one := by
  let T := basisTraceGram E C h
  let U := regRep E h (algStar C h u)
  let V := regRep E h v
  have adj := matEq_trans (matMul_congr_left V h h h (basisTraceGram_adjoint_regRep E a C h u star))
    (matMul_assoc T U V h h h h)
  have inv := cancel_left nz (matEq_trans (matEq_symm adj)
    (matEq_trans pair (matEq_symm (matMul_id_right T h h))))
  have unit := matEq_trans (matMul_congr_left a h h one inv) (matMul_id_left a h one)
  exact matEq_trans (matMul_congr_right U h h one (matEq_symm (algCoords_regRep E a h v star.andE₁.andE₁)))
    (matEq_trans (matEq_symm (matMul_assoc U V a h h h one)) unit)

theorem star_isometry (star : Γ ⊢[PRAAx] isStarAlg E a C h)
    (nz : Γ ⊢[PRAAx] nonzero (determinant (basisTraceGram E C h) h))
    (iso : Γ ⊢[PRAAx] matEq (metricGram (basisTraceGram E C h) (regRep E h u) h h)
      (basisTraceGram E C h) h h) :
    Γ ⊢[PRAAx] matEq (algMul E h (algStar C h u) u) a h one :=
  star_unit_of_pairing star nz iso

#print axioms star_unit_of_pairing
#print axioms star_isometry

end LeanProofs.IPRA.Analysis.RationalSelectedTests
