import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalDualGram
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceFactor
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTestSurjection

/-! # The test bound after passage to the trace dual

The two dual blocks contribute an inverse squared discriminant.
Its denominator is the square of a nonzero integer. The same
identity gives nonsingularity when the term norm is positive. -/

set_option autoImplicit false
set_option maxHeartbeats 720000

namespace LeanProofs.IPRA.Analysis.RationalSelectedTests

open_ipra
open GaussianRationalL1 (scalarAbs)
open GaussianRationalSyntheticBounds (natCode)
open RationalArgmin (rationalEq rationalLE)
open RationalArithmetic (multiply)
open RationalBlockAlgebraDeterminant (isRatField isBlockAlgMat isBlockAlgMat_congr_matEq blockAlgDetCoords)
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalLocalSmith (nonzero_multiply_iff)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram)
open RationalPrimeValuation (nonzero)
open RationalPrimeValuationOrder (nonzero_of_rationalEq)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalStarAlgebraTraceForm (isStarAlg basisTraceGram traceForm algNorm)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E a C h G H Y v c d : PTm n}

def gramNorm (E a T G Y v h : PTm n) :=
  let B := matMul (dualRows T G Y v two h) Y (two*h) (v*h) (two*h)
  algNorm E h (blockAlgDetCoords a B two h)

def normIdentity (E a T G Y v h c d : PTm n) :=
  rationalEq (multiply (natCode (pw d two)) (scalarAbs (gramNorm E a T G Y v h)))
    (natCode (pw c two))

theorem dual_bound (field : Γ ⊢[PRAAx] isRatField E a h)
    (star : Γ ⊢[PRAAx] isStarAlg E a C h)
    (nz : Γ ⊢[PRAAx] nonzero (determinant (basisTraceGram E C h) h))
    (int : Γ ⊢[PRAAx] integerMatrix (basisTraceGram E C h) h)
    (hh : Γ ⊢[PRAAx] le one h)
    (hg : Γ ⊢[PRAAx] isBlockAlgMat E a v v h G)
    (hy : Γ ⊢[PRAAx] isBlockAlgMat E a v two h Y)
    (metric : Γ ⊢[PRAAx] matEq H (traceForm (basisTraceGram E C h) G v h) (v*h) (v*h))
    (value : Γ ⊢[PRAAx] normIdentity E a (basisTraceGram E C h) G Y v h c d) :
    let Z := dualTests Y (basisTraceGram E C h) v two h
    let D := determinant (metricGram H Z (v*h) (two*h)) (two*h)
    Γ ⊢[PRAAx] isBlockAlgMat E a two v h (forms H Z (v*h) (two*h)) ⋏
      rationalLE (multiply (natCode (pw d two)) (scalarAbs D)) (natCode (pw c two)) ⋏
      (le one c ⟶ nonzero D) := by
  intro Z D
  have rows := dual_forms star nz hg hy metric
  have eq := dual_gram_det field star nz hh hg hy metric
  refine .andI (isBlockAlgMat_congr_matEq (matEq_symm rows.andE₂.andE₁) rows.andE₁)
    (.andI (remove_factor eq (determinant_power_big int nz) value) ?_)
  ipra_enter [pos] with [eq,value]
  have n := nonzero_of_scaled_abs (pw_one_le pos two) value
  exact ((nonzero_multiply_iff _ _).iffMp (nonzero_of_rationalEq n eq)).andE₁

#print axioms dual_bound

end LeanProofs.IPRA.Analysis.RationalSelectedTests
