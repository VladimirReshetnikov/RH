import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalDualBound
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalIntegralVolume

/-! # The exact Gram determinant of the trace dual

Retain the trace determinant in the scale on the left. Its absolute
value is the magnitude of its numerator because the trace matrix is
integral. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalSelectedTests

open_ipra
open GaussianRationalL1 (scalarAbs)
open GaussianRationalSyntheticBounds (natCode natCode_congr natCode_multiply)
open PairedDiscriminants (magnitude)
open RationalAbsoluteProduct (abs_congr abs_mul)
open RationalAlgebra (multiply_associative multiply_commutative)
open RationalArgmin (rationalEq)
open RationalArithmetic (multiply)
open RationalBlockAlgebraDeterminant (isRatField isBlockAlgMat)
open RationalBlockRank (absolute_power)
open RationalDeterminantPrimeIntegral (integerMatrix determinant_denominator_one)
open RationalDivision (rationalEq_refl rationalEq_multiply_congr rationalEq_of_eq
  rationalEq_symm rationalEq_trans)
open RationalMatrixAlgebra (matEq)
open RationalMatrixTraceAndProjectors (metricGram)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalStarAlgebraTraceForm (isStarAlg basisTraceGram traceForm)
open private abs_integer from IPRADerivations.Analysis.LinearAlgebra.Gram.RationalUnimodularGram

variable {n : ℕ} {Γ : List (Fm PTm n)} {E a C h G H Y v c d : PTm n}

theorem keep_factor {A B X k : PTm n} (eq : Γ ⊢[PRAAx] rationalEq (multiply A B) X)
    (factor : Γ ⊢[PRAAx] rationalEq (scalarAbs B) (natCode (pw k two)))
    (value : Γ ⊢[PRAAx] rationalEq (multiply (natCode (pw d two)) (scalarAbs X)) (natCode (pw c two))) :
    Γ ⊢[PRAAx] rationalEq (multiply (natCode (pw (d*k) two)) (scalarAbs A)) (natCode (pw c two)) := by
  have scale := (natCode_congr (pw_mul_bases (Γ := Γ) d k two)).eqTrans (natCode_multiply _ _).eqSymm
  have prod := rationalEq_trans (rationalEq_symm (abs_mul A B)) (abs_congr eq)
  have inner := rationalEq_trans (rationalEq_of_eq (multiply_commutative (natCode (pw k two)) (scalarAbs A)))
    (rationalEq_trans (rationalEq_multiply_congr (rationalEq_refl _) (rationalEq_symm factor)) prod)
  refine rationalEq_trans (rationalEq_multiply_congr (rationalEq_of_eq scale) (rationalEq_refl _)) ?_
  exact rationalEq_trans (rationalEq_of_eq (multiply_associative _ _ _))
    (rationalEq_trans (rationalEq_multiply_congr (rationalEq_refl _) inner) value)

theorem dual_exact (field : Γ ⊢[PRAAx] isRatField E a h)
    (star : Γ ⊢[PRAAx] isStarAlg E a C h)
    (nz : Γ ⊢[PRAAx] nonzero (determinant (basisTraceGram E C h) h))
    (int : Γ ⊢[PRAAx] integerMatrix (basisTraceGram E C h) h)
    (hh : Γ ⊢[PRAAx] le one h)
    (hg : Γ ⊢[PRAAx] isBlockAlgMat E a v v h G)
    (hy : Γ ⊢[PRAAx] isBlockAlgMat E a v two h Y)
    (metric : Γ ⊢[PRAAx] matEq H (traceForm (basisTraceGram E C h) G v h) (v*h) (v*h))
    (value : Γ ⊢[PRAAx] normIdentity E a (basisTraceGram E C h) G Y v h c d) :
    let T := basisTraceGram E C h
    let Z := dualTests Y T v two h
    let D := determinant (metricGram H Z (v*h) (two*h)) (two*h)
    Γ ⊢[PRAAx] rationalEq (multiply (natCode (pw (d*magnitude (determinant T h)) two)) (scalarAbs D))
      (natCode (pw c two)) := by
  intro T Z D
  have trace := abs_integer _ (determinant_denominator_one T h int)
  exact keep_factor (dual_gram_det field star nz hh hg hy metric) (absolute_power two trace) value

#print axioms dual_exact

end LeanProofs.IPRA.Analysis.RationalSelectedTests
