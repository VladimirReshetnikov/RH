import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalGeneratedSpan

/-! # Compensating changes of scale for a Gaussian source

Scaling both parts before realification and dividing the outer
normalization by the same factor preserves the real matrix, even
when rational codes are noncanonical. -/

set_option autoImplicit false
set_option maxHeartbeats 750000

namespace LeanProofs.IPRA.Analysis

open_ipra
open GaussianMatrixEnergy (realified realified_of_parts assemble_parts)
open RationalArithmetic (multiply)
open RationalDivision (reciprocal multiply_reciprocal_left rationalEq_of_eq rationalEq_refl)
open RationalLocalInversion (scaleMat scaleMat_scaleMat scaleMat_congr_matEq scaleMat_one)
open RationalMatrixAlgebra
open RationalPrimeValuation (nonzero)
open RationalRealification (realify_scale)

variable {n : ℕ} {Γ : List (Fm PTm n)} {c : PTm n}

theorem RationalLocalInversion.scaleMat_compensate (t Z m s : PTm n)
    (hc : Γ ⊢[PRAAx] nonzero c) :
    Γ ⊢[PRAAx] matEq (scaleMat (multiply t (reciprocal c)) (scaleMat c Z m s) m s)
      (scaleMat t Z m s) m s := by
  have cancel := matEq_trans (scaleMat_scaleMat (reciprocal c) c Z m s)
    (matEq_trans (scaleMat_congr_matEq (rationalEq_of_eq (multiply_reciprocal_left c hc))
      (matEq_refl Z m s)) (scaleMat_one Z m s))
  exact matEq_trans (matEq_symm (scaleMat_scaleMat t (reciprocal c) (scaleMat c Z m s) m s))
    (scaleMat_congr_matEq (rationalEq_refl t) cancel)

namespace RationalProjectedEnergy.Regular.Span

theorem realified_normalized (t W N s : PTm n) :
    Γ ⊢[PRAAx] matEq (realified (normalizedSource t W N s) N s)
      (scaleMat t (realified W N s) (N*two) (s*two)) (N*two) (s*two) :=
  matEq_trans (realified_of_parts (assemble_parts _ _ _ _)) (matEq_symm (realify_scale _ _ _ _ _))

theorem realified_compensate (t W N s : PTm n) (hc : Γ ⊢[PRAAx] nonzero c) :
    Γ ⊢[PRAAx] matEq
      (realified (normalizedSource (multiply t (reciprocal c)) (normalizedSource c W N s) N s) N s)
      (realified (normalizedSource t W N s) N s) (N*two) (s*two) :=
  matEq_trans (realified_normalized _ _ _ _)
    (matEq_trans (scaleMat_congr_matEq (rationalEq_refl _) (realified_normalized c W N s))
      (matEq_trans (RationalLocalInversion.scaleMat_compensate t _ _ _ hc)
        (matEq_symm (realified_normalized t W N s))))

#print axioms RationalLocalInversion.scaleMat_compensate
#print axioms realified_normalized
#print axioms realified_compensate

end RationalProjectedEnergy.Regular.Span
end LeanProofs.IPRA.Analysis
