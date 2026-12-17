import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalBorderReader
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalRetractedJacobi
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameSection
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalDualRetraction

/-! # Nonvanishing of the section determinant after retraction

The original bordered determinant supplies a left inverse for the
retained columns after retraction. Join that inverse to the reader of
the common columns, then dualize for the ambient form. -/

set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.Analysis.RationalBorderMetric

open_ipra
open GaussianRationalL1 (scalarAbs)
open GaussianRationalSyntheticBounds (natCode)
open PairedDiscriminants (magnitude)
open RationalArgmin (rationalEq)
open RationalDeterminantPrimeIntegral (integerMatrix determinant_denominator_one)
open RationalDualRetraction (integer_transpose)
open RationalIntegralBlocks (integerRect integer_mul integer_hcat)
open RationalIntegralSplitting (rest)
open RationalSupMetric (denominatorOf)
open private abs_integer from IPRADerivations.Analysis.LinearAlgebra.Gram.RationalUnimodularGram
open RationalBlockMatrices (hcatMat)
open RationalBlockTriangular (zeroMat)
open RationalFrameIndex (removeColumns remove_integer join_reader kill_remove)
open RationalIntegralProjection (surjective)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram)
open RationalMetricGraph (sectionDet integral_section)
open RationalPrimeValuation (nonzero)
open RationalPrimeValuationOrder (nonzero_of_rationalEq)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalSymmetricFactorization (symmetric)

variable {n : ℕ} {Γ : List (Fm PTm n)} {J C U R W P b k p q : PTm n}

theorem retracted_section (sj : Γ ⊢[PRAAx] symmetric J b)
    (nj : Γ ⊢[PRAAx] nonzero (determinant J b))
    (ru : Γ ⊢[PRAAx] matEq (matMul R U k b k) (identityMat k) k k)
    (uu : Γ ⊢[PRAAx] matEq (metricGram J U b k) (zeroMat k k) k k)
    (uw : Γ ⊢[PRAAx] matEq (cross J U W b k p) (zeroMat k p) k p)
    (up : Γ ⊢[PRAAx] matEq (cross J U P b k q) (zeroMat k q) k q)
    (nf : Γ ⊢[PRAAx] nonzero (determinant (bordered J C W P b p q) (p+q))) :
    let W' := removeColumns W U R b p k
    let B := pairRows J (hcatMat U W' b k p) b (k+p)
    Γ ⊢[PRAAx] nonzero (sectionDet B (k+p) b) := by
  have nz := nonzero_of_rationalEq nf (determinant_congr_matEq _ _ _ (remove_bordered C R sj uu uw up))
  have inv := join_reader ru (kill_remove W p ru) (border_reader nz)
  exact (surjective (dual_pair nj inv)).andE₂

/-- The section index is computed from the input matrices alone. -/
theorem integral_jacobi {m e f w : PTm n} (sj : Γ ⊢[PRAAx] symmetric J b)
    (sc : Γ ⊢[PRAAx] symmetric C q)
    (he : Γ ⊢[PRAAx] le one e) (hf : Γ ⊢[PRAAx] le one f) (hw : Γ ⊢[PRAAx] le one w)
    (size : Γ ⊢[PRAAx] k+k+p+m ≐ b)
    (ij : Γ ⊢[PRAAx] integerMatrix J b) (iw : Γ ⊢[PRAAx] integerRect W b p)
    (iu : Γ ⊢[PRAAx] integerRect U b k) (ir : Γ ⊢[PRAAx] integerRect R k b)
    (ru : Γ ⊢[PRAAx] matEq (matMul R U k b k) (identityMat k) k k)
    (uu : Γ ⊢[PRAAx] matEq (metricGram J U b k) (zeroMat k k) k k)
    (uw : Γ ⊢[PRAAx] matEq (cross J U W b k p) (zeroMat k p) k p)
    (up : Γ ⊢[PRAAx] matEq (cross J U P b k q) (zeroMat k q) k q)
    (volume : Γ ⊢[PRAAx] rationalEq (scalarAbs (determinant J b)) (natCode e))
    (border : Γ ⊢[PRAAx] rationalEq (scalarAbs (determinant C q)) (natCode w))
    (gram : Γ ⊢[PRAAx] rationalEq (scalarAbs (determinant (bordered J C W P b p q) (p+q)))
      (natCode f)) :
    let a := k+k+p
    let W' := removeColumns W U R b p k
    let B := pairRows J (hcatMat U W' b k p) b (k+p)
    let V := rest (jointSection U R B b k (k+p)) (jointRows R B b k (k+p)) b a
    let D := determinant (reduced J C P V b q m) m
    let i := magnitude (sectionDet B (k+p) b)
    Γ ⊢[PRAAx] le one i ⋏ integerRect V b m ⋏
      matEq (cross J U V b k m) (zeroMat k m) k m ⋏
      matEq (cross J W V b p m) (zeroMat p m) p m ⋏
      pw i two*w*magnitude D ≐ f*e*denominatorOf D := by
  intro a W' B V D i
  have nz := retracted_section sj (nonzero_of_abs he volume) ru uu uw up (nonzero_of_abs hf gram)
  have iy := integer_hcat iu (remove_integer iw iu ir)
  have im := integer_mul (integer_mul (integer_transpose iy) ij) (integral_section nz)
  have hi := abs_integer _ (determinant_denominator_one _ (k+p) im)
  exact .andI nz (completed_jacobi i sj sc he hf hw size iu ir ru uu uw up volume border gram nz hi)

#print axioms retracted_section
#print axioms integral_jacobi

end LeanProofs.IPRA.Analysis.RationalBorderMetric
