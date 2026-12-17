import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalStabilizedPairing
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalBorderBound

/-! # Bordered Jacobi identity on the quotient by common isotropic columns

Adjoin the common columns and the rational dual only for the ambient
identity. The two Gram determinants are those of the original data.
The pairing uses the common and retracted columns against a section.
Neither the ambient determinant nor the border is assumed to be a unit. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 20000

namespace LeanProofs.IPRA.Analysis.RationalBorderMetric

open_ipra
open GaussianRationalL1 (scalarAbs)
open GaussianRationalSyntheticBounds (natCode)
open PairedDiscriminants (magnitude)
open RationalAbsoluteProduct (abs_congr)
open RationalArgmin (rationalEq)
open RationalBlockMatrices (hcatMat)
open RationalBlockTriangular (zeroMat)
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalDivision (rationalEq_trans)
open RationalFrameIndex (removeColumns read_remove)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram)
open RationalMetricPairing (pairing)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalSupMetric (denominatorOf)
open RationalSymmetricFactorization (symmetric)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {J C U R W P V b k p q m e f w : PTm n}

theorem retracted_identity (S L i : PTm n) (sj : Γ ⊢[PRAAx] symmetric J b)
    (sc : Γ ⊢[PRAAx] symmetric C q)
    (he : Γ ⊢[PRAAx] le one e) (hf : Γ ⊢[PRAAx] le one f) (hw : Γ ⊢[PRAAx] le one w)
    (size : Γ ⊢[PRAAx] k+k+p+m ≐ b)
    (ru : Γ ⊢[PRAAx] matEq (matMul R U k b k) (identityMat k) k k)
    (uu : Γ ⊢[PRAAx] matEq (metricGram J U b k) (zeroMat k k) k k)
    (uw : Γ ⊢[PRAAx] matEq (cross J U W b k p) (zeroMat k p) k p)
    (up : Γ ⊢[PRAAx] matEq (cross J U P b k q) (zeroMat k q) k q)
    (uv : Γ ⊢[PRAAx] matEq (cross J U V b k m) (zeroMat k m) k m)
    (wv : Γ ⊢[PRAAx] matEq (cross J W V b p m) (zeroMat p m) p m)
    (volume : Γ ⊢[PRAAx] rationalEq (scalarAbs (determinant J b)) (natCode e))
    (border : Γ ⊢[PRAAx] rationalEq (scalarAbs (determinant C q)) (natCode w))
    (gram : Γ ⊢[PRAAx] rationalEq (scalarAbs (determinant (bordered J C W P b p q) (p+q)))
      (natCode f)) :
    let a := k+k+p
    let W' := removeColumns W U R b p k
    let V' := removeColumns V U R b m k
    let A := hcatMat U S b k (k+p)
    let B := uncorrected A V' b a q m
    let D := determinant (reduced J C P V b q m) m
    (Γ ⊢[PRAAx] integerMatrix B (b+q)) →
    (Γ ⊢[PRAAx] integerMatrix L (b+q)) →
    (Γ ⊢[PRAAx] matEq (matMul B L (b+q) (a+q+m) (b+q)) (identityMat (b+q)) (b+q) (b+q)) →
    (Γ ⊢[PRAAx] rationalEq (scalarAbs (determinant (pairing J (hcatMat U W' b k p) S b (k+p))
      (k+p))) (natCode i)) →
    (Γ ⊢[PRAAx] pw i two*w*magnitude D ≐ f*e*denominatorOf D) := by
  intro a W' V' A B D ib il inv hi
  let Z := stabilize U (readerDual J R b k) W' b k p
  have nz := nonzero_of_abs he volume
  have orth := stabilized_perp sj nz ru uu uw uv wv
  have zero := matEq_trans (read_remove W R p uu) uw
  have pair := rationalEq_trans (stabilized_pairing S sj nz ru uu zero) hi
  have wide := stabilized_abs C sj uu (dual_pair nz ru) zero up
  have old := abs_congr (determinant_congr_matEq _ _ _ (remove_bordered C R sj uu uw up))
  have dim : Γ ⊢[PRAAx] a+q+m ≐ b+q := by
    ipra_rw [← size]
    unfold a
    ipra_ring
  exact border_identity J C Z P A V' L _ b a q m e f w i sj sc hf hw dim ib il inv
    volume border orth pair (rationalEq_trans wide (rationalEq_trans old gram))
    (remove_reduced C R sj uu up uv)

#print axioms retracted_identity

end LeanProofs.IPRA.Analysis.RationalBorderMetric
