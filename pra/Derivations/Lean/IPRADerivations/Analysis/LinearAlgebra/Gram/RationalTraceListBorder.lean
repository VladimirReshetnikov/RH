import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPairedBorderSquare
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceRetainedWeight
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceRetainedVolume
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalSharedSubframe

/-! # Absolute determinant of two isotropic lists with a repeated trace border

The determinant is a square. One factor in the square is the
absolute determinant of the scaled trace block. Its square is
exactly the border determinant used in the Jacobi identity. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 20000

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph.Coordinates

open_ipra
open GaussianRationalL1 (scalarAbs)
open GaussianRationalSyntheticBounds (natCode natCode_congr)
open PairedDiscriminants (magnitude)
open RationalArgmin (rationalEq)
open RationalBlockMatrices (blockDiagMat vcatMat)
open RationalBlockTriangular (zeroMat)
open RationalBorderMetric (pairRows bordered paired_border_square)
open RationalBorderedColumns (subframe minorBlock integer_restrict initial)
open RationalDeterminantPrimeIntegral (integerMatrix determinant_denominator_one)
open RationalDivision (rationalEq_trans rationalEq_of_eq)
open RationalIntegralBlocks (integerRect integer_vcat integer_identity integer_zero)
open RationalLocalInversion (scaleMat)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalSymmetricFactorization (symmetric)
open private abs_integer from IPRADerivations.Analysis.LinearAlgebra.Gram.RationalUnimodularGram

variable {n : ℕ} {Γ : List (Fm PTm n)} {T N J F B h d p j k t s m : PTm n}

def traceBorder (T N h : PTm n) :=
  let C := scaleMat (natCode N) T h h
  blockDiagMat C C h h

theorem list_border (x : Coordinates n)
    (hh : Γ ⊢[PRAAx] le one h) (width : Γ ⊢[PRAAx] j+k ≐ s*h)
    (cols : Γ ⊢[PRAAx] j ≐ t*h) (it : Γ ⊢[PRAAx] integerMatrix T h)
    (st : Γ ⊢[PRAAx] symmetric T h) (sj : Γ ⊢[PRAAx] symmetric J d)
    (fr : Γ ⊢[PRAAx] x.frame F p h (j+k) d)
    (row : Γ ⊢[PRAAx] matEq (matMul (pairingWeight T s h) (x.productRows N h (j+k) d)
      (j+k+h) (j+k+h) d) (pairRows J F d (j+k+h)) (j+k+h) d)
    (size : Γ ⊢[PRAAx] rationalEq (scalarAbs
      (determinant (subframe (x.products B N h (j+k) d) j k h) (j+h))) (natCode (m*pw N h))) :
    let Δ := magnitude (determinant T h)
    let w := pw (pw N h*Δ) two
    let W := listPair F B d j k
    let P := lastPair F B d (j+k) h
    let H := bordered J (traceBorder T N h) W P d (j+j) (h+h)
    Γ ⊢[PRAAx] rationalEq (scalarAbs (determinant H (j+j+(h+h)))) (natCode (w*pw m two*pw Δ (t+t))) := by
  intro Δ w W P H
  ipra_rcases x.retained_trace B hh width cols fr row as ⟨self,mixed⟩
  ipra_rcases list_halves (Γ := Γ) F B d j k h as ⟨first,second⟩
  have pair := retained_volume it cols size mixed
  have square := paired_border_square sj (scale_symmetric (natCode N) st) first second self pair
  refine rationalEq_trans square (rationalEq_of_eq (natCode_congr ?_))
  exact congrMul (pw_mul_bases (pw N h*Δ) m two) (.eqRefl _)

theorem shared_border (x : Coordinates n) {A C Y R V G : PTm n}
    (hh : Γ ⊢[PRAAx] le one h) (width : Γ ⊢[PRAAx] j+k ≐ s*h)
    (cols : Γ ⊢[PRAAx] j ≐ t*h) (it : Γ ⊢[PRAAx] integerMatrix T h)
    (st : Γ ⊢[PRAAx] symmetric T h) (sj : Γ ⊢[PRAAx] symmetric J d)
    (fr : Γ ⊢[PRAAx] x.frame F p h (j+k) d)
    (row : Γ ⊢[PRAAx] matEq (matMul (pairingWeight T s h) (x.productRows N h (j+k) d)
      (j+k+h) (j+k+h) d) (pairRows J F d (j+k+h)) (j+k+h) d)
    (tail : Γ ⊢[PRAAx] matEq (matMul B
      (vcatMat (vcatMat A (identityMat k) j k k) (zeroMat h k) (j+k) h k) d (j+k+h) k)
      (matMul F (vcatMat C (zeroMat h k) (j+k) h k) d (j+k+h) k) d k)
    (last : Γ ⊢[PRAAx] matEq (matMul B (vcatMat Y (identityMat h) (j+k) h h) d (j+k+h) h)
      (matMul F (vcatMat R V (j+k) h h) d (j+k+h) h) d h)
    (im : Γ ⊢[PRAAx] integerMatrix (x.products B N h (j+k) d) (j+k+h))
    (nz : Γ ⊢[PRAAx] nonzero (determinant G h))
    (iso : Γ ⊢[PRAAx] matEq (metricGram G V h h) G h h) :
    let Δ := magnitude (determinant T h)
    let w := pw (pw N h*Δ) two
    let m := magnitude (determinant (minorBlock (x.products B N h (j+k) d) j k h) j)
    let W := listPair F B d j k
    let P := lastPair F B d (j+k) h
    let H := bordered J (traceBorder T N h) W P d (j+j) (h+h)
    Γ ⊢[PRAAx] rationalEq (scalarAbs (determinant H (j+j+(h+h)))) (natCode (w*pw m two*pw Δ (t+t))) := by
  have ii : Γ ⊢[PRAAx] integerRect (initial j k) (j+k) j :=
    integer_vcat (integer_identity j) (integer_zero k j)
  have exactSize := x.shared_minor fr tail last im nz iso
  have den := determinant_denominator_one _ _ (integer_restrict im ii)
  exact x.list_border hh width cols it st sj fr row
    (rationalEq_trans (abs_integer _ den) (rationalEq_of_eq (natCode_congr exactSize)))

#print axioms list_border
#print axioms shared_border

end LeanProofs.IPRA.Analysis.RationalMetricGraph.Coordinates
