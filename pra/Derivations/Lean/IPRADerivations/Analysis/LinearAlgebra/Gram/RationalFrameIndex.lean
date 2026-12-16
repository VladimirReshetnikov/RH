import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameVolume
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLiftIndex
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalAmbientVolume
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalGraphFrames

/-! # The exact index equation of a transported frame

The discriminant of the integral lift times the square of the
section determinant equals the ambient discriminant times the
square of the frame minor, in absolute value. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph.Coordinates

open_ipra
open PairedDiscriminants.TracePair (frameMinor)
open RationalBlockMatrices (blockDiagMat)
open RationalBlockTriangular (zeroMat)
open RationalGramFactors (disc)
open RationalIntegralBlocks (integerRect)
open RationalIntegralSplitting (head)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram)
open RationalPositiveDefiniteInverse (ratInv)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {p h d t F G J C N : PTm n}

theorem frame_index (x : Coordinates n) (hn : Γ ⊢[PRAAx] le one N)
    (dim : Γ ⊢[PRAAx] d ≐ p+h+(t*h+t*h))
    (nzG : Γ ⊢[PRAAx] nonzero (determinant G d))
    (iso : Γ ⊢[PRAAx] matEq (metricGram G F d d) G d d) :
    let r := t*h
    let z := x.compose F p h d r
    let Y := x.pulled F p h d r
    let M := x.products Y N h r d
    let a := r+r
    let b := p+h
    let H := blockDiagMat J C p h
    let R := x.system z r r d
    let V := head R a d
    let X := liftImage (x.exchangeWith z p h d) R a b d
    let I := sectionDet R a d
    (Γ ⊢[PRAAx] nonzero (determinant H b)) →
    (Γ ⊢[PRAAx] matEq (metricGram (model J C p h r) (x.chart p h d r) (p+h+(r+r)) d) G d d) →
    (Γ ⊢[PRAAx] nonzero (determinant M (r+h))) →
    (Γ ⊢[PRAAx] integerRect (matMul x.constraint Y r d (r+h)) r (r+h)) →
    (Γ ⊢[PRAAx] integerRect (matMul x.negPart Y h d (r+h)) h (r+h)) →
    (Γ ⊢[PRAAx] integerRect V d b ⋏ matEq (matMul R V a d b) (zeroMat a b) a b ⋏
      matEq (matMul (ratInv X b) X b b b) (identityMat b) b b ⋏ nonzero I ⋏
      indexEquation I (disc H X b b) (determinant G d) (frameMinor M N t h)) := by
  intro r z Y M a b H R V X I nh gram prod top bot
  have vol := x.frame_volume hn dim nzG iso gram prod top bot
  have size := dim.eqTrans (add_comm b a)
  have lift := lift_volume size (x.frame_balance gram iso) vol.andE₁ nh
  ipra_rcases lift as ⟨iv,ker,inv,ni,split,discEq⟩
  exact .andI iv (.andI ker (.andI inv (.andI ni
    (lift_index discEq split vol.andE₂ (x.ambient_volume dim gram)))))

#print axioms frame_index

end LeanProofs.IPRA.Analysis.RationalMetricGraph.Coordinates
