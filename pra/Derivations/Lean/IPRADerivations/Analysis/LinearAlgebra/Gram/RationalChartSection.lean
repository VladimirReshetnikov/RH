import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalGraphReverse
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalSectionSolve
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalChartFrame
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalChartRank
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFramePull

/-! # A rational section from one nonsingular product

Transport the frame selected by the inverse chart. A single
product determinant suffices to solve the target equations.
The balance identity then normalizes the lift on the source. -/

set_option autoImplicit false
set_option maxHeartbeats 980000
set_option maxRecDepth 10000

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph.Coordinates

open_ipra
open RationalBlockMatrices (blockDiagMat)
open RationalBlockTriangular (zeroMat)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram)
open RationalPositiveDefiniteInverse (ratInv)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)} {J C G F N p h d r : PTm n}

def pulled (x : Coordinates n) (F p h d r : PTm n) :=
  matMul (ratInv F d) (x.seed p h d r) d d (r+h)

def lift (x : Coordinates n) (F p h d r : PTm n) :=
  x.sectionColumns (x.compose F p h d r) (x.pulled F p h d r) p h d r

theorem chart_section (x : Coordinates n)
    (dim : Γ ⊢[PRAAx] d ≐ p+h+(r+r))
    (gram : Γ ⊢[PRAAx] matEq (metricGram (model J C p h r) (x.chart p h d r) (p+h+(r+r)) d) G d d)
    (nzG : Γ ⊢[PRAAx] nonzero (determinant G d))
    (nz : Γ ⊢[PRAAx] nonzero (determinant (blockDiagMat J C p h) (p+h)))
    (iso : Γ ⊢[PRAAx] matEq (metricGram G F d d) G d d)
    (prod : Γ ⊢[PRAAx] nonzero (determinant (x.products (x.pulled F p h d r) N h r d) (r+h))) :
    let z := x.compose F p h d r
    let b := p+h
    let X := x.lift F p h d r
    let D := matMul (x.exchangeWith z p h d) X b d b
    Γ ⊢[PRAAx] z.frame (x.pulled F p h d r) p h r d ⋏
      matEq (matMul (ratInv D b) D b b b) (identityMat b) b b ⋏
      matEq (matMul (x.system z r r d) X (r+r) d b) (zeroMat (r+r) b) (r+r) b := by
  intro z b X D
  have seed := x.seed_frame dim (x.chart_nonzero dim gram nzG)
  have image := x.frame_pull seed nzG iso
  have target := x.section_solve z dim (x.compose_nonzero dim gram nzG iso) image prod
  have split := z.of_model (x.compose_gram gram iso)
  exact .andI image (x.reverse_lift z (x.of_model gram) split nz
    target.andE₁ target.andE₂.andE₁ target.andE₂.andE₂)

#print axioms chart_section

end LeanProofs.IPRA.Analysis.RationalMetricGraph.Coordinates
