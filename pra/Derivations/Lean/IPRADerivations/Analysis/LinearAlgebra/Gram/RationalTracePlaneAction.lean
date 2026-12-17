import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceLiftLimit
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceWeightedMap
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceLatticeLinear
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceBorderDet

/-! # The field-linear action induced by a bounded plane lift

Use any integral columns with invertible exchanged projection.
The constraint rows may be dependent. Only the small projected
matrix needs an inverse to compute the induced isometry. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 17000

namespace LeanProofs.IPRA.Analysis

open_ipra
open GaussianRationalSyntheticBounds (natCode)
open RationalBlockAlgebraDeterminant (isBlockAlgMat)
open RationalBlockMatrices (blockDiagMat)
open RationalBlockRank (stack_zero unstack_zero)
open RationalBlockTriangular (zeroMat matMul_zero_right)
open RationalLocalInversion (scaleMat)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram)
open RationalMetricGraph (Coordinates induced represents errorMap trace_border_nonzero)
open RationalPositiveDefiniteInverse (ratInv)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalStarAlgebraTraceForm (blockMetric traceForm isCommRatAlg)
open RationalSymmetricFactorization (symmetric)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E a T P N g s u h X V I M d b : PTm n}

theorem RationalMetricGraph.Coordinates.weight_kernel (x : Coordinates n) (T : PTm n)
    {p : PTm n} :
    let r := s*h
    let y := x.weighted T s h d
    (Γ ⊢[PRAAx] matEq (matMul (x.system (x.compose X p h d r) r r d) V (r+r) d b)
      (zeroMat (r+r) b) (r+r) b) →
    (Γ ⊢[PRAAx] matEq (matMul (y.system (y.compose X p h d r) r r d) V (r+r) d b)
      (zeroMat (r+r) b) (r+r) b) := by
  intro r y ker
  let W := blockMetric T s h
  have push (A : PTm n) (kill : Γ ⊢[PRAAx] matEq (matMul A V r d b) (zeroMat r b) r b) :
      Γ ⊢[PRAAx] matEq (matMul (matMul W A r r d) V r d b) (zeroMat r b) r b :=
    matEq_trans (matMul_assoc W A V r r d b)
      (matEq_trans (matMul_congr_right W _ _ _ kill) (matMul_zero_right _ _ _ _))
  ipra_rcases unstack_zero ker as ⟨left,right⟩
  exact stack_zero (push x.constraint left)
    (matEq_trans (matMul_congr_left V _ _ _ (matMul_assoc W x.constraint X r r d d))
      (push _ right))

namespace RationalIntegralPlane

def planeAction (P N g s u h X V : PTm n) :=
  let d := u*h
  let p := g*h
  let x := coordinates P N g s h
  let y := x.compose X p h d (s*h)
  let Y := matMul (x.exchangeWith y p h d) V (p+h) d (p+h)
  induced (y.exchangeWith x p h d) V (ratInv Y (p+h)) (p+h) d

theorem plane_map (comm : Γ ⊢[PRAAx] isCommRatAlg E a h)
    (pos : Γ ⊢[PRAAx] le one g) (dim : Γ ⊢[PRAAx] u ≐ g+one+(s+s))
    (st : Γ ⊢[PRAAx] symmetric T h) (nt : Γ ⊢[PRAAx] nonzero (determinant T h))
    (hn : Γ ⊢[PRAAx] le one N)
    (norm : Γ ⊢[PRAAx] matEq (metricGram T P h h) (scaleMat (natCode N) T h h) h h)
    (sim : Γ ⊢[PRAAx] isBlockAlgMat E a one one h P)
    (lin : Γ ⊢[PRAAx] isBlockAlgMat E a u u h X)
    (bound : Γ ⊢[PRAAx] planeBound P N T g s u h X V I M) :
    let d := u*h
    let p := g*h
    let r := s*h
    let b := p+h
    let G := traceForm T (lattice N g s h) u h
    let H := blockDiagMat (blockMetric T g h) (scaleMat (natCode N) T h h) p h
    let x := coordinates P N g s h
    let y := x.compose X p h d r
    let w := x.dualWeighted T s h d
    let L := w.multiplier (w.compose X p h d r) r r d
    let A := x.exchangeWith y p h d
    let B := y.exchangeWith x p h d
    let R := x.system y r r d
    let U := planeAction P N g s u h X V
    let K := errorMap H B L V (ratInv (matMul A V b d b) b) b d (r+r)
    (Γ ⊢[PRAAx] matEq (metricGram G X d d) G d d) →
    (Γ ⊢[PRAAx] represents H H U K A B R b d (r+r) ⋏ isBlockAlgMat E a (g+one) (g+one) h U) := by
  intro d p r b G H x y w L A B R U K iso
  have chart := lattice_chart pos dim st hn norm
  have coord := coordinates_linear N comm.andE₁ pos dim sim
  have ker := x.weight_kernel T (s := s) (p := p) (h := h) (X := X) bound.andE₂.andE₁
  exact (x.weighted_map V comm coord lin nt iso chart (trace_border_nonzero g hn nt)
    ker bound.andE₂.andE₂.andE₁).andE₂

#print axioms RationalMetricGraph.Coordinates.weight_kernel
#print axioms plane_map

end RationalIntegralPlane
end LeanProofs.IPRA.Analysis
