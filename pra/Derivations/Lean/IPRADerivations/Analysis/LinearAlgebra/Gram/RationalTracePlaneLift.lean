import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalReducedExchange
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceFrameRows
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceWeightedKernel
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceListBorder
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceSourceWidth

/-! # The exchanged lift on the trace lattice

The weighted constraints give the ambient splitting and the ordinary
constraints define the desired kernel. Both have the same solutions
when the trace form is nonsingular. -/

set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 13500

namespace LeanProofs.IPRA.Analysis.RationalIntegralPlane

open_ipra
open GaussianRationalSyntheticBounds (natCode)
open RationalBlockMatrices (blockDiagMat)
open RationalBlockTriangular (zeroMat matNeg)
open RationalBorderMetric (cross reduced pairRows)
open RationalLocalInversion (scaleMat)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram)
open RationalMetricGraph (Coordinates)
open RationalMetricGraph.Coordinates (lastPair traceBorder signedLists)
open RationalMetricPairing (inverse_image)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalStarAlgebraTraceForm (blockMetric traceForm)
open RationalSymmetricFactorization (symmetric)

variable {n : ℕ} {Γ : List (Fm PTm n)} {T P N g s u h X V m : PTm n}

theorem weighted_exchange (x : Coordinates n) {G F B J C p d : PTm n}
    (nt : Γ ⊢[PRAAx] nonzero (determinant T h))
    (iso : Γ ⊢[PRAAx] matEq (metricGram G X d d) G d d)
    (map : Γ ⊢[PRAAx] matEq (matMul X B d d (s*h+h)) F d (s*h+h))
    (sk : Γ ⊢[PRAAx] symmetric (blockDiagMat C C h h) (h+h))
    (nk : Γ ⊢[PRAAx] nonzero (determinant (blockDiagMat C C h h) (h+h))) :
    let r := s*h
    let w := x.weighted T s h d
    let K := blockDiagMat C C h h
    let H := blockDiagMat J C p h
    let L := matMul (x.exchangeWith (x.compose X p h d r) p h d) V (p+h) d m
    (Γ ⊢[PRAAx] w.split w J C G p h d r) →
    (Γ ⊢[PRAAx] matEq (pairRows G F d (r+h)) (matNeg (w.negativeRows C h d r) (r+h) d) (r+h) d) →
    (Γ ⊢[PRAAx] matEq (cross G (signedLists F B d r) V d (r+r) m) (zeroMat (r+r) m) (r+r) m) →
    (Γ ⊢[PRAAx] matEq (matMul (x.system (x.compose X p h d r) r r d) V (r+r) d m)
      (zeroMat (r+r) m) (r+r) m ⋏
      matEq (reduced G K (lastPair F B d r h) V d (h+h) m) (metricGram H L (p+h) m) m m) := by
  intro r w K H L split first perp
  have second := w.negative_transport p iso map first
  have lift := w.exchange_lift (w.compose X p h d r) split first second perp sk nk
  have same : w.exchangeWith (w.compose X p h d r) p h d =
      x.exchangeWith (x.compose X p h d r) p h d := by
    simp only [w, Coordinates.weighted, Coordinates.exchangeWith, Coordinates.compose]
  have gram := lift.andE₂
  rw [same] at gram
  exact .andI (x.weighted_kernel X p s nt lift.andE₁) gram

#print axioms weighted_exchange

theorem plane_lift {a : PTm n} (width : Γ ⊢[PRAAx] a ≐ s*h)
    (pos : Γ ⊢[PRAAx] le one g)
    (dim : Γ ⊢[PRAAx] u ≐ g+one+(s+s))
    (st : Γ ⊢[PRAAx] symmetric T h) (nt : Γ ⊢[PRAAx] nonzero (determinant T h))
    (hn : Γ ⊢[PRAAx] le one N)
    (norm : Γ ⊢[PRAAx] matEq (metricGram T P h h) (scaleMat (natCode N) T h h) h h)
    (nx : Γ ⊢[PRAAx] nonzero (determinant X (u*h)))
    (sk : Γ ⊢[PRAAx] symmetric (traceBorder T N h) (h+h))
    (nk : Γ ⊢[PRAAx] nonzero (determinant (traceBorder T N h) (h+h))) :
    let d := u*h
    let p := g*h
    let r := s*h
    let G := traceForm T (lattice N g s h) u h
    let K := traceBorder T N h
    let H := blockDiagMat (blockMetric T g h) (scaleMat (natCode N) T h h) p h
    let x := coordinates P N g s h
    let y := x.compose X p h d r
    let L := matMul (x.exchangeWith y p h d) V (p+h) d m
    (Γ ⊢[PRAAx] matEq (metricGram G X d d) G d d) →
    (Γ ⊢[PRAAx] matEq (cross G (sourcePair X p h a d) V d (a+a) m)
      (zeroMat (a+a) m) (a+a) m) →
    (Γ ⊢[PRAAx] matEq (matMul (x.system y r r d) V (r+r) d m) (zeroMat (r+r) m) (r+r) m ⋏
      matEq (reduced G K (sourceLast X p h a d) V d (h+h) m) (metricGram H L (p+h) m) m m) := by
  intro d p r G K H x y L iso perp
  let F := inclusions p h r
  let w := x.weighted T s h d
  have split := w.of_model (lattice_chart pos dim st hn norm)
  have first := matEq_trans (matEq_symm (lattice_frame_rows pos dim st hn norm))
    (x.weight_product_rows T s N h d)
  have lift := weighted_exchange x nt iso (inverse_image F (r+h) nx) sk nk split first
    (source_perp_width width perp)
  exact .andI lift.andE₁ (source_reduced_width width lift.andE₂)

#print axioms plane_lift

end LeanProofs.IPRA.Analysis.RationalIntegralPlane
