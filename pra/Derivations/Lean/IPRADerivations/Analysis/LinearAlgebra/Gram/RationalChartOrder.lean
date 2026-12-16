import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalIntegralBasisTrace
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalOrderFrame

/-! # Graph sizes over an integral basis stable under the involution

Integrality of the trace form and of the computed adjoint follow
from the basis matrices. The two evaluations on the pulled columns
are the only remaining integrality hypotheses on the frame. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 15000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.TracePair

open_ipra
open GaussianRationalSyntheticBounds (natCode)
open RationalBlockAlgebraDeterminant (isRatField isBlockAlgMat)
open RationalDeterminantOrder (diagLe)
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalIntegralBlocks (integerRect integerBasis integer_basis_trace)
open RationalLocalInversion (scaleMat)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram)
open RationalMetricPairing (isometry_nonzero)
open RationalMetricGraph
open RationalPositiveDefiniteInverse (ratInv)
open RationalPrimeValuation (nonzero subst_nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant)
open RationalStarAlgebraTraceForm (basisTraceGram basisTraceGram_symmetric isStarAlg blockMetric starAdjoint)
open RationalSymmetricFactorization (positivePivots symmetric_positive_nonzero)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {E a C h g t d F G N f J i : PTm n}

theorem order_sizes (x : Coordinates n)
    (hh : Γ ⊢[PRAAx] le one h) (hn : Γ ⊢[PRAAx] le one N)
    (dim : Γ ⊢[PRAAx] d ≐ g+one+(t+t))
    (field : Γ ⊢[PRAAx] isRatField E a h)
    (star : Γ ⊢[PRAAx] isStarAlg E a C h)
    (basis : Γ ⊢[PRAAx] integerBasis E h)
    (ic : Γ ⊢[PRAAx] integerMatrix C h)
    (lin : Γ ⊢[PRAAx] x.linear E a g t d h)
    (hf : Γ ⊢[PRAAx] isBlockAlgMat E a d d h F)
    (nzG : Γ ⊢[PRAAx] nonzero (determinant G (d*h)))
    (iso : Γ ⊢[PRAAx] matEq (metricGram G F (d*h) (d*h)) G (d*h) (d*h)) :
    let T := basisTraceGram E C h
    let p := g*h
    let m := d*h
    let r := t*h
    let b := p+h
    let H := bordered T N g h
    let z := x.compose F p h m r
    let Y := x.pulled F p h m r
    let M := x.products Y N h r m
    let P := starAdjoint T M (t+one) (t+one) h
    let U := x.transform F p h m r
    let K := x.residual H F p h m r
    let s := moving E a C U N g h
    let D := Coordinates.model (blockMetric T g h) (scaleMat (natCode N) T h h) p h r
    (Γ ⊢[PRAAx] matEq (metricGram D (x.chart p h m r) (b+(r+r)) m) G m m) →
    (Γ ⊢[PRAAx] positivePivots T h) →
    (Γ ⊢[PRAAx] diagLe (ratInv T h) (identityMat h) h) →
    (Γ ⊢[PRAAx] s.realColumns h f J i) →
    (Γ ⊢[PRAAx] integerRect (matMul x.constraint Y r m (r+h)) r (r+h)) →
    (Γ ⊢[PRAAx] integerRect (matMul x.negPart Y h m (r+h)) h (r+h)) →
    (Γ ⊢[PRAAx] nonzero (determinant M ((t+one)*h))) →
    (Γ ⊢[PRAAx] represents H H U K (x.exchangeWith z p h m) (z.exchangeWith x p h m)
      (x.system z r r m) b m (r+r) ⋏ isBlockAlgMat E a (g+one) (g+one) h U ⋏
      s.regular H h ⋏ s.motion H h N U (inclusion p h) (inverseLast U p h) (reader p h) ⋏
      le one (frameMinor M N t h) ⋏ s.sizes h N (frameTerm M P N t h) (frameMinor M N t h)) := by
  intro T p m r b H z Y M P U K s D gram pos cap real top bot prod
  have size : Γ ⊢[PRAAx] d*h ≐ g*h+h+(t*h+t*h) := by ipra_rw [dim]; ipra_ring
  have blocks := x.chart_field dim lin.andE₁ lin.andE₂.andE₁ lin.andE₂.andE₂.andE₁ lin.andE₂.andE₂.andE₂
  have seed := x.seed_field dim star.andE₁ blocks (x.chart_nonzero size gram nzG)
  have hy := Coordinates.pull_field star.andE₁ hf (isometry_nonzero nzG iso) seed
  have det := symmetric_positive_nonzero T h (basisTraceGram_symmetric E a C h star) pos
  have vals := order_frame x star det ic lin.andE₂.andE₂.andE₁ lin.andE₂.andE₁ hy top bot prod
  exact chart_sizes x hh hn dim field star lin hf nzG iso gram
    (integer_basis_trace star ic basis) pos cap real vals

#print axioms order_sizes

end LeanProofs.IPRA.Analysis.PairedDiscriminants.TracePair
