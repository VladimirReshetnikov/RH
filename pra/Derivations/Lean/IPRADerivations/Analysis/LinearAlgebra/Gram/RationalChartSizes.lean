import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalChartMap
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalMovingPair
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalGraphSizes

/-! # Computing both determinant invariants from an ambient chart

The two frames and their graph are computed from the chart and
an ambient isometry. The only determinant condition on the frame
is nonvanishing of the product used to calculate the minor. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.TracePair

open_ipra
open GaussianRationalSyntheticBounds (natCode)
open RationalBlockAlgebraDeterminant (isRatField isBlockAlgMat)
open RationalDeterminantOrder (diagLe)
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalIntegralBlocks (integerRect)
open RationalLocalInversion (scaleMat)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram)
open RationalMetricGraph
open RationalPositiveDefiniteInverse (ratInv)
open RationalPrimeValuation (nonzero subst_nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant)
open RationalStarAlgebraTraceForm (basisTraceGram basisTraceGram_symmetric isStarAlg blockMetric starAdjoint)
open RationalSymmetricFactorization (positivePivots symmetric_positive_nonzero)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {E a C h g t d F G N P f J i : PTm n}

def evaluated (x : Coordinates n) (T Y N P t h m : PTm n) :=
  let M := x.products Y N h (t*h) m
  let q := (t+one)*h
  integerRect (matMul x.constraint Y (t*h) m (t*h+h)) (t*h) (t*h+h) ⋏
    integerRect (matMul x.negPart Y h m (t*h+h)) h (t*h+h) ⋏
    integerMatrix P q ⋏ nonzero (determinant M q) ⋏
    matEq (starAdjoint T M (t+one) (t+one) h) P q q

theorem chart_sizes (x : Coordinates n)
    (hh : Γ ⊢[PRAAx] le one h) (hn : Γ ⊢[PRAAx] le one N)
    (dim : Γ ⊢[PRAAx] d ≐ g+one+(t+t))
    (field : Γ ⊢[PRAAx] isRatField E a h)
    (star : Γ ⊢[PRAAx] isStarAlg E a C h)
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
    let U := x.transform F p h m r
    let K := x.residual H F p h m r
    let s := moving E a C U N g h
    let D := Coordinates.model (blockMetric T g h) (scaleMat (natCode N) T h h) p h r
    (Γ ⊢[PRAAx] matEq (metricGram D (x.chart p h m r) (b+(r+r)) m) G m m) →
    (Γ ⊢[PRAAx] integerMatrix T h) →
    (Γ ⊢[PRAAx] positivePivots T h) →
    (Γ ⊢[PRAAx] diagLe (ratInv T h) (identityMat h) h) →
    (Γ ⊢[PRAAx] s.realColumns h f J i) →
    (Γ ⊢[PRAAx] evaluated x T Y N P t h m) →
    (Γ ⊢[PRAAx] represents H H U K (x.exchangeWith z p h m) (z.exchangeWith x p h m)
      (x.system z r r m) b m (r+r) ⋏ isBlockAlgMat E a (g+one) (g+one) h U ⋏
      s.regular H h ⋏ s.motion H h N U (inclusion p h) (inverseLast U p h) (reader p h) ⋏
      le one (frameMinor M N t h) ⋏ s.sizes h N (frameTerm M P N t h) (frameMinor M N t h)) := by
  intro T p m r b H z Y M U K s D gram int pos cap real vals
  dsimp only [evaluated] at vals
  ipra_rcases vals as ⟨ic,ineg,ip,prod,adj⟩
  have st := basisTraceGram_symmetric E a C h star
  have det := symmetric_positive_nonzero T h st pos
  have nz := trace_border_nonzero g hn det
  have rep := s.frame_integer x ic ineg ip prod adj
  have width : Γ ⊢[PRAAx] (t+one)*h ≐ t*h+h := by ipra_ring
  ipra_rw [width] at prod using [subst_nonzero,subst_determinant]
  have data := x.chart_map dim field.andE₁ lin hf nzG iso gram nz prod
  ipra_rcases data as ⟨image,hy,map,block⟩
  have pair := moving_pair hn field star det int block map.andE₁
  ipra_rcases pair as ⟨reg,herm,move⟩
  have sizes := s.graph_sizes x z hh hn (Prf.eqRefl (g+one)) reg herm cap nz real
    lin.andE₂.andE₂.andE₁ lin.andE₂.andE₁ hy rep move image map.andE₂
  exact .andI map (.andI block (.andI reg (.andI move sizes)))

#print axioms chart_sizes

end LeanProofs.IPRA.Analysis.PairedDiscriminants.TracePair
