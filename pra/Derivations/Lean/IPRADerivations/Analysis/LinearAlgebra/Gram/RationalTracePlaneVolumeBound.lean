import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceBoundGraph
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTracePlaneProgram

/-! # Install the bounded complement as the section of a trace graph

The row index and the minor are both cleared by N^h. The generator
width is controlled by the cell rank, independently of the number
of hyperbolic blocks in the original lattice. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceProgram

open_ipra
open RationalIntegralBlocks (integerRect)
open RationalIntegralPlane (coordinates planeBound)
open RationalMatrixAlgebra
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalStarAlgebraTraceForm (basisTraceGram)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p : TraceProgram n} {l : TraceLift n} {x : CutData n}
variable {P N s u X V L τ i M f : PTm n}

def planeGraph (p : TraceProgram n) (l : TraceLift n) (P N s u h X V L : PTm n) :=
  let d := u*h
  let k := p.g*h
  let r := s*h
  let w := coordinates P N p.g s h
  let y := w.compose X k h d r
  let A := w.exchangeWith y k h d
  l.graph (w.system y r r d) A V (matMul A V (k+h) d (k+h)) L
    (r+r) ((p.g+one)*h) (two*h) d k

theorem plane_volume (hn : Γ ⊢[PRAAx] le one N)
    (fit : Γ ⊢[PRAAx] le l.m (two*x.rank*f))
    (il : Γ ⊢[PRAAx] integerRect L l.m (u*(two*f))) :
    let h := two*f
    let T := basisTraceGram p.E p.C h
    let b := (p.g+one)*h
    let y := p.planeGraph l P N s u h X V L
    (Γ ⊢[PRAAx] x.index ≐ pw N h*i) →
    (Γ ⊢[PRAAx] x.minor ≐ pw N h*M) →
    (Γ ⊢[PRAAx] pw l.scale two ≐ pw (magnitude (determinant T h)) (p.g+one)) →
    (Γ ⊢[PRAAx] planeBound P N T p.g s u h X V (τ*i) M) →
    (Γ ⊢[PRAAx] y.columns b ⋏ y.volume x (p.metric N h) b τ f ⋏ le one x.index) := by
  intro h T b y idx minor scale bound
  have cols : Γ ⊢[PRAAx] (p.g+one)*h ≐ p.g*h+h := by ipra_ring
  exact TraceLift.graph_bound (two*h) (p.g*h) cols fit il (pw_one_le hn h) idx minor scale bound

#print axioms plane_volume

end LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceProgram
