import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceGraphTail
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceMixedChecks

/-! # Compare two graph cuts over the same ambient lattice

The two numbers of adjoined coordinates can differ. Only the
witnesses for the last columns are projected to the common space. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 20000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceProgram

open_ipra
open RationalBlockAlgebraDeterminant (isBlockAlgMat)
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalMatrixAlgebra (matEq matEq_refl)
open RationalStarAlgebraTraceForm (traceForm)
open RationalSymmetricFactorization (symmetric positivePivots)
open RationalStarAlgebraTraceForm (basisTraceGram)

open RationalGraphKernel (system pad)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p : TraceProgram n} {r : PairRow n} {z : Lifts n}

def graphMixed (p : TraceProgram n) (r : PairRow n) (z : Lifts n) (L R m k a₁ a₂ : PTm n) :=
  let h := two*r.f
  let v := p.g+one
  let b := v*h
  let a := z.u*h
  let H := p.metric r.N h
  let P := p.target r.N h
  let G := traceForm (basisTraceGram p.E p.C h) z.G z.u h
  let X := p.side p.left p.U r.N h
  let Y := p.side p.right z.V r.N h
  let lift := fun (x : Side n) τ =>
    x.lifted P H p.U z.V (p.joint h) z.O b (p.blocks*h) p.width (two*h)
      τ p.clearing r.M r.N r.f
  p.frames r z.toFrames z.V a ⋏ p.action r.N h z.V ⋏
    isBlockAlgMat p.E p.a z.u z.u h z.G ⋏ integerMatrix z.G a ⋏
    isBlockAlgMat p.E p.a v z.u h z.B ⋏ isBlockAlgMat p.E p.a z.u z.u h z.back.move ⋏
    isBlockAlgMat p.E p.a z.g z.u h z.S ⋏
    lift X z.τ (system z.R L a₁ m a) (pad z.A b m a) (m+a₁) (m+a) ⋏ a₁ ≐ z.r ⋏
    lift Y z.σ (system z.S R a₂ k a) (pad z.B b k a) (k+a₂) (k+a) ⋏ a₂ ≐ z.g*h ⋏
    differenceIdentity P H p.U z.V z.A z.B G z.back.move z.R z.S z.L z.W a b z.r (z.g*h) ⋏
    (matEq p.U z.V b b ⟶ (p.left.cut.term ≐ zero ⋎ p.right.cut.term ≐ zero))

theorem ranked_of_graphs {L R m k a₁ a₂ : PTm n} (pos : Γ ⊢[PRAAx] positive r)
    (data : Γ ⊢[PRAAx] p.graphMixed r z L R m k a₁ a₂) :
    Γ ⊢[PRAAx] (p.normalized r).rankedEntry := by
  dsimp only [graphMixed] at data
  ipra_rcases data as ⟨core,second,hg,ig,hB,hw,hs,left,height,right,rows,link,off⟩
  let a := z.u*(two*r.f)
  let q := {p with left := p.left.dropGraph m a, right := p.right.dropGraph k a}
  have X := TraceLift.change_dimensions (Side.drop_graph left) height (.eqRefl _)
  have Y := TraceLift.change_dimensions (Side.drop_graph right) rows (.eqRefl _)
  have ok : Γ ⊢[PRAAx] q.mixed r z :=
    .andI core (.andI second (.andI hg (.andI ig (.andI hB (.andI hw
      (.andI hs (.andI X (.andI Y (.andI link off)))))))))
  exact ranked_of_mixed (p := q) pos ok

#print axioms ranked_of_graphs

end LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceProgram
