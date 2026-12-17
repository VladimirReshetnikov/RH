import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceWeightedComparison
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceWeightedDiagram
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceMotionPair

/-! # Certify a mixed scan entry using a single trace-weighted chart -/

set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 23000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceDiagram

open_ipra
open RationalMatrixAlgebra (matEq matMul)
open RationalStarAlgebraTraceForm (basisTraceGram)
open TraceProgram (positive)

variable {n : ℕ} {Γ : List (Fm PTm n)} {d : TraceDiagram n} {r : PairRow n}
variable {X q D i : PTm n}

def CommonFrame.weighted (z : CommonFrame n) (d : TraceDiagram n) (r : PairRow n)
    (X q D i : PTm n) : Mixed n :=
  let h := two*r.f
  let T := basisTraceGram d.E d.C h
  let t := z.base.changeMotion z.motion z.coords
  let H := ((d.withWeighted z.base t z.u h).atRow true r).metric r.N h
  let k := d.g*h
  let a := z.u*h
  ⟨z.witness X q D i, z.base.blocks+z.base.blocks, z.base.metric,
    z.base.traceFirst t T H k h a, z.base.traceSecond t T H k h a⟩

theorem weighted_mixed {z : CommonFrame n} (pos : Γ ⊢[PRAAx] positive r)
    (fit : Γ ⊢[PRAAx] d.fits r z.u)
    (ok : Γ ⊢[PRAAx] d.weightedData true r (z.witness X q D i)) :
    let h := two*r.f
    let b := (d.g+one)*h
    let a := z.u*h
    let v := z.weighted d r X q D i
    let t := d.withWeighted v.firstModel v.secondModel z.u h
    let p := t.atRow true r
    let K := (t.frames true r v.toWitness).back.move
    (Γ ⊢[PRAAx] p.orderData r.f X q D i) →
    (Γ ⊢[PRAAx] t.scales r.f) → (Γ ⊢[PRAAx] t.weights r) →
    (Γ ⊢[PRAAx] matEq (matMul z.base.motion K a a a) z.motion a a) →
    (Γ ⊢[PRAAx] matEq d.U d.V b b ⟶ (r.x.cut.term ≐ zero ⋎ r.y.cut.term ≐ zero)) →
    (Γ ⊢[PRAAx] p.mixed r (t.matrices r v)) := by
  intro h b a v t p K order scales weights step off
  have data := weighted_lifts (w := z.witness X q D i) pos fit ok order scales weights
  ipra_rcases data as ⟨first,second,_,_,lifts⟩
  have field := (TraceProgram.of_order r.N order).andE₁
  have dl := fit.andE₁.andE₁
  have dr := fit.andE₂.andE₁
  have cmp := TraceProgram.weighted_comparison (z := z.base) (F := z.motion) (coords := z.coords)
    field ok.andE₁ ok.andE₂.andE₁ first second dl dr step
  ipra_rcases cmp as ⟨hb,hw,hs,link⟩
  have frame := ok.andE₁.andE₁
  dsimp only [TraceProgram.weightedFrame] at frame
  ipra_rcases frame as ⟨_,hg,ig,_⟩
  refine mixed_of_lifts (d := t) (z := v) lifts ?_
  exact .andI dl (.andI dr (.andI (.eqRefl _) (.andI hg (.andI ig
    (.andI hb (.andI hw (.andI hs (.andI link off))))))))

#print axioms weighted_mixed

end LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceDiagram
