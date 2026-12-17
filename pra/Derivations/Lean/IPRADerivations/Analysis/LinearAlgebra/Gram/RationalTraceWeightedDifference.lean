import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceActionSection
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceWeightedSection
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceFrameComparison

/-! # The mixed pairing of two motions over a weighted chart -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 23000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants

open_ipra
open GaussianRationalRowIndependence (transpose)
open GaussianRationalSyntheticBounds (natCode)
open RationalLocalInversion (scaleMat)
open RationalMetricGraph (Coordinates)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub metricGram)
open RationalSelectedTests (forms)
open RationalStarAlgebraTraceForm (basisTraceGram traceForm blockMetric)

variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace FrameModel

def graphFirst (z t : FrameModel n) (T H V D p h d : PTm n) :=
  let r := z.blocks*h
  let b := p+h
  let L := t.traceMultiplier T p h d
  matSub L (matMul (forms H D b (r+r)) (matMul V (t.projected p h d) b b d)
    (r+r) b d) (r+r) d

def graphSecond (z : FrameModel n) (T H E p h d : PTm n) :=
  let r := z.blocks*h
  let b := p+h
  let W := transpose (z.traceMultiplier T p h d) (r+r) d
  matSub W (matMul (forms H (z.reversed p h d) b d) E d b (r+r)) d (r+r)

def traceFirst (z t : FrameModel n) (T H p h d : PTm n) :=
  z.graphFirst t T H (t.traceAction T p h d) (z.traceResidual T H p h d) p h d

def traceSecond (z t : FrameModel n) (T H p h d : PTm n) :=
  z.graphSecond T H (t.traceResidual T H p h d) p h d

end FrameModel

namespace TraceProgram

variable {p : TraceProgram n} {z : FrameModel n} {B u w N h F coords K : PTm n}

theorem graph_difference {U V D E W : PTm n}
    (left : Γ ⊢[PRAAx] z.graphEquation U D p.g u h)
    (right : Γ ⊢[PRAAx] (z.changeMotion F coords).graphEquation V E p.g u h)
    (step : Γ ⊢[PRAAx] matEq (matMul z.motion K (u*h) (u*h) (u*h)) F (u*h) (u*h)) :
    let T := basisTraceGram p.E p.C h
    let H := p.metric N h
    let k := p.g*h
    let d := u*h
    let r := z.blocks*h
    let t := z.changeMotion F coords
    let x := z.chart.weighted T z.blocks h d
    let G := Coordinates.model (blockMetric T p.g h) (scaleMat (natCode N) T h h) k h r
    (Γ ⊢[PRAAx] matEq (metricGram W z.motion d d) W d d) →
    (Γ ⊢[PRAAx] matEq (metricGram G (x.chart k h d r) (k+h+(r+r)) d) W d d) →
    (Γ ⊢[PRAAx] differenceIdentity H H U V (z.projected k h d) (t.projected k h d)
      W K (z.constraints k h d) (t.constraints k h d)
      (z.graphFirst t T H V D k h d) (z.graphSecond T H E k h d) d (k+h) (r+r) (r+r)) := by
  intro T H k d r t x G iso gram
  have dual := z.chart.dual_gram (T := T) (t := z.blocks) gram
  let y := z.chart.dualWeighted T z.blocks h d
  have mixed := y.frame_difference (U := U) (V := V) (D := D) (E := E) dual iso step
  obtain ⟨ha,hb,hr⟩ := z.chart.dual_rows T z.motion k h d z.blocks
  obtain ⟨hp,hq,hs⟩ := z.chart.dual_rows T F k h d z.blocks
  dsimp only [y] at mixed
  rw [ha,hb,hr,hp,hq,hs] at mixed
  exact mixed left right

theorem weighted_difference (frame : Γ ⊢[PRAAx] p.weightedFrame z B u w N h)
    (left : Γ ⊢[PRAAx] p.weightedGraph z u N h)
    (right : Γ ⊢[PRAAx] p.weightedGraph (z.changeMotion F coords) u N h)
    (step : Γ ⊢[PRAAx] matEq (matMul z.motion K (u*h) (u*h) (u*h)) F (u*h) (u*h)) :
    let T := basisTraceGram p.E p.C h
    let H := p.metric N h
    let W := traceForm T z.metric u h
    let k := p.g*h
    let d := u*h
    let r := z.blocks*h
    let t := z.changeMotion F coords
    Γ ⊢[PRAAx] differenceIdentity H H (z.traceAction T k h d) (t.traceAction T k h d)
      (z.projected k h d) (t.projected k h d) W K (z.constraints k h d) (t.constraints k h d)
      (z.traceFirst t T H k h d) (z.traceSecond t T H k h d) d (k+h) (r+r) (r+r) := by
  intro T H W k d r t
  dsimp only [weightedFrame,frameGeometry] at frame
  ipra_rcases frame as ⟨_,_,_,_,_,iso,gram,_⟩
  exact graph_difference (p := p) (N := N) (z := z) (coords := coords)
    left.andE₁.andE₂ right.andE₁.andE₂ step iso gram

#print axioms graph_difference
#print axioms weighted_difference

end TraceProgram

end LeanProofs.IPRA.Analysis.PairedDiscriminants
