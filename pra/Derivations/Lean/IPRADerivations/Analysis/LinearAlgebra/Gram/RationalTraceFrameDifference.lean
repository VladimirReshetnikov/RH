import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceFrameModel
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalChartMap
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalGraphFrames

/-! # The pairing difference of two motions in one frame chart -/

set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.FrameModel

open_ipra
open GaussianRationalRowIndependence (transpose)
open RationalBlockMatrices (blockDiagMat)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub)
open RationalMetricGraph (represents of_lift)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalSelectedTests (forms)

variable {n : ℕ} {Γ : List (Fm PTm n)} {z : FrameModel n}
variable {J C p h d N cap cap' B B' u u' F K coords : PTm n}

def projected (z : FrameModel n) (p h d : PTm n) :=
  z.chart.exchangeWith (z.chart.compose z.motion p h d (z.blocks*h)) p h d

def constraints (z : FrameModel n) (p h d : PTm n) :=
  let r := z.blocks*h
  z.chart.system (z.chart.compose z.motion p h d r) r r d

def action (z : FrameModel n) (p h d : PTm n) :=
  z.chart.transform z.motion p h d (z.blocks*h)

def changeMotion (z : FrameModel n) (F coords : PTm n) :=
  {z with motion := F, coords := coords}

theorem graph_eq (nz : Γ ⊢[PRAAx] nonzero (determinant (blockDiagMat J C p h) (p+h)))
    (ok : Γ ⊢[PRAAx] z.checksAt B J C p h d u N cap) :
    let H := blockDiagMat J C p h
    let r := z.blocks*h
    let x := z.chart
    let y := x.compose z.motion p h d r
    Γ ⊢[PRAAx] represents H H (z.action p h d) (x.residual H z.motion p h d r)
      (z.projected p h d) (y.exchangeWith x p h d) (z.constraints p h d) (p+h) d (r+r) := by
  dsimp only [checksAt] at ok
  ipra_rcases ok as ⟨dim,_,ng,_,iso,gram,_,_,_,prod,_⟩
  have sec := z.chart.chart_section dim gram ng nz iso prod
  exact of_lift (z.chart.frame_balance gram iso) nz (matEq_refl _ _ _) sec.andE₂.andE₂ sec.andE₂.andE₁

def firstCorrection (z t : FrameModel n) (H p h d : PTm n) :=
  let r := z.blocks*h
  let b := p+h
  let x := z.chart
  let w := x.compose t.motion p h d r
  let L := x.multiplier w r r d
  let D := x.residual H z.motion p h d r
  matSub L (matMul (forms H D b (r+r)) (matMul (t.action p h d) (t.projected p h d) b b d)
    (r+r) b d) (r+r) d

def secondCorrection (z t : FrameModel n) (H p h d : PTm n) :=
  let r := z.blocks*h
  let b := p+h
  let x := z.chart
  let y := x.compose z.motion p h d r
  let T := transpose (x.multiplier y r r d) (r+r) d
  let E := x.residual H t.motion p h d r
  matSub T (matMul (forms H (y.exchangeWith x p h d) b d) E d b (r+r)) d (r+r)

theorem difference (nz : Γ ⊢[PRAAx] nonzero (determinant (blockDiagMat J C p h) (p+h)))
    (left : Γ ⊢[PRAAx] z.checksAt B J C p h d u N cap)
    (right : Γ ⊢[PRAAx] (z.changeMotion F coords).checksAt B' J C p h d u' N cap')
    (step : Γ ⊢[PRAAx] matEq (matMul z.motion K d d d) F d d) :
    let t := z.changeMotion F coords
    let H := blockDiagMat J C p h
    let r := z.blocks*h
    Γ ⊢[PRAAx] differenceIdentity H H (z.action p h d) (t.action p h d) (z.projected p h d)
      (t.projected p h d) z.metric K (z.constraints p h d) (t.constraints p h d)
      (z.firstCorrection t H p h d) (z.secondCorrection t H p h d) d (p+h) (r+r) (r+r) := by
  have a := graph_eq nz left
  have b := graph_eq nz right
  dsimp only [checksAt] at left
  ipra_rcases left as ⟨_,_,_,_,iso,gram,_⟩
  exact z.chart.frame_difference gram iso step a.andE₂ b.andE₂

#print axioms graph_eq
#print axioms difference

end LeanProofs.IPRA.Analysis.PairedDiscriminants.FrameModel
