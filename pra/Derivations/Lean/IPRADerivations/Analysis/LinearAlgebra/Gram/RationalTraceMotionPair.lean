import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceDiagramCommonRows
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceDiagramSlice

/-! # Transport two frame lifts to a common coordinate chart -/

set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 14000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceDiagram

open_ipra
open RationalBlockAlgebraDeterminant (isBlockAlgMat)
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalMatrixAlgebra
open RationalMetricGraph (Coordinates)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalSplitColumn (transition transition_right)
open RationalStarAlgebraTraceForm (traceForm basisTraceGram)

/-- The two matrices act on the same columns. A single change of coordinates
takes their images back to the domain of the chart. -/
structure MotionPair (n : ℕ) where
  u : PTm n
  blocks : PTm n
  chart : Coordinates n
  G : PTm n
  transport : PTm n
  X : PTm n
  Y : PTm n

/-- Additional data for a retained pair. The matrices of the frame lifts
come from the same program as the two chart motions. -/
structure Attachments (n : ℕ) where
  pair : FramePair n
  first : PTm n
  second : PTm n
  left : TraceLift.Corrections n
  right : TraceLift.Corrections n

namespace MotionPair

variable {n : ℕ} {Γ : List (Fm PTm n)}

def motion (z : MotionPair n) (A h : PTm n) :=
  let d := z.u*h
  matMul z.transport A d d d

def model (z : MotionPair n) (d : TraceDiagram n) (A h cols : PTm n) : FrameModel n :=
  let H := traceForm (basisTraceGram d.E d.C h) z.G z.u h
  ⟨z.chart, H, z.motion A h, z.blocks, cols⟩

def common (z : MotionPair n) (d : TraceDiagram n) (h : PTm n) (s : Attachments n) : CommonFrame n :=
  let pair := {s.pair with left := {s.pair.left with matrix := z.X},
                           right := {s.pair.right with matrix := z.Y}}
  ⟨z.u, z.G, pair, z.model d z.X h s.first, z.motion z.Y h, s.second, s.left, s.right⟩

/-- Coordinates of individual integral columns are only used in the row proofs.
The chart maps depend on the ambient coordinates and motions alone. -/
def install (z : MotionPair n) (d : TraceDiagram n) (h : PTm n) :=
  d.withCharts (z.model d z.X h zero) (z.model d z.Y h zero) z.u h

theorem transported {X a : PTm n} (T Y : PTm n) (nz : Γ ⊢[PRAAx] nonzero (determinant X a)) :
    Γ ⊢[PRAAx] matEq (matMul (matMul T X a a a) (transition X Y a) a a a)
      (matMul T Y a a a) a a :=
  matEq_trans (matMul_assoc _ _ _ a a a a) (matMul_congr_right T a a a (transition_right Y nz))

def tests (z : MotionPair n) (d : TraceDiagram n) (r : PairRow n)
    (s : Attachments n) (X q D i : PTm n) :=
  let h := two*r.f
  let b := (d.g+one)*h
  let c := z.common d h s
  d.sliceTests true r (c.witness X q D i) ⋏
    isBlockAlgMat d.E d.a z.u z.u h z.G ⋏ integerMatrix z.G (z.u*h) ⋏
    (matEq d.U d.V b b ⟶ (r.x.cut.term ≐ zero ⋎ r.y.cut.term ≐ zero))

theorem common_of_tests {z : MotionPair n} {d : TraceDiagram n} {r : PairRow n}
    {s : Attachments n} {X q D i : PTm n} (hn : Γ ⊢[PRAAx] le one r.N)
    (fit : Γ ⊢[PRAAx] d.fits r z.u)
    (ok : Γ ⊢[PRAAx] z.tests d r s X q D i) :
    let h := two*r.f
    let p := z.install d h
    let c := z.common d h s
    (Γ ⊢[PRAAx] (p.atRow true r).orderData r.f X q D i) →
    (Γ ⊢[PRAAx] p.latticeData true r (c.witness X q D i) ⋏ p.commonComparison r c X q D i) := by
  intro h p c ord
  dsimp only [tests] at ok
  ipra_rcases ok as ⟨both,lin,ig,off⟩
  have geo := lattice_of_slices hn fit both (TraceProgram.of_order r.N ord).andE₁
  have dl := fit.andE₁.andE₁
  have dr := fit.andE₂.andE₁
  have joint := both.andE₂.andE₂
  dsimp only [jointData] at joint
  ipra_rcases joint as ⟨_,_,_,_,_,pair⟩
  have step := transported z.transport z.Y pair.andE₁.andE₁
  have left := d.left.chart_maps c.base d.g z.u h dl
  have right := d.right.chart_maps (z.model d z.Y h s.second) d.g z.u h dr
  refine .andI geo ?_
  exact .andI dl (.andI dr (.andI (.eqRefl _) (.andI (.eqRefl _) (.andI lin (.andI ig
    (.andI step (.andI (matEq_refl _ _ _) (.andI left (.andI right off)))))))))

#print axioms common_of_tests

end MotionPair

end LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceDiagram
