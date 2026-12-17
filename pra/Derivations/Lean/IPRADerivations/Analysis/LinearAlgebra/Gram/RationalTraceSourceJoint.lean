import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceStoredTests
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceTransitionWidths
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceConstraintProjection
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceKernelEmbedding
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceKernelProjection
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceGraphSource
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceGraphProgram
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceSourceLifts
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceSourceCorrection
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceWeightedRows

/-! # Joint frame equations from one common projection

Both lifts use the same projection, which vanishes on the fixed
isotropic columns. The two projected images choose their own integral generators
and expansion matrices within the prescribed widths. A kernel image test
computes the five correction and coordinate matrices in each direction. -/

set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceDiagram

open_ipra
open RationalBlockAlgebraDeterminant (isBlockAlgMat)
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalIntegralBlocks (integerRect)
open RationalIntegralPlane (insertPositive insert_dimensions retractPositive jointProjection joint_kernel coordinates standardColumns)
open RationalIntegralProjection (rank)
open RationalMatrixAlgebra (matEq identityMat matMul)
open RationalSymmetricFactorization (symmetric positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace MotionPair

/-- The forward transition pays the index of the second pair.
The reverse transition pays that of the first. -/
def latticeFrames (z : MotionPair n) (mix : Bool) (r : PairRow n)
    (d : TraceDiagram n) (B₀ : PTm n) : FrameInputs n :=
  let h := two*r.f
  let O := retractPositive B₀ (monus d.g one*h) h
  let E := insertPositive r.N (monus d.g one*h) h (z.blocks*h+z.blocks*h)
  let a := z.u*h
  let k := z.blocks*h
  let P := jointProjection z.chart k h a
  let X := FrameLift.atResidue z.X z.X r.M a
  let Y := FrameLift.atResidue z.Y z.X r.M a
  let F := X.project P d.width a
  let G := Y.project P d.width a
  let p := (z.installGraphs d h).atRow mix r
  let V := if mix then d.V else d.U
  let L := p.side p.left d.U r.N h
  let R := p.side p.right V r.N h
  let input := fun Z (x : Side n) y A B Q =>
    let f := FrameMaps.compute Z (d.g*h) h k x E A Q O (p.metric r.N h) d.U V
      ((d.g+one)*h) (d.blocks*h) d.width (two*h) a
    f.input Z (d.g*h) h k a x.generators y A B d.width
  ⟨O,E,P,input z.Y L R.generators F G (Y.quotient X a),
    input z.X R L.generators G F (X.quotient Y a)⟩

def attachments (z : MotionPair n) (mix : Bool)
    (r : PairRow n) (d : TraceDiagram n) (B₀ : PTm n) : Attachments n :=
  let h := two*r.f
  let O := retractPositive B₀ (monus d.g one*h) h
  let a := z.blocks*h+z.blocks*h
  let p := (z.installGraphs d h).atRow mix r
  let V := if mix then d.V else d.U
  let lift := fun l X U => p.graphCorrections l (z.integralModel X h (identityMat a)) X U O z.u r.N r.f
  ⟨(z.latticeFrames mix r d B₀).pair z.X z.Y r.M (z.u*h),identityMat a,identityMat a,
    lift d.left z.X d.U,lift d.right z.Y V⟩

def jointRanks (z : MotionPair n) (d : TraceDiagram n) (r : PairRow n) :=
  let h := two*r.f
  let a := z.u*h
  let k := z.blocks*h
  let S := standardColumns (d.g*h) h k a
  let P := jointProjection z.chart k h a
  let test := fun X m => le (rank (matMul (matMul P X d.width a a) S d.width a k) d.width k) m
  test z.X d.left.m ⋏ test z.Y d.right.m

def cellRanks (z : MotionPair n) (d : TraceDiagram n) (r : PairRow n) :=
  let h := two*r.f
  le (z.imageCount d.g h z.X) (two*r.x.cut.rank*r.f) ⋏
    le (z.imageCount d.g h z.Y) (two*r.y.cut.rank*r.f)

theorem ranks_of_cells {z : MotionPair n} {d : TraceDiagram n} {r : PairRow n}
    (width : d.width = z.blocks*(two*r.f)+two*r.f)
    (counts : z.hasCounts d r)
    (ok : Γ ⊢[PRAAx] z.cellRanks d r) :
    Γ ⊢[PRAAx] z.jointRanks d r := by
  obtain ⟨l,k⟩ := counts
  have left := TraceLift.image_width ok.andE₁
  have right := TraceLift.image_width ok.andE₂
  unfold jointRanks
  rw [width,l,k]
  exact .andI (le_congr (.eqRefl _) left.eqSymm (le_refl _))
    (le_congr (.eqRefl _) right.eqSymm (le_refl _))

#print axioms ranks_of_cells

def jointMaps (z : MotionPair n) (mix : Bool) (d : TraceDiagram n) (r : PairRow n)
    (B₀ X q D i : PTm n) :=
  let h := two*r.f
  let O := retractPositive B₀ (monus d.g one*h) h
  let j := d.blocks*h
  let E := insertPositive r.N (monus d.g one*h) h (z.blocks*h+z.blocks*h)
  let a := z.u*h
  let k := z.blocks*h
  let b := (d.g+one)*h
  let w := (z.weightedFrame h (z.attachments mix r d B₀)).witness X q D i
  let t := z.installGraphs d h
  let V := if mix then d.V else d.U
  let p := t.atRow mix r
  let H := p.metric r.N h
  let m := t.frames mix r w
  let S := standardColumns (d.g*h) h k a
  let L := p.side p.left d.U r.N h
  let R := p.side p.right V r.N h
  le (rank (matMul m.F S d.width a k) d.width k) L.generators ⋏
    le (rank (matMul m.F' S d.width a k) d.width k) R.generators ⋏
    FrameMaps.fits z.Y (d.g*h) h k L E m.F m.forward.quotient O H d.U V b j d.width (two*h) a ⋏
    FrameMaps.fits z.X (d.g*h) h k R E m.F' m.back.quotient O H d.U V b j d.width (two*h) a

theorem joint_of_maps {z : MotionPair n} {mix : Bool} {d : TraceDiagram n} {r : PairRow n}
    {B₀ X q D i : PTm n}
    (dim : Γ ⊢[PRAAx] z.u ≐ d.g+one+(z.blocks+z.blocks))
    (posG : Γ ⊢[PRAAx] le one d.g) (blocks : d.blocks = d.g)
    (widthEq : d.width = z.blocks*(two*r.f)+two*r.f)
    (chartEq : z.chart = coordinates B₀ r.N d.g z.blocks (two*r.f))
    (images : z.hasImages d r)
    (ok : Γ ⊢[PRAAx] z.jointMaps mix d r B₀ X q D i) :
    let h := two*r.f
    let O := retractPositive B₀ (monus d.g one*h) h
    let w := (z.weightedFrame h (z.attachments mix r d B₀)).witness X q D i
    let j := d.blocks*h
    let J := ((z.installGraphs d h).atRow mix r).joint h
    (Γ ⊢[PRAAx] isBlockAlgMat d.E d.a d.blocks d.blocks h d.form ⋏ integerMatrix d.form j ⋏
      isBlockAlgMat d.E d.a d.blocks (d.g+one) h O ⋏ symmetric J j ⋏ positivePivots J j) →
    (Γ ⊢[PRAAx] w.pair.reductions r.M (z.u*h)) →
    (Γ ⊢[PRAAx] (z.installGraphs d h).jointEquations mix r w) := by
  intro h O w j J chart red
  ipra_rcases chart as ⟨lin,int,act,sym,pos⟩
  dsimp only [jointMaps] at ok
  have ie : Γ ⊢[PRAAx] integerRect (insertPositive r.N (monus d.g one*h) h
      (z.blocks*h+z.blocks*h)) (z.u*h) (d.blocks*h) := by
    rw [blocks]
    exact insert_dimensions r.N posG dim
  ipra_rcases ok as ⟨left,right,fwd,bwd⟩
  obtain ⟨⟨lg,ly⟩,⟨rg,ry⟩⟩ := images
  ipra_rcases RationalIntegralPlane.computed_images lg ly left as ⟨l,ltar⟩
  ipra_rcases RationalIntegralPlane.computed_images rg ry right as ⟨r',rtar⟩
  have width : Γ ⊢[PRAAx] z.u*h ≐ d.g*h+h+(z.blocks*h+z.blocks*h) := by
    ipra_rw [dim]; ipra_ring
  have kill : Γ ⊢[PRAAx] matEq (matMul (jointProjection z.chart (z.blocks*h) h (z.u*h))
      (standardColumns (d.g*h) h (z.blocks*h) (z.u*h)) d.width (z.u*h) (z.blocks*h))
      (RationalBlockTriangular.zeroMat d.width (z.blocks*h)) d.width (z.blocks*h) := by
    rw [chartEq,widthEq]
    exact joint_kernel _ width
  let p := (z.installGraphs d h).atRow mix r
  let L := p.side p.left d.U r.N h
  let R := p.side p.right (if mix then d.V else d.U) r.N h
  have first := FrameMaps.checks (x := L) (y := R) width red.andE₂.andE₁ red.andE₂.andE₂.andE₁ kill ltar rtar (FrameMaps.computed fwd)
  have second := FrameMaps.checks (x := R) (y := L) width red.andE₁.andE₁ red.andE₁.andE₂.andE₁ kill rtar ltar (FrameMaps.computed bwd)
  exact .andI lin (.andI int (.andI act (.andI sym (.andI pos
    (.andI ie (.andI l (.andI r' (.andI first second))))))))

#print axioms joint_of_maps

end MotionPair
end LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceDiagram
