import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceMotionResidual
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceSourceKernel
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
open RationalIntegralPlane (projection projection_kernel standardColumns)
open RationalIntegralProjection (realizesTarget)
open RationalMatrixAlgebra (matEq identityMat matMul)
open RationalSymmetricFactorization (symmetric positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)}

structure LatticeInputs (n : ℕ) where
  O : PTm n
  E : PTm n
  positiveRows : PTm n
  negativeRows : PTm n
  constraintRows : PTm n

/-- The forward transition pays the index of the second pair.
The reverse transition pays that of the first. -/
def LatticeInputs.frames (s : LatticeInputs n) (mix : Bool) (z : MotionPair n) (r : PairRow n)
    (d : TraceDiagram n) : FrameInputs n :=
  let h := two*r.f
  let a := z.u*h
  let k := z.blocks*h
  let P := projection s.positiveRows s.negativeRows s.constraintRows d.width (d.g*h) h k
  let X := FrameLift.atResidue z.X z.X r.M a
  let Y := FrameLift.atResidue z.Y z.X r.M a
  let F := X.project P d.width a
  let G := Y.project P d.width a
  let p := (z.installWeighted d h).atRow mix r
  let V := if mix then d.V else d.U
  let L := p.side p.left d.U r.N h
  let R := p.side p.right V r.N h
  let input := fun Z (x : Side n) y A B Q =>
    let f := FrameMaps.compute Z (d.g*h) h k x s.E A Q s.O (p.metric r.N h) d.U V
      ((d.g+one)*h) (d.blocks*h) d.width (two*h) a
    f.input Z (d.g*h) h k a x.generators y A B d.width
  ⟨s.O,s.E,P,input z.Y L R.generators F G (Y.quotient X a),
    input z.X R L.generators G F (X.quotient Y a)⟩

def LatticeInputs.attach (s : LatticeInputs n) (mix : Bool) (z : MotionPair n)
    (r : PairRow n) (d : TraceDiagram n) : Attachments n :=
  let h := two*r.f
  let a := z.blocks*h+z.blocks*h
  let p := (z.installWeighted d h).atRow mix r
  let V := if mix then d.V else d.U
  let lift := fun l X U => p.correctionsFor l (z.integralModel X h (identityMat a)) U s.O z.u r.N r.f
  ⟨(s.frames mix z r d).pair z.X z.Y r.M (z.u*h),identityMat a,identityMat a,
    lift d.left z.X d.U,lift d.right z.Y V⟩

namespace MotionPair

def jointMaps (z : MotionPair n) (mix : Bool) (d : TraceDiagram n) (r : PairRow n)
    (s : LatticeInputs n) (X q D i : PTm n) :=
  let h := two*r.f
  let j := d.blocks*h
  let a := z.u*h
  let k := z.blocks*h
  let b := (d.g+one)*h
  let w := (z.weightedFrame h (s.attach mix z r d)).witness X q D i
  let t := z.installWeighted d h
  let V := if mix then d.V else d.U
  let p := t.atRow mix r
  let H := p.metric r.N h
  let J := p.joint h
  let m := t.frames mix r w
  let S := standardColumns (d.g*h) h k a
  let L := p.side p.left d.U r.N h
  let R := p.side p.right V r.N h
  isBlockAlgMat d.E d.a d.blocks d.blocks h d.form ⋏ integerMatrix d.form j ⋏
    isBlockAlgMat d.E d.a d.blocks (d.g+one) h s.O ⋏ symmetric J j ⋏ positivePivots J j ⋏
    integerRect s.E a j ⋏ matEq (matMul m.F s.E d.width a j) L.map d.width j ⋏
    matEq (matMul m.F' s.E d.width a j) R.map d.width j ⋏
    realizesTarget m.F S L.target d.width a k L.generators ⋏
    realizesTarget m.F' S R.target d.width a k R.generators ⋏
    FrameMaps.fits z.Y (d.g*h) h k L s.E m.F m.forward.quotient s.O H d.U V b j d.width (two*h) a ⋏
    FrameMaps.fits z.X (d.g*h) h k R s.E m.F' m.back.quotient s.O H d.U V b j d.width (two*h) a

theorem joint_of_maps {z : MotionPair n} {mix : Bool} {d : TraceDiagram n} {r : PairRow n}
    {s : LatticeInputs n} {X q D i : PTm n}
    (dim : Γ ⊢[PRAAx] z.u ≐ d.g+one+(z.blocks+z.blocks))
    (ok : Γ ⊢[PRAAx] z.jointMaps mix d r s X q D i) :
    let h := two*r.f
    let w := (z.weightedFrame h (s.attach mix z r d)).witness X q D i
    (Γ ⊢[PRAAx] w.pair.reductions r.M (z.u*h)) →
    (Γ ⊢[PRAAx] (z.installWeighted d h).jointEquations mix r w) := by
  intro h w red
  dsimp only [jointMaps] at ok
  ipra_rcases ok as ⟨lin,int,act,sym,pos,ie,l,r',ltar,rtar,fwd,bwd⟩
  have width : Γ ⊢[PRAAx] z.u*h ≐ d.g*h+h+(z.blocks*h+z.blocks*h) := by
    ipra_rw [dim]; ipra_ring
  have kill := projection_kernel s.positiveRows s.negativeRows s.constraintRows d.width width
  have first := FrameMaps.checks width red.andE₂.andE₁ red.andE₂.andE₂.andE₁ kill ltar rtar (FrameMaps.computed fwd)
  have second := FrameMaps.checks width red.andE₁.andE₁ red.andE₁.andE₂.andE₁ kill rtar ltar (FrameMaps.computed bwd)
  exact .andI lin (.andI int (.andI act (.andI sym (.andI pos
    (.andI ie (.andI l (.andI r' (.andI first second))))))))

#print axioms joint_of_maps

end MotionPair
end LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceDiagram
