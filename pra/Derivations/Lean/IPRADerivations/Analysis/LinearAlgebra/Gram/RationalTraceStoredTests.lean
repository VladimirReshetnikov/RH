import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceFrameImages
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceJointProjection
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceKernelProjection
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceNegativeTests
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceWeightedRows

/-! # Install the moving test rows and a shared projection before the scan -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceDiagram.MotionPair

open_ipra
open GaussianRationalSyntheticBounds (subst_natCode)
open MomentParameters (shared)
open RationalBlockMatrices (subst_vcatMat)
open RationalIntegralPlane (jointProjection positiveImage frameImage subst_positiveImage subst_frameImage
  retain retainedForm subst_retain subst_retainedForm)
open RationalLocalInversion (subst_scaleMat)
open RationalMatrixAlgebra (matMul subst_matMul)
open RationalIntegralPlane (standardColumns subst_standardColumns)
open RationalIntegralProjection (rank subst_rank)
open RationalMetricGraph (Coordinates subst_reader)
open RationalSelectedTests (readRows)

variable {n : ℕ}

def hasImages (z : MotionPair n) (d : TraceDiagram n) (r : PairRow n) : Prop :=
  let h := two*r.f
  let C := jointProjection z.chart (z.blocks*h) h (z.u*h)
  let check := fun (l : TraceLift n) X =>
    l.G = positiveImage C X r.N d.g z.blocks h (z.u*h) (d.blocks*h) d.width ∧
    l.Y = frameImage C X d.g z.blocks h (z.u*h) d.width l.m
  check d.left z.X ∧ check d.right z.Y

/-- Choose the generator count before clipping to the cell allowance. -/
def imageCount (z : MotionPair n) (g h X : PTm n) :=
  let a := z.u*h
  let k := z.blocks*h
  let C := jointProjection z.chart k h a
  rank (matMul (matMul C X (k+h) a a) (standardColumns (g*h) h k a) (k+h) a k) (k+h) k

def counted (z : MotionPair 2) (d : TraceDiagram 2) (h : PTm 2) :=
  {d with
    left := {d.left with m := z.imageCount d.g h z.X}
    right := {d.right with m := z.imageCount d.g h z.Y}}

def withTests (z : MotionPair 2) (d : TraceDiagram 2) (c : Cut 2) (K : PTm 2) :=
  let h := two*sndT (fstT shared)
  let N := sndT (sndT shared)
  let values := fun X => (z.integralModel X h zero).testValues d.g z.u h N
  let k := monus d.g one*h
  let W := retain k h (z.blocks*h+z.blocks*h)
  let C := jointProjection z.chart (z.blocks*h) h (z.u*h)
  let lim := (z.counted d h).limited c K z.u
  let install := fun (l : TraceLift 2) X m =>
    {l with
      R := values X, W := W
      G := positiveImage C X N d.g z.blocks h (z.u*h) (d.g*h) (z.blocks*h+h)
      Y := frameImage C X d.g z.blocks h (z.u*h) (z.blocks*h+h) m}
  {d with
    blocks := d.g, form := retainedForm N k h, width := z.blocks*h+h,
    left := install (z.counted d h).left z.X lim.left.m,
    right := install (z.counted d h).right z.Y lim.right.m}

def hasCounts (z : MotionPair n) (d : TraceDiagram n) (r : PairRow n) : Prop :=
  let h := two*r.f
  let check := fun (l : TraceLift n) X j =>
    l.m = TraceLift.firstWidth (z.imageCount d.g h X) (z.u*h) (two*j*r.f)
  check d.left z.X r.x.cut.rank ∧ check d.right z.Y r.y.cut.rank

def hasTests (z : MotionPair n) (d : TraceDiagram n) (r : PairRow n) : Prop :=
  let h := two*r.f
  let values := fun X => (z.integralModel X h zero).testValues d.g z.u h r.N
  let k := monus d.g one*h
  d.left.R = values z.X ∧ d.right.R = values z.Y ∧ d.left.W = d.right.W ∧
    d.left.W = retain k h (z.blocks*h+z.blocks*h) ∧ d.blocks = d.g ∧
    d.form = retainedForm r.N k h ∧ d.width = z.blocks*h+h ∧ z.hasCounts d r ∧ z.hasImages d r

private theorem read_values (z : FrameModel 2) (g m h N : PTm 2) (w u : PTm n) :
    inst2 (z.testValues g m h N) w u =
      (readFrame z w u).testValues (inst2 g w u) (inst2 m w u) (inst2 h w u) (inst2 N w u) := by
  simp [FrameModel.testValues,FrameModel.scaledReader,readRows,readFrame,FrameModel.projected,
    FrameModel.reversed,Coordinates.exchangeWith,Coordinates.compose,inst2,one,
    subst_vcatMat,subst_matMul,subst_scaleMat,subst_natCode,subst_reader]

private theorem read_count (z : MotionPair 2) (g X j : PTm 2) (w u : PTm n) :
    let f := sndT (fstT shared)
    let h := two*f
    inst2 (TraceLift.firstWidth (z.imageCount g h X) (z.u*h) (two*j*f)) w u =
      TraceLift.firstWidth ((z.read w u).imageCount (inst2 g w u) (two*inst2 f w u) (inst2 X w u))
        ((z.read w u).u*(two*inst2 f w u)) (two*inst2 j w u*inst2 f w u) := by
  simp [imageCount,read,jointProjection,inst2,two,one,TraceLift.subst_firstWidth,subst_rank,
    subst_standardColumns,subst_matMul,subst_vcatMat]

theorem read_tests (z : MotionPair 2) (mix : Bool) (d t : TraceDiagram 2)
    (c : Cut 2) (K : PTm 2) (w u : PTm n) :
    let base := ((z.withTests d c K).limited c K z.u).prepared c K
    let r := (t.output mix c K).read w u
    (z.read w u).hasTests (base.read w u) r := by
  intro base r
  let h := two*sndT (fstT shared)
  let N := sndT (sndT shared)
  have dim : inst2 h w u = two*r.f := by
    change inst2 (two*sndT (fstT shared)) w u = two*inst2 (sndT (fstT shared)) w u
    simp [inst2,two,one]
  have eq (X : PTm 2) : inst2 ((z.integralModel X h zero).testValues d.g z.u h N) w u =
      ((z.read w u).integralModel (inst2 X w u) (two*r.f) zero).testValues
        (inst2 d.g w u) (inst2 z.u w u) (two*r.f) r.N := by
    rw [read_values,read_integral_model]
    rw [dim]
    rfl
  let k := monus d.g one*h
  let W := retain k h (z.blocks*h+z.blocks*h)
  have keep : inst2 W w u = retain (monus (inst2 d.g w u) one*(two*r.f)) (two*r.f)
      (inst2 z.blocks w u*(two*r.f)+inst2 z.blocks w u*(two*r.f)) := by
    rw [←dim]
    simp [W,k,inst2,subst_retain,one]
  have form : inst2 (retainedForm N k h) w u =
      retainedForm (inst2 N w u) (monus (inst2 d.g w u) one*(two*r.f)) (two*r.f) := by
    rw [←dim]
    simp [k,inst2,subst_retainedForm,one]
  have width : inst2 (z.blocks*h+h) w u = inst2 z.blocks w u*(two*r.f)+two*r.f := by
    rw [←dim]
    simp [inst2]
  let C := jointProjection z.chart (z.blocks*h) h (z.u*h)
  let get := fun a => inst2 a w u
  have pos (X : PTm 2) : get (positiveImage C X N d.g z.blocks h (z.u*h) (d.g*h) (z.blocks*h+h)) =
      positiveImage (get C) (get X) (get N) (get d.g) (get z.blocks) (two*r.f)
        (get z.u*(two*r.f)) (get d.g*(two*r.f)) (get (z.blocks*h+h)) := by
    rw [←dim]
    simp [get,inst2,subst_positiveImage]
  have frame (X m : PTm 2) : get (frameImage C X d.g z.blocks h (z.u*h) (z.blocks*h+h) m) =
      frameImage (get C) (get X) (get d.g) (get z.blocks) (two*r.f)
        (get z.u*(two*r.f)) (get (z.blocks*h+h)) (get m) := by
    rw [←dim]
    simp [get,inst2,subst_frameImage]
  let lim := (z.counted d h).limited c K z.u
  have joint : get C = jointProjection (z.read w u).chart ((z.read w u).blocks*(two*r.f))
      (two*r.f) ((z.read w u).u*(two*r.f)) := by
    rw [←dim]
    simp [get,C,jointProjection,read,inst2,subst_vcatMat]
  simp only [joint] at pos frame
  exact ⟨eq z.X,eq z.Y,Eq.refl (get W),keep,Eq.refl (get d.g),form,width,
    ⟨read_count z d.g z.X (d.inputs c K).left.rank w u,
      read_count z d.g z.Y (d.inputs c K).right.rank w u⟩,
    ⟨pos z.X,frame z.X lim.left.m⟩,⟨pos z.Y,frame z.Y lim.right.m⟩⟩

#print axioms read_tests

end LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceDiagram.MotionPair
