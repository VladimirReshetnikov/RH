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
open RationalIntegralPlane (retain retainedForm subst_retain subst_retainedForm)
open RationalLocalInversion (subst_scaleMat)
open RationalMatrixAlgebra (subst_matMul)
open RationalMetricGraph (Coordinates subst_reader)
open RationalSelectedTests (readRows)

variable {n : ℕ}

def withTests (z : MotionPair 2) (d : TraceDiagram 2) :=
  let h := two*sndT (fstT shared)
  let N := sndT (sndT shared)
  let values := fun X => (z.integralModel X h zero).testValues d.g z.u h N
  let k := monus d.g one*h
  let W := retain k h (z.blocks*h+z.blocks*h)
  {d with
    blocks := d.g, form := retainedForm N k h, width := z.blocks*h,
    left := {d.left with R := values z.X, W := W}, right := {d.right with R := values z.Y, W := W}}

def hasTests (z : MotionPair n) (d : TraceDiagram n) (r : PairRow n) : Prop :=
  let h := two*r.f
  let values := fun X => (z.integralModel X h zero).testValues d.g z.u h r.N
  let k := monus d.g one*h
  d.left.R = values z.X ∧ d.right.R = values z.Y ∧ d.left.W = d.right.W ∧
    d.left.W = retain k h (z.blocks*h+z.blocks*h) ∧ d.blocks = d.g ∧
    d.form = retainedForm r.N k h ∧ d.width = z.blocks*h

private theorem read_values (z : FrameModel 2) (g m h N : PTm 2) (w u : PTm n) :
    inst2 (z.testValues g m h N) w u =
      (readFrame z w u).testValues (inst2 g w u) (inst2 m w u) (inst2 h w u) (inst2 N w u) := by
  simp [FrameModel.testValues,FrameModel.scaledReader,readRows,readFrame,FrameModel.projected,
    FrameModel.reversed,Coordinates.exchangeWith,Coordinates.compose,inst2,one,
    subst_vcatMat,subst_matMul,subst_scaleMat,subst_natCode,subst_reader]

theorem read_tests (z : MotionPair 2) (mix : Bool) (d t : TraceDiagram 2)
    (c : Cut 2) (K : PTm 2) (w u : PTm n) :
    let base := ((z.withTests d).limited c K z.u).prepared c K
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
  have width : inst2 (z.blocks*h) w u = inst2 z.blocks w u*(two*r.f) := by
    rw [←dim]
    simp [inst2]
  exact ⟨eq z.X,eq z.Y,Eq.refl (inst2 W w u),keep,Eq.refl (inst2 d.g w u),form,width⟩

#print axioms read_tests

end LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceDiagram.MotionPair
