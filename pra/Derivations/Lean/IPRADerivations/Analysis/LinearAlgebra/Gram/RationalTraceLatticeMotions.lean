import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceFixedIndices
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceStoredSimilarity
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTracePlaneVolume
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceSimilarityTests
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceWeightedRows

/-! # Mixed and diagonal motions on the distinguished plane lattice

The two matrices use a common chart computed from the stored similarity. The rank, number of
hyperbolic pairs and ordinary row values determine the metric. The transport
extends a positive block with a computed correction in the negative coordinate.
It fixes the inclusion columns. Its volume is that of the positive block,
so one volume test supplies both integral inverses. Use the two isotropic blocks
themselves as the generators, with the identity coordinate matrix.
The index of their lattice in its saturation remains in the joint estimate.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceDiagram

open_ipra
open RationalMatrixAlgebra (matEq identityMat subst_matMul subst_identityMat)
open RationalBlockPartitions (subst_upper subst_lower)
open RationalBlockTriangular (subst_zeroMat)
open RationalBlockMatrices (subst_hcatMat subst_blockDiagMat)
open RationalBorderMetric (nonzero_of_abs)
open RationalSplitColumn (unitVolume)
open RationalIntegralPlane (positive_volume positiveAction subst_positiveAction positive_preimage positive_linear
  sourcePair lattice subst_ambient coordinates subst_change middleChange)
open RationalBlockAlgebraDeterminant (isBlockAlgMat isBlockAlgMat_matMul)
open RationalStarAlgebraTraceForm (traceForm basisTraceGram)
open MomentParameters (shared)

variable {n : ℕ} {Γ : List (Fm PTm n)}

structure LatticePair (n : ℕ) where
  blocks : PTm n
  positive : PTm n
  X : PTm n
  Y : PTm n

def LatticePair.motions (v : LatticePair 2) (g : PTm 2) : MotionPair 2 :=
  let h := two*sndT (fstT shared)
  let N := sndT (sndT shared)
  ⟨g+one+(v.blocks+v.blocks),v.blocks,coordinates storedMatrix N g v.blocks h,
    lattice N g v.blocks h,positiveAction v.positive N g v.blocks h,v.X,v.Y⟩

structure FrameMaps (n : ℕ) where
  inclusion : PTm n
  values : PTm n
  coords : PTm n
  image : PTm n
  correction : PTm n
  ambient : PTm n
  difference : PTm n
  test : PTm n

def FrameMaps.input (s : FrameMaps n) (X p h r d : PTm n) : FrameInput n :=
  ⟨⟨s.inclusion,sourcePair X p h r d,r+r,s.values,s.coords,s.image,s.correction⟩,
    s.ambient,s.difference,s.test⟩

structure LatticeInputs (n : ℕ) where
  O : PTm n
  E : PTm n
  projection : PTm n
  forward : FrameMaps n
  back : FrameMaps n
  left : TraceLift.Corrections n
  right : TraceLift.Corrections n

/-- The forward transition pays the index of the second pair.
The reverse transition pays that of the first. -/
def LatticeInputs.frames (s : LatticeInputs n) (z : MotionPair n) (g h : PTm n) : FrameInputs n :=
  let input := fun (f : FrameMaps n) X => f.input X (g*h) h (z.blocks*h) (z.u*h)
  ⟨s.O,s.E,s.projection,input s.forward z.Y,input s.back z.X⟩

def LatticeInputs.attach (s : LatticeInputs n) (z : MotionPair n) (r : PairRow n)
    (g : PTm n) : Attachments n :=
  let h := two*r.f
  let a := z.blocks*h+z.blocks*h
  ⟨(s.frames z g h).pair z.X z.Y r.M (z.u*h),identityMat a,identityMat a,s.left,s.right⟩

namespace MotionPair

def latticeDataAt (z : MotionPair n) (mix : Bool) (d : TraceDiagram n) (r : PairRow n)
    (s : LatticeInputs n) (A X q D i : PTm n) :=
  let h := two*r.f
  let w := (z.weightedFrame h (s.attach z r d.g)).witness X q D i
  let t := z.installWeighted d h
  let p := t.atRow mix r
  let O := (t.frames mix r w).O
  let W := traceForm (basisTraceGram d.E d.C h) z.G z.u h
  let V := if mix then d.V else d.U
  le one d.g ⋏ isBlockAlgMat d.E d.a d.g d.g h A ⋏
    isBlockAlgMat d.E d.a z.u z.u h z.X ⋏ isBlockAlgMat d.E d.a z.u z.u h z.Y ⋏
    unitVolume A (d.g*h) ⋏ sourceForms W z.transport z.X z.Y r.M (z.u*h) ⋏
    p.motionTests d.left (keys r).left w.left w.firstModel d.U O z.u r.N r.f z.X ⋏
    p.motionTests d.right (keys r).right w.right w.secondModel V O z.u r.N r.f z.Y ⋏
    t.jointEquations mix r w

def latticeTests (z : MotionPair n) (d : TraceDiagram n) (r : PairRow n)
    (s : LatticeInputs n) (A X q D i : PTm n) :=
  let b := (d.g+one)*(two*r.f)
  z.latticeDataAt true d r s A X q D i ⋏ (matEq d.U d.V b b ⟶ (r.x.cut.term ≐ zero ⋎ r.y.cut.term ≐ zero))

theorem weighted_data {mix : Bool} {z : MotionPair n} {d : TraceDiagram n} {r : PairRow n}
    {s : LatticeInputs n} {P X q D i A : PTm n}
    (metric : z.G = lattice r.N d.g z.blocks (two*r.f))
    (chart : z.chart = coordinates P r.N d.g z.blocks (two*r.f))
    (transport : z.transport = positiveAction A r.N d.g z.blocks (two*r.f))
    (size : z.u = d.g+one+(z.blocks+z.blocks))
    (hm : Γ ⊢[PRAAx] le one r.M) (hn : Γ ⊢[PRAAx] le one r.N)
    (ord : Γ ⊢[PRAAx] ((z.installWeighted d (two*r.f)).atRow mix r).orderData r.f X q D i)
    (norm : Γ ⊢[PRAAx] RationalCoupled.traceSimilarity d.E d.a d.C P r.N (two*r.f))
    (indices : Γ ⊢[PRAAx] fixedIndices r)
    (tests : Γ ⊢[PRAAx] z.latticeDataAt mix d r s A X q D i) :
    Γ ⊢[PRAAx] d.weightedData mix r ((z.weightedFrame (two*r.f) (s.attach z r d.g)).witness X q D i) := by
  dsimp only [latticeDataAt] at tests
  ipra_rcases tests as ⟨pos,lin,hx,hy,unit,src,left,right,joint⟩
  let w := (z.weightedFrame (two*r.f) (s.attach z r d.g)).witness X q D i
  let p := (z.installWeighted d (two*r.f)).atRow mix r
  have field := (TraceProgram.of_order r.N ord).andE₁
  have dim : Γ ⊢[PRAAx] z.u ≐ d.g+one+(z.blocks+z.blocks) := by rw [size]; exact .eqRefl _
  have alg := field.andE₂.andE₁.andE₁.andE₁
  have pre := positive_preimage (A := A) (N := r.N) (h := two*r.f) dim
  have ext := positive_linear r.N alg pos dim lin
  have vol := positive_volume r.N dim unit
  rw [← transport] at pre ext vol
  have cols := pre (nonzero_of_abs (le_refl one) vol)
  have nw := TraceProgram.lattice_nonsingular (p := p) (G := z.G) (N := r.N)
    (t := z.blocks) metric field pos dim
  have lifts := source_lifts nw vol src
  ipra_rcases (s.frames z d.g (two*r.f)).reductions hm lifts as ⟨red,isoX,isoY⟩
  have l := TraceProgram.weighted_of_similarity (p := p) (z := w.firstModel) (s := w.pair.back)
    (B := A) (A := z.transport) (X := z.X) (P := P) (f := r.f) (N := r.N) (u := z.u)
    metric chart size field pos hn norm rfl transport red.andE₁.andE₁ nw cols
    red.andE₁.andE₂.andE₁ (isBlockAlgMat_matMul alg ext hx) isoX rfl rfl rfl indices.andE₁ left
  have m := TraceProgram.weighted_of_similarity (p := p) (z := w.secondModel) (s := w.pair.forward)
    (B := A) (A := z.transport) (X := z.Y) (P := P) (f := r.f) (N := r.N) (u := z.u)
    metric chart size field pos hn norm rfl transport red.andE₂.andE₁ nw cols
    red.andE₂.andE₂.andE₁ (isBlockAlgMat_matMul alg ext hy) isoY rfl rfl rfl indices.andE₂ right
  exact .andI l (.andI m (.andI red joint))

theorem weighted_tests {z : MotionPair n} {d : TraceDiagram n} {r : PairRow n}
    {s : LatticeInputs n} {P X q D i A : PTm n}
    (metric : z.G = lattice r.N d.g z.blocks (two*r.f))
    (chart : z.chart = coordinates P r.N d.g z.blocks (two*r.f))
    (transport : z.transport = positiveAction A r.N d.g z.blocks (two*r.f))
    (size : z.u = d.g+one+(z.blocks+z.blocks))
    (hm : Γ ⊢[PRAAx] le one r.M) (hn : Γ ⊢[PRAAx] le one r.N)
    (ord : Γ ⊢[PRAAx] ((z.installWeighted d (two*r.f)).atRow true r).orderData r.f X q D i)
    (norm : Γ ⊢[PRAAx] RationalCoupled.traceSimilarity d.E d.a d.C P r.N (two*r.f))
    (indices : Γ ⊢[PRAAx] fixedIndices r)
    (tests : Γ ⊢[PRAAx] z.latticeTests d r s A X q D i) :
    Γ ⊢[PRAAx] z.weightedTests d r (s.attach z r d.g) X q D i := by
  exact .andI (weighted_data metric chart transport size hm hn ord norm indices tests.andE₁) tests.andE₂

end MotionPair

theorem LatticePair.read_metric (v : LatticePair 2) (mix : Bool) (d t : TraceDiagram 2)
    (c : Cut 2) (K : PTm 2) (w u : PTm n) :
    let z := (v.motions d.g).read w u
    let r := (t.output mix c K).read w u
    z.G = lattice r.N (d.read w u).g z.blocks (two*r.f) := by
  intro z r
  change inst2 (lattice (sndT (sndT shared)) d.g v.blocks (two*sndT (fstT shared))) w u =
    lattice (inst2 (sndT (sndT shared)) w u) (inst2 d.g w u) (inst2 v.blocks w u)
      (two*inst2 (sndT (fstT shared)) w u)
  simp [lattice,inst2,subst_ambient,two,one]

theorem LatticePair.read_chart (v : LatticePair 2) (mix : Bool) (d t : TraceDiagram 2)
    (c : Cut 2) (K : PTm 2) (w u : PTm n) :
    let z := (v.motions d.g).read w u
    let r := (t.output mix c K).read w u
    z.chart = coordinates (inst2 storedMatrix w u) r.N (d.read w u).g z.blocks (two*r.f) := by
  intro z r
  change z.chart = coordinates (inst2 storedMatrix w u) (inst2 (sndT (sndT shared)) w u)
    (inst2 d.g w u) (inst2 v.blocks w u) (two*inst2 (sndT (fstT shared)) w u)
  simp [z,MotionPair.read,motions,coordinates,RationalIntegralPlane.rows,RationalIntegralPlane.extend,
    middleChange,inst2,subst_matMul,subst_upper,subst_lower,subst_hcatMat,subst_zeroMat,
    subst_blockDiagMat,subst_identityMat,subst_change,two,one]

theorem LatticePair.read_transport (v : LatticePair 2) (mix : Bool) (d t : TraceDiagram 2)
    (c : Cut 2) (K : PTm 2) (w u : PTm n) :
    let z := (v.motions d.g).read w u
    let r := (t.output mix c K).read w u
    z.transport = positiveAction (inst2 v.positive w u) r.N (d.read w u).g z.blocks (two*r.f) := by
  intro z r
  change z.transport = positiveAction (inst2 v.positive w u) (inst2 (sndT (sndT shared)) w u)
    (inst2 d.g w u) (inst2 v.blocks w u) (two*inst2 (sndT (fstT shared)) w u)
  simp [z,MotionPair.read,motions,inst2,subst_positiveAction,two,one]

theorem LatticePair.read_size (v : LatticePair 2) (d : TraceDiagram 2) (w u : PTm n) :
    let z := (v.motions d.g).read w u
    z.u = (d.read w u).g+one+(z.blocks+z.blocks) := by
  simp [MotionPair.read,motions,TraceDiagram.read,inst2,one]

#print axioms LatticePair.read_transport
#print axioms LatticePair.read_chart
#print axioms MotionPair.weighted_data
#print axioms MotionPair.weighted_tests
#print axioms LatticePair.read_metric

end LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceDiagram
