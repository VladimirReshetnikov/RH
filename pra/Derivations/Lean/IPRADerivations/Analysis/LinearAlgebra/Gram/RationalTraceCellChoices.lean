import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceSelectedRank
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceSharedCell
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceLatticeMotions

/-! # Independently select the two mixed cells

Only a pair of full products needs a test on equal actions. A shared
cell already has zero term. The common source forms give the integral
inverses, the reductions and the two transported isometries. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 28000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants

open_ipra
open RationalBlockAlgebraDeterminant (isBlockAlgMat isBlockAlgMat_matMul)
open RationalBorderMetric (nonzero_of_abs)
open RationalCoupled (realPart)
open RationalIntegralPlane
open RationalMatrixAlgebra (matEq matMul)
open RationalSplitColumn (unitVolume)
open RationalStarAlgebraTraceForm (traceForm basisTraceGram)

variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace TraceProgram

def cellCase (p : TraceProgram n) (Γ : List (Fm PTm n)) (x : CutData n) (z : FrameModel n)
    (V u N f X : PTm n) : Prop :=
  (Γ ⊢[PRAAx] p.fullCell x z V u N f X) ∨ (Γ ⊢[PRAAx] p.sharedCell x z V u N f X)

theorem CellSource.ready {p : TraceProgram n} {z : FrameModel n} {s : FrameInput n}
    {l : TraceLift n} {x : CutData n} {P A u N f X J i V : PTm n}
    (a : p.CellSource Γ l x z s P A u N f X J i)
    (choice : p.cellCase Γ x z V u N f X) :
    let h := two*f
    let O := retractPositive P (monus p.g one*h) h
    p.sectionReady Γ l x z V O u N f X (sourceIndex X p.g z.blocks u h) ∧
      ((Γ ⊢[PRAAx] p.fullCell x z V u N f X) ∨ (Γ ⊢[PRAAx] x.term ≐ zero)) := by
  rcases choice with full | shared
  · exact ⟨a.full_ready full, .inl full⟩
  obtain ⟨ready,term⟩ := a.shared_ready shared
  exact ⟨ready, .inr term⟩

end TraceProgram

namespace TraceDiagram.MotionPair

variable {z : MotionPair n} {d : TraceDiagram n} {r : PairRow n} {P A X q D i : PTm n}

def sourceGeometry (z : MotionPair n) (d : TraceDiagram n) (r : PairRow n) (A : PTm n) :=
  let h := two*r.f
  let W := traceForm (basisTraceGram d.E d.C h) z.G z.u h
  le one d.g ⋏ isBlockAlgMat d.E d.a d.g d.g h A ⋏
    isBlockAlgMat d.E d.a z.u z.u h z.X ⋏ isBlockAlgMat d.E d.a z.u z.u h z.Y ⋏
    unitVolume A (d.g*h) ⋏ sourceForms W z.transport z.X z.Y r.M (z.u*h)

open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)

theorem with_sources {goal : Fm PTm n} (L R : PTm n)
    (metric : z.G = lattice r.N d.g z.blocks (two*r.f))
    (chart : z.chart = coordinates P r.N d.g z.blocks (two*r.f))
    (transport : z.transport = positiveAction A r.N d.g z.blocks (two*r.f))
    (size : z.u = d.g+one+(z.blocks+z.blocks))
    (values : z.hasTests d r)
    (pos : Γ ⊢[PRAAx] TraceProgram.positive r)
    (fit : Γ ⊢[PRAAx] d.fits r z.u)
    (indices : Γ ⊢[PRAAx] fixedIndices r)
    (norm : Γ ⊢[PRAAx] RationalCoupled.traceSimilarity d.E d.a d.C P r.N (two*r.f))
    (geometry : Γ ⊢[PRAAx] z.sourceGeometry d r A) :
    let h := two*r.f
    let base := z.selectActions d L R h
    let t := z.installSections base L R h
    let p := t.atRow true r
    let y := z.sourceModel z.X h
    let v := z.sourceModel z.Y h
    let s := z.latticeFrames true r base P
    (Γ ⊢[PRAAx] p.orderData r.f X q D i ⋏ t.scales r.f ⋏ t.weights r) →
    (p.CellSource Γ d.left (keys r).left y s.back P A z.u r.N r.f z.X (realPart p.C h) i →
    p.CellSource Γ d.right (keys r).right v s.forward P A z.u r.N r.f z.Y (realPart p.C h) i →
    (Γ ⊢[PRAAx] nonzero (determinant z.transport (z.u*h))) →
    (Γ ⊢[PRAAx] (s.pair z.X z.Y r.M (z.u*h)).reductions r.M (z.u*h)) →
      (Γ ⊢[PRAAx] goal)) → (Γ ⊢[PRAAx] goal) := by
  intro h base t p y v s data finish
  dsimp only [sourceGeometry] at geometry
  ipra_rcases geometry as ⟨rank,lin,hx,hy,unit,src⟩
  ipra_rcases data as ⟨ord,scales,weights⟩
  ipra_rcases TraceProgram.of_order r.N ord as ⟨field,top,real⟩
  have dim : Γ ⊢[PRAAx] z.u ≐ d.g+one+(z.blocks+z.blocks) := by rw [size]; exact .eqRefl _
  have alg := field.andE₂.andE₁.andE₁.andE₁
  have ext := positive_linear r.N alg rank dim lin
  have vol := positive_volume r.N dim unit
  have pre := positive_preimage (A := A) (N := r.N) (h := h) dim (nonzero_of_abs (le_refl one) vol)
  rw [← transport] at ext vol
  have nz := nonzero_of_abs (le_refl one) vol
  have nw := TraceProgram.lattice_nonsingular (p := p) (G := z.G) (N := r.N)
    (t := z.blocks) metric field rank dim
  have lifts := source_lifts nw vol src
  ipra_rcases s.reductions pos.andE₂.andE₁ lifts as ⟨red,isoX,isoY⟩
  have lx := isBlockAlgMat_matMul alg ext hx
  have ly := isBlockAlgMat_matMul alg ext hy
  have hf := pos.andE₁
  have hn := pos.andE₂.andE₂
  have moved (Y : PTm n) := congrArg (fun M => matMul M Y (z.u*h) (z.u*h) (z.u*h)) transport
  have a : p.CellSource Γ d.left (keys r).left y s.back P A z.u r.N r.f z.X (realPart p.C h) i := by
    obtain ⟨test,_,_,keep,blocks,form,width,counts,images⟩ := values
    exact ⟨hf,hn,rank,field,top,real,norm,metric,chart,size,moved z.X,pre,red.andE₁.andE₁,
      red.andE₁.andE₂.andE₁,src.andE₁,lx,isoX,rfl,rfl,rfl,test,keep,images.1.1,images.1.2,
      blocks,width,form,counts.1,fit.andE₁,.eqRefl _,indices.andE₁,scales.andE₁⟩
  have a' : p.CellSource Γ d.right (keys r).right v s.forward P A z.u r.N r.f z.Y (realPart p.C h) i := by
    obtain ⟨_,test,same,keep,blocks,form,width,counts,images⟩ := values
    exact ⟨hf,hn,rank,field,top,real,norm,metric,chart,size,moved z.Y,pre,red.andE₂.andE₁,
      red.andE₂.andE₂.andE₁,src.andE₂.andE₁,ly,isoY,rfl,rfl,rfl,test,same.symm.trans keep,
      images.2.1,images.2.2,blocks,width,form,counts.2,fit.andE₂,right_clearing true weights,
      indices.andE₂,scales.andE₂⟩
  exact finish a a' nz red

theorem ranked_of_choices (L R : PTm n)
    (metric : z.G = lattice r.N d.g z.blocks (two*r.f))
    (chart : z.chart = coordinates P r.N d.g z.blocks (two*r.f))
    (transport : z.transport = positiveAction A r.N d.g z.blocks (two*r.f))
    (size : z.u = d.g+one+(z.blocks+z.blocks))
    (values : z.hasTests d r)
    (pos : Γ ⊢[PRAAx] TraceProgram.positive r)
    (fit : Γ ⊢[PRAAx] d.fits r z.u)
    (indices : Γ ⊢[PRAAx] fixedIndices r)
    (norm : Γ ⊢[PRAAx] RationalCoupled.traceSimilarity d.E d.a d.C P r.N (two*r.f))
    (geometry : Γ ⊢[PRAAx] z.sourceGeometry d r A) :
    let h := two*r.f
    let b := (d.g+one)*h
    let base := z.selectActions d L R h
    let t := z.installSections base L R h
    let p := t.atRow true r
    let y := z.sourceModel z.X h
    let v := z.sourceModel z.Y h
    let left := p.fullCell (keys r).left y L z.u r.N r.f z.X
    let right := p.fullCell (keys r).right v R z.u r.N r.f z.Y
    (Γ ⊢[PRAAx] p.orderData r.f X q D i ⋏ t.scales r.f ⋏ t.weights r) →
    p.cellCase Γ (keys r).left y L z.u r.N r.f z.X →
    p.cellCase Γ (keys r).right v R z.u r.N r.f z.Y →
    (Γ ⊢[PRAAx] left ⋏ right ⟶ matEq base.U base.V b b ⟶ (r.x.cut.term ≐ zero ⋎ r.y.cut.term ≐ zero)) →
    (Γ ⊢[PRAAx] (p.normalized r).rankedEntry) := by
  intro h b base t p y v left right data first second off
  refine with_sources L R metric chart transport size values pos fit indices norm geometry data ?_
  intro a a' nz red
  have dim : Γ ⊢[PRAAx] z.u ≐ d.g+one+(z.blocks+z.blocks) := by rw [size]; exact .eqRefl _
  have isoX := a.iso
  rw [a.metric] at isoX
  obtain ⟨leftReady,leftCase⟩ := a.ready first
  obtain ⟨rightReady,rightCase⟩ := a'.ready second
  refine ranked_of_ready L R chart transport pos a.pos dim nz norm values data.andE₁ data.andE₂.andE₂ red a.lin a'.lin isoX
    leftReady rightReady ?_
  rcases leftCase with f | f
  · rcases rightCase with g | g
    · exact off.impE (.andI f g)
    exact .impI (.orI₂ g.wk)
  exact .impI (.orI₁ f.wk)

#print axioms TraceProgram.CellSource.ready
#print axioms with_sources
#print axioms ranked_of_choices

end TraceDiagram.MotionPair
end LeanProofs.IPRA.Analysis.PairedDiscriminants
