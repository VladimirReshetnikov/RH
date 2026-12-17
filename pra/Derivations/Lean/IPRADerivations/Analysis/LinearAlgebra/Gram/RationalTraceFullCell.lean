import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceSectionReady
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceSourceVanishing
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceGraphSource
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceKernelProjection
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceFrameImages

/-! # Read a full cell from the original product

Keep the source hypotheses common to both types of cell. For a full
cell the number of standard columns bounds the projected rank. Its
stored section code determines the action in the product tests. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 26000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceProgram

open_ipra
open RationalBlockAlgebraDeterminant (isBlockAlgMat)
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalIntegralBlocks (integerRect)
open RationalIntegralPlane
open RationalIntegralProjection (rank_le)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram)
open RationalMetricGraph (unitTop)
open RationalPositiveDefiniteInverse (ratInv)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalStarAlgebraTraceForm (basisTraceGram basisTraceGram_symmetric traceForm)
open RationalSymmetricFactorization (symmetric)
open TracePair (productMinor)

variable {n : ℕ} {Γ : List (Fm PTm n)}

structure CellSource (p : TraceProgram n) (Γ : List (Fm PTm n)) (l : TraceLift n)
    (x : CutData n) (z : FrameModel n) (s : FrameInput n) (P A u N f X J i : PTm n) : Prop where
  hf : Γ ⊢[PRAAx] le one f
  hn : Γ ⊢[PRAAx] le one N
  pos : Γ ⊢[PRAAx] le one p.g
  field : Γ ⊢[PRAAx] p.fieldData (two*f)
  top : Γ ⊢[PRAAx] unitTop p.E (two*f)
  real : Γ ⊢[PRAAx] p.realData N f J i
  sim : Γ ⊢[PRAAx] p.similarity P N (two*f)
  metric : z.metric = lattice N p.g z.blocks (two*f)
  chart : z.chart = coordinates P N p.g z.blocks (two*f)
  size : u = p.g+one+(z.blocks+z.blocks)
  motion : let h := two*f
           z.motion = matMul (positiveAction A N p.g z.blocks h) X (u*h) (u*h) (u*h)
  pre : Γ ⊢[PRAAx] integralPreimage (positiveAction A N p.g z.blocks (two*f)) p.g z.blocks u (two*f)
  nx : Γ ⊢[PRAAx] nonzero (determinant X (u*(two*f)))
  inv : Γ ⊢[PRAAx] integerMatrix (ratInv X (u*(two*f))) (u*(two*f))
  ix : Γ ⊢[PRAAx] integerRect X (u*(two*f)) (u*(two*f))
  lin : Γ ⊢[PRAAx] isBlockAlgMat p.E p.a u u (two*f) z.motion
  iso : let h := two*f
        let W := traceForm (basisTraceGram p.E p.C h) z.metric u h
        Γ ⊢[PRAAx] matEq (metricGram W z.motion (u*h) (u*h)) W (u*h) (u*h)
  basis : let h := two*f
          s.columns = sourcePair X (p.g*h) h (z.blocks*h) (u*h)
  width : s.width = z.blocks*(two*f)+z.blocks*(two*f)
  coords : z.coords = identityMat s.width
  values : l.R = z.testValues p.g u (two*f) N
  kept : let h := two*f
         l.W = retain (monus p.g one*h) h (z.blocks*h+z.blocks*h)
  image : let h := two*f
          l.G = positiveImage (jointProjection z.chart (z.blocks*h) h (u*h)) X N p.g z.blocks h
            (u*h) (p.blocks*h) p.width
  gens : let h := two*f
         l.Y = frameImage (jointProjection z.chart (z.blocks*h) h (u*h)) X p.g z.blocks h (u*h) p.width l.m
  blocks : p.blocks = p.g
  rowWidth : p.width = z.blocks*(two*f)+two*f
  form : p.form = retainedForm N (monus p.g one*(two*f)) (two*f)
  count : l.m = TraceLift.firstWidth (z.imageRank p.g u (two*f) X) (u*(two*f)) (two*x.rank*f)
  fit : Γ ⊢[PRAAx] l.fits (u*(two*f)) (two*x.rank*f)
  clear : Γ ⊢[PRAAx] p.clearing ≐ x.index*l.weight
  idx : Γ ⊢[PRAAx] x.index ≐ pw N (two*f)
  scale : Γ ⊢[PRAAx] le one l.scale ⋏
    pw l.scale two ≐ pw (TraceDiagram.traceMagnitude p.E p.C f) (p.g+one)

def termValue (p : TraceProgram n) (x : CutData n) (z : FrameModel n) (u N f X : PTm n) :=
  let h := two*f
  x.term ≐ sourceTerm (basisTraceGram p.E p.C h) X N p.g z.blocks h (u*h)

def fullMinor (p : TraceProgram n) (x : CutData n) (z : FrameModel n) (u N f X : PTm n) :=
  let h := two*f
  let M := sourceProducts X N p.g z.blocks h (u*h)
  nonzero (determinant M (z.blocks*h+h)) ⋏ x.minor ≐ productMinor M z.blocks h

def fullProduct (p : TraceProgram n) (x : CutData n) (z : FrameModel n) (u N f X : PTm n) :=
  p.termValue x z u N f X ⋏ p.fullMinor x z u N f X

def fullCell (p : TraceProgram n) (x : CutData n) (z : FrameModel n) (V u N f X : PTm n) :=
  let h := two*f
  let T := basisTraceGram p.E p.C h
  le z.blocks x.rank ⋏ V ≐ z.traceHead T (p.g*h) h (u*h) ⋏ p.fullProduct x z u N f X

variable {p : TraceProgram n} {z : FrameModel n} {s : FrameInput n} {l : TraceLift n}
variable {x : CutData n} {P A u N f X J i V : PTm n}

theorem CellSource.full_ready (a : p.CellSource Γ l x z s P A u N f X J i)
    (ok : Γ ⊢[PRAAx] p.fullCell x z V u N f X) :
    let h := two*f
    let O := retractPositive P (monus p.g one*h) h
    p.sectionReady Γ l x z V O u N f X (sourceIndex X p.g z.blocks u h) := by
  intro h O
  let U := z.sectionAction p.g u h V
  have dim : Γ ⊢[PRAAx] u ≐ p.g+one+(z.blocks+z.blocks) := by rw [a.size]; exact .eqRefl _
  have size : Γ ⊢[PRAAx] u*h ≐ p.g*h+h+(z.blocks*h+z.blocks*h) := by ipra_rw [dim]; ipra_ring
  have room : Γ ⊢[PRAAx] le (z.imageRank p.g u h X) (two*x.rank*f) :=
    le_trans (rank_le (matMul_id_right _ _ _))
      (le_congr (.eqRefl _) (show Γ ⊢[PRAAx] x.rank*(two*f) ≐ two*x.rank*f by ipra_ring)
        (mul_le_mul_right h ok.andE₁))
  have eq := (FrameModel.cell_count (l := l) (z := z) a.count room).andE₁
  have code := ok.andE₂.andE₁
  have value := ok.andE₂.andE₂.andE₁
  have prod := ok.andE₂.andE₂.andE₂
  have tests : Γ ⊢[PRAAx] p.sourceTests x z U u N f X :=
    .andI prod.andE₁ (.andI (z.sectionAction_congr p.g u h code) (.andI value prod.andE₂))
  have nw := lattice_nonsingular a.metric a.field a.pos dim
  have frame := frame_of_similarity (s := s) (x := x) a.metric a.chart a.size a.field a.pos a.hn
    a.sim a.motion rfl a.nx nw a.pre a.inv a.lin a.iso a.basis a.width a.coords a.idx prod.andE₁
  have proj := FrameModel.compute_projection (z := z) a.chart a.pos dim a.field.andE₁.andE₁ a.hn
    (basisTraceGram_symmetric _ _ _ _ a.field.andE₂.andE₁)
    a.field.andE₂.andE₂.andE₂.andE₂ a.sim.andE₁ a.sim.andE₂
  have sym : Γ ⊢[PRAAx] symmetric (p.joint h) (p.blocks*h) := by
    unfold joint
    rw [a.blocks,a.form]
    exact proj.andE₂.andE₂.andE₂.andE₁
  have common : Γ ⊢[PRAAx] z.sharedProjection l.W (p.metric N h) (p.joint h) O p.g u h (p.blocks*h) := by
    unfold joint
    rw [a.kept,a.blocks,a.form]
    exact proj.andE₂.andE₂.andE₂.andE₂.andE₂
  have graph := graph_of_source (l := l) (s := s) a.hn a.field sym a.blocks a.rowWidth a.chart
    a.motion a.pos dim a.ix a.values a.kept a.image a.gens common
    (by rw [a.rowWidth]; exact le_congr (.eqRefl _) eq.eqSymm (le_refl _)) tests frame
  have ib : Γ ⊢[PRAAx] integerRect s.columns (u*h) s.width := by
    rw [a.basis,a.width]
    exact (source_integral size a.inv).andE₂
  have result := weighted_ready a.hf a.hn a.field a.top a.real ib a.clear a.fit room a.scale code graph
  unfold FrameInput.index at result
  rw [a.basis,a.width] at result
  exact result

#print axioms CellSource.full_ready

end LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceProgram
