import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceWeightedSizes
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceWeightedLift

/-! # Supply the lift checks of an ordinary term from a trace-weighted frame -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 23000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceProgram

open_ipra
open RationalIntegralBlocks (integerRect)
open RationalMetricGraph (unitTop)
open RationalStarAlgebraTraceForm (basisTraceGram)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {p : TraceProgram n} {z : FrameModel n} {s : FrameInput n} {l : TraceLift n}
variable {x : CutData n} {c : TraceLift.Corrections n} {u U O N f J i : PTm n}

def liftGeometryAt (p : TraceProgram n) (l : TraceLift n) (x : CutData n) (c : TraceLift.Corrections n)
    (z : FrameModel n) (U O u N f term index minor : PTm n) :=
  let h := two*f
  let T := basisTraceGram p.E p.C h
  let d := u*h
  let H := p.metric N h
  let y := p.moving U N h
  let t := l.fromWeighted z T p.g u h
  U ≐ z.traceAction T (p.g*h) h d ⋏ x.term ≐ pw N h * term ⋏
    x.index ≐ index ⋏ x.minor ≐ minor ⋏
    t.testEquation y H f c.test ⋏ t.projection y c H (p.joint h) O (p.blocks*h) p.width f

def liftGeometry (p : TraceProgram n) (l : TraceLift n) (x : CutData n) (c : TraceLift.Corrections n)
    (z : FrameModel n) (s : FrameInput n) (U O u N f : PTm n) :=
  let h := two*f
  p.liftGeometryAt l x c z U O u N f (p.chartTerm z u N h)
    (z.clearedIndex s.columns (u*h) s.width N h) (z.fullMinor (p.g*h) h (u*h) N)

def weightedTests (p : TraceProgram n) (l : TraceLift n) (x : CutData n) (c : TraceLift.Corrections n)
    (z : FrameModel n) (s : FrameInput n) (U O u N f : PTm n) :=
  p.weightedFrame z s.columns u s.width N (two*f) ⋏ p.liftGeometry l x c z s U O u N f

theorem weighted_checks (hf : Γ ⊢[PRAAx] le one f) (hn : Γ ⊢[PRAAx] le one N)
    (field : Γ ⊢[PRAAx] p.fieldData (two*f))
    (pow : Γ ⊢[PRAAx] unitTop p.E (two*f))
    (real : Γ ⊢[PRAAx] p.realData N f J i)
    (ib : Γ ⊢[PRAAx] integerRect s.columns (u*(two*f)) s.width)
    (scale : Γ ⊢[PRAAx] le one l.scale ⋏
      pw l.scale two ≐ pw ((p.moving U N (two*f)).discriminant (two*f)) (p.g+one))
    (clear : Γ ⊢[PRAAx] p.clearing ≐ x.index*l.weight)
    (fit : Γ ⊢[PRAAx] l.fits (u*(two*f)) (two*x.rank*f))
    (ok : Γ ⊢[PRAAx] p.weightedTests l x c z s U O u N f) :
    let h := two*f
    let T := basisTraceGram p.E p.C h
    let t := l.fromWeighted z T p.g u h
    Γ ⊢[PRAAx] p.weightedGraph z u N h ⋏ p.action N h U ⋏
      t.checks x (p.moving U N h) c (p.metric N h) (p.joint h)
        O (p.blocks*h) p.width (s.index (u*h)) p.clearing N f := by
  intro h T t
  dsimp only [weightedTests,liftGeometry,liftGeometryAt] at ok
  ipra_rcases ok as ⟨frame,act,term,idx,minor,test,proj⟩
  have hh := Common.one_le_mul _ _ Common.one_le_two hf
  have both := weighted_section hh hn field pow ib scale.andE₂ frame
  have sizes := weighted_sizes hf hn field real frame both.andE₁
  have result := weighted_lift (s := s) fit both.andE₂ idx minor
  ipra_rcases result as ⟨cols,vol,pos⟩
  unfold TraceLift.columns at cols
  ipra_rcases cols as ⟨ix,iz,src⟩
  have norm : Γ ⊢[PRAAx] t.norm x (p.moving U N h) N f :=
    .andI (read_sizes p act term minor sizes.andE₂.andE₂)
      (.andI (le_congr (.eqRefl _) minor.eqSymm sizes.andE₂.andE₁)
        (.andI scale.andE₁ (le_congr (.eqRefl _) scale.andE₂ (le_refl _))))
  exact .andI both.andE₁ (.andI (read_action act sizes.andE₁) (.andI norm
    (.andI (.andI ix (.andI iz (.andI src test))) (.andI proj (.andI vol (.andI pos clear))))))

#print axioms weighted_checks

end LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceProgram
