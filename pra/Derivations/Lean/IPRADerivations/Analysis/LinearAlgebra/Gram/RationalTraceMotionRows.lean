import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceMotionPair

/-! # Evaluate both frame lifts at a mixed scan row -/

set_option autoImplicit false
set_option maxHeartbeats 540000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceDiagram.MotionPair

open_ipra
open MomentParameters (shared)
open RationalMatrixAlgebra (subst_matMul)
open RationalStarAlgebraTraceForm (subst_basisTraceGram subst_traceForm)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def read (z : MotionPair 2) (w u : PTm n) : MotionPair n :=
  let get := fun a => inst2 a w u
  ⟨get z.u, get z.blocks,
    ⟨get z.chart.pos, get z.chart.negPart, get z.chart.constraint, get z.chart.dual⟩,
    get z.G, get z.transport, get z.X, get z.Y⟩

def program (z : MotionPair 2) (d : TraceDiagram 2) :=
  z.install d (two*sndT (fstT shared))

theorem read_model (z : MotionPair 2) (d : TraceDiagram 2) (A h w : PTm 2)
    (x y : PTm n) :
    readFrame (z.model d A h w) x y =
      (z.read x y).model (d.read x y) (inst2 A x y) (inst2 h x y) (inst2 w x y) := by
  simp [readFrame,model,read,motion,inst2,TraceDiagram.read,subst_traceForm,subst_basisTraceGram,
    subst_matMul]

theorem read_install (z : MotionPair 2) (d : TraceDiagram 2) (h : PTm 2) (w u : PTm n) :
    (z.install d h).read w u = (z.read w u).install (d.read w u) (inst2 h w u) := by
  unfold install
  rw [read_charts,read_model,read_model]
  rfl

theorem prepare_install (z : MotionPair 2) (d : TraceDiagram 2) (h : PTm 2)
    (c : Cut 2) (K : PTm 2) :
    (z.install d h).prepared c K = z.install (d.prepared c K) h := by
  simp only [install,prepared,crossWeights,storedOrder,withScale,withCharts,TraceLift.fromChart,
    TraceLift.slice,model,FrameModel.constraints,FrameModel.projected,FrameModel.image]

theorem read_program (z : MotionPair 2) (d : TraceDiagram 2) (c : Cut 2) (K : PTm 2) (w u : PTm n) :
    let p := (z.program d).prepared c K
    let r := (p.output true c K).read w u
    p.read w u = (z.read w u).install ((d.prepared c K).read w u) (two*r.f) := by
  intro p r
  unfold p program
  rw [prepare_install,read_install]
  apply congrArg ((z.read w u).install ((d.prepared c K).read w u))
  change inst2 (two*sndT (fstT shared)) w u = two*inst2 (sndT (fstT shared)) w u
  simp [inst2,two,one]

def rows (z : MotionPair 2) (d : TraceDiagram 2) (c : Cut 2) (K : PTm 2)
    (J u X q D i : PTm n) (s : Attachments (n+1)) :=
  let p := (z.program d).prepared c K
  Fm.all (lt (var 0) (Syn.shift J) ⟶
    let r := (p.output true c K).read (var 0) (Syn.shift u)
    let t := (d.prepared c K).read (var 0) (Syn.shift u)
    (z.read (var 0) (Syn.shift u)).tests t r s (Syn.shift X) (Syn.shift q) (Syn.shift D) (Syn.shift i))

def frame (z : MotionPair 2) (d : TraceDiagram 2) (c : Cut 2) (K : PTm 2)
    (u : PTm n) (s : Attachments (n+1)) :=
  let p := (z.program d).prepared c K
  let r := (p.output true c K).read (var 0) (Syn.shift u)
  let t := (d.prepared c K).read (var 0) (Syn.shift u)
  (z.read (var 0) (Syn.shift u)).common t (two*r.f) s

theorem mixed_rows (z : MotionPair 2) (d : TraceDiagram 2) (c : Cut 2) (K : PTm 2)
    (J u X q D i : PTm n) (s : Attachments (n+1)) :
    let d' := d.limited c K z.u
    let p := (z.program d').prepared c K
    (Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift J) ⟶
      TraceProgram.positive ((p.output true c K).read (var 0) (Syn.shift u)))) →
    (Γ ⊢[PRAAx] p.orders true c K J u X q D i) →
    (Γ ⊢[PRAAx] z.rows d' c K J u X q D i s) →
    (Γ ⊢[PRAAx] p.mixedRows c K J u (p.commonRow c K u X q D i (z.frame d' c K u s))) := by
  intro d' p pos ord checks
  refine mixed_from_common pos ord (.allI (.impI ?_))
  have row := checks.allOpen.wk.impE Prf.hyp0
  have hn := (pos.allOpen.wk.impE Prf.hyp0).andE₂.andE₂
  have data := (ord.allOpen.wk.impE Prf.hyp0).andE₁
  have fit := read_limits (Γ := lt (var 0) (Syn.shift J) :: Γ.map Fm.shift)
    d p true c K z.u (var 0) (Syn.shift u)
  have eq := z.read_program d' c K (var 0) (Syn.shift u)
  dsimp only [p] at eq data ⊢
  rw [eq] at data ⊢
  exact common_of_tests hn fit row data

#print axioms read_program
#print axioms mixed_rows

end LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceDiagram.MotionPair
