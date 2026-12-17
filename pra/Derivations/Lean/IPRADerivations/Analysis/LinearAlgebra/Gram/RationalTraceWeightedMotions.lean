import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceWeightedMixed
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceWeightedRead
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceMotionRows

/-! # Compute the transition and both lifts in the weighted mixed calculation -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 23000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceDiagram

open_ipra
open RationalMatrixAlgebra (matEq subst_matMul)
open TraceProgram (positive)

namespace MotionPair

variable {n : ℕ} {Γ : List (Fm PTm n)}

def integralModel (z : MotionPair n) (A h cols : PTm n) : FrameModel n :=
  ⟨z.chart,z.G,z.motion A h,z.blocks,cols⟩

def weightedFrame (z : MotionPair n) (h : PTm n) (s : Attachments n) : CommonFrame n :=
  let pair := {s.pair with left := {s.pair.left with matrix := z.X},
                           right := {s.pair.right with matrix := z.Y}}
  ⟨z.u,z.G,pair,z.integralModel z.X h s.first,z.motion z.Y h,s.second,s.left,s.right⟩

def installWeighted (z : MotionPair n) (d : TraceDiagram n) (h : PTm n) :=
  d.withWeighted (z.integralModel z.X h zero) (z.integralModel z.Y h zero) z.u h

def weightedTests (z : MotionPair n) (d : TraceDiagram n) (r : PairRow n)
    (s : Attachments n) (X q D i : PTm n) :=
  let h := two*r.f
  let b := (d.g+one)*h
  let a := z.weightedFrame h s
  d.weightedData true r (a.witness X q D i) ⋏
    (matEq d.U d.V b b ⟶ (r.x.cut.term ≐ zero ⋎ r.y.cut.term ≐ zero))

theorem transported_mixed {z : MotionPair n} {d : TraceDiagram n} {r : PairRow n}
    {s : Attachments n} {X q D i : PTm n} (pos : Γ ⊢[PRAAx] positive r)
    (fit : Γ ⊢[PRAAx] d.fits r z.u)
    (ok : Γ ⊢[PRAAx] z.weightedTests d r s X q D i) :
    let h := two*r.f
    let t := z.installWeighted d h
    let a := z.weightedFrame h s
    (Γ ⊢[PRAAx] (t.atRow true r).orderData r.f X q D i ⋏ t.scales r.f ⋏ t.weights r) →
    (Γ ⊢[PRAAx] (t.atRow true r).mixed r (t.matrices r (a.weighted d r X q D i))) := by
  intro h t a data
  have joint := ok.andE₁.andE₂.andE₂
  dsimp only [jointData] at joint
  ipra_rcases joint as ⟨_,_,_,_,_,pair⟩
  have step := transported z.transport z.Y pair.andE₁.andE₁
  exact weighted_mixed (z := a) pos fit ok.andE₁ data.andE₁ data.andE₂.andE₁ data.andE₂.andE₂ step ok.andE₂

theorem read_integral_model (z : MotionPair 2) (A h c : PTm 2) (w u : PTm n) :
    readFrame (z.integralModel A h c) w u =
      (z.read w u).integralModel (inst2 A w u) (inst2 h w u) (inst2 c w u) := by
  simp [readFrame,integralModel,read,motion,inst2,subst_matMul]

theorem read_install_weighted (z : MotionPair 2) (d : TraceDiagram 2) (h : PTm 2) (w u : PTm n) :
    (z.installWeighted d h).read w u = (z.read w u).installWeighted (d.read w u) (inst2 h w u) := by
  unfold installWeighted
  rw [read_weighted_diagram,read_integral_model,read_integral_model]
  rfl

#print axioms transported_mixed
#print axioms read_install_weighted

end MotionPair

end LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceDiagram
