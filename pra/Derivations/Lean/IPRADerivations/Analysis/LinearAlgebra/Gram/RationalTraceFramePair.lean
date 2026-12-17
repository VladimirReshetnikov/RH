import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceFrameInput

/-! # Construct both frame transitions from two lifts of one reduction -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants

open_ipra

open RationalIntegralBlocks (integerRect)
open RationalMatrixAlgebra

structure FramePair (n : ℕ) where
  O : PTm n
  E : PTm n
  projection : PTm n
  reduction : PTm n
  left : FrameLift n
  right : FrameLift n
  forward : FrameInput n
  back : FrameInput n

namespace FramePair

variable {n : ℕ} {Γ : List (Fm PTm n)} {x y : Side n} {j t d M : PTm n}

def frames (p : FramePair n) (x y : Side n) (b t d : PTm n) : TraceProgram.Frames n :=
  ⟨p.O, p.E, p.left.project p.projection t d, p.right.project p.projection t d, p.back.index d, p.forward.index d,
    (p.forward.assemble x b).build p.left p.right d, (p.back.assemble y b).build p.right p.left d⟩

def equations (p : FramePair n) (x y : Side n) (H U V b j t e d : PTm n) :=
  let z := p.frames x y b t d
  integerRect p.E d j ⋏
    matEq (matMul z.F p.E t d j) x.map t j ⋏ matEq (matMul z.F' p.E t d j) y.map t j ⋏
    p.forward.checks x y p.E z.F z.F' z.forward.quotient p.O H U V b j t e d ⋏
    p.back.checks y x p.E z.F' z.F z.back.quotient p.O H U V b j t e d

def reductions (p : FramePair n) (M d : PTm n) :=
  p.left.reduced p.reduction M d ⋏ p.right.reduced p.reduction M d

def checks (p : FramePair n) (x y : Side n) (H U V b j t e d M : PTm n) :=
  p.reductions M d ⋏ p.equations x y H U V b j t e d

theorem valid {p : FramePair n} {P H U V J b e T N f : PTm n}
    (left : Γ ⊢[PRAAx] x.valid P H U V J p.O b j t e (p.back.index d) T M N f)
    (right : Γ ⊢[PRAAx] y.valid P H U V J p.O b j t e (p.forward.index d) T M N f)
    (ok : Γ ⊢[PRAAx] p.checks x y H U V b j t e d M) :
    let z := p.frames x y b t d
    Γ ⊢[PRAAx] z.forward.valid x y z.E z.F z.F' j t d M z.σ ⋏
      z.back.valid y x z.E z.F' z.F j t d M z.τ := by
  dsimp only [checks,reductions,equations] at ok
  ipra_rcases ok as ⟨⟨l,r⟩,ie,ex,ey,fw,bk⟩
  exact .andI (FrameSpan.valid l r ie ex ey (FrameInput.span left fw))
    (FrameSpan.valid r l ie ey ex (FrameInput.span right bk))

#print axioms valid

end FramePair

end LeanProofs.IPRA.Analysis.PairedDiscriminants
