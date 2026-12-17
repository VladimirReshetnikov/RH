import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceFrameSpan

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
  τ : PTm n
  σ : PTm n
  forward : FrameSpan n
  back : FrameSpan n

namespace FramePair

variable {n : ℕ} {Γ : List (Fm PTm n)} {x y : Side n} {j t d M : PTm n}

def frames (p : FramePair n) (t d : PTm n) : TraceProgram.Frames n :=
  ⟨p.O, p.E, p.left.project p.projection t d, p.right.project p.projection t d, p.τ, p.σ,
    p.forward.build p.left p.right d, p.back.build p.right p.left d⟩

def checks (p : FramePair n) (x y : Side n) (j t d M : PTm n) :=
  let z := p.frames t d
  p.left.reduced p.reduction M d ⋏ p.right.reduced p.reduction M d ⋏ integerRect p.E d j ⋏
    matEq (matMul z.F p.E t d j) x.map t j ⋏ matEq (matMul z.F' p.E t d j) y.map t j ⋏
    p.forward.checks x y p.E z.F z.F' z.forward.quotient j t d p.σ ⋏
    p.back.checks y x p.E z.F' z.F z.back.quotient j t d p.τ

theorem valid {p : FramePair n} (ok : Γ ⊢[PRAAx] p.checks x y j t d M) :
    let z := p.frames t d
    Γ ⊢[PRAAx] z.forward.valid x y z.E z.F z.F' j t d M z.σ ⋏
      z.back.valid y x z.E z.F' z.F j t d M z.τ := by
  dsimp only [checks] at ok
  ipra_rcases ok as ⟨l,r,ie,ex,ey,f,b⟩
  exact .andI (FrameSpan.valid l r ie ex ey f) (FrameSpan.valid r l ie ey ex b)

#print axioms valid

end FramePair

end LeanProofs.IPRA.Analysis.PairedDiscriminants
