import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameAfterMoves

/-! # Common projection after moving two frames to the same representatives -/

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 14500

namespace LeanProofs.IPRA.Analysis.RationalSplitColumn.Padding

open_ipra
open RationalBlockRank (KernelFamily)
open RationalMatrixAlgebra
open RationalMetricPairing (GramFamily)

variable {n : ℕ} {Γ : List (Fm PTm n)} {P : Padding} {C : Motion} {W : GramFamily}
variable {F : KernelFamily} {T : PTm 1} {x y N a c : PTm n}

theorem common_projection
    (l : Γ ⊢[PRAAx] P.realigned C W F (inst1 T x) (F.multipliers N x c) N x c a)
    (r : Γ ⊢[PRAAx] P.realigned C W F (inst1 T y) (F.multipliers N y c) N y c a)
    (basis : Γ ⊢[PRAAx] F.sameInput x y)
    (coord : Γ ⊢[PRAAx] inst1 T y ≐ inst1 T x)
    (dim : Γ ⊢[PRAAx] inst1 C.dimension y ≐ inst1 C.dimension x) :
    let m := inst1 F.cols x * inst1 F.degree x
    let d := inst1 C.dimension x
    Γ ⊢[PRAAx] matEq (matMul (inst1 T x) (P.middleAfter C W F N x a c) m d N)
      (matMul (inst1 T x) (P.middleAfter C W F N y a c) m d N) m N := by
  have right := after_projected r
  unfold KernelFamily.sameInput KernelFamily.atInput at basis
  ipra_rcases basis as ⟨_,_,_,cols,degree⟩
  ipra_rw [coord,cols,degree,dim] at right using
    [subst_matEq,subst_matMul,subst_inst1,subst_middleAfter,Motion.subst_normalized]
  exact matEq_trans (after_projected l) (matEq_symm right)

#print axioms common_projection

end LeanProofs.IPRA.Analysis.RationalSplitColumn.Padding
