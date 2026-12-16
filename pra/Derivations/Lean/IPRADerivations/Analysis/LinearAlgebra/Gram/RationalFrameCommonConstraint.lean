import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameDifference

/-! # A common kernel presentation determines the constraint on both frames -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalSplitColumn.Motion

open_ipra
open RationalBlockRank (KernelFamily)
open RationalMatrixAlgebra
open RationalMetricPairing (GramFamily)

variable {n : ℕ} {Γ : List (Fm PTm n)} {C : Motion} {W : GramFamily}
variable {F : KernelFamily} {T : PTm 1} {x y N a c : PTm n}

theorem common_constraint
    (l : Γ ⊢[PRAAx] C.read W F (inst1 T x) N x a)
    (r : Γ ⊢[PRAAx] C.read W F (inst1 T y) N y c)
    (basis : Γ ⊢[PRAAx] F.sameInput x y)
    (coord : Γ ⊢[PRAAx] inst1 T y ≐ inst1 T x)
    (dim : Γ ⊢[PRAAx] inst1 C.dimension y ≐ inst1 C.dimension x) :
    Γ ⊢[PRAAx] inst1 C.rows y ≐ inst1 C.rows x ⋏
      matEq (inst1 C.constraint x) (inst1 C.constraint y) (inst1 C.rows x) (inst1 C.dimension x) := by
  unfold KernelFamily.sameInput KernelFamily.atInput at basis
  ipra_rcases basis as ⟨constraint,_,rows,cols,degree⟩
  have size := r.andE₂.andE₁
  have right := r.andE₂.andE₂.andE₁
  ipra_rw [rows,degree] at size using [subst_inst1]
  ipra_rw [constraint,coord,rows,cols,degree,dim] at right using [subst_matEq,subst_matMul,subst_inst1]
  refine .andI (size.eqTrans l.andE₂.andE₁.eqSymm) ?_
  ipra_rw [l.andE₂.andE₁] using [subst_matEq,subst_inst1]
  exact matEq_trans (matEq_symm l.andE₂.andE₂.andE₁) right

#print axioms common_constraint

end LeanProofs.IPRA.Analysis.RationalSplitColumn.Motion
