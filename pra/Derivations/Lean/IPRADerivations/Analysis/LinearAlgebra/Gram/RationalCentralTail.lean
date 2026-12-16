import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPaddedSupport

/-! # Tail agreement after a common change of coordinates -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalSplitColumn

open_ipra
open RationalBlockTriangular (zeroMat subst_zeroMat)
open RationalLocalDefect (matMul_subMat_cols)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub subst_matSub matMul_sub_left matSub_congr_matEq matSub_self)
open RationalOrthogonalBasis (colVec subst_colVec)

variable {n : ℕ} {Γ : List (Fm PTm n)} {R S A p r j i : PTm n}

def agreeTail (R S p r j : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift r) ⟶ le (Syn.shift j) (var 0) ⟶
    matEq (colVec (Syn.shift R) (Syn.shift p) (var 0)) (colVec (Syn.shift S) (Syn.shift p) (var 0))
      (Syn.shift p) one)

ipra_subst agreeTail [Syn.shift_subst,Syn.subst_shift,subst_matEq,subst_colVec]

theorem agree_tail_at (h : Γ ⊢[PRAAx] agreeTail R S p r j)
    (hi : Γ ⊢[PRAAx] lt i r) (hj : Γ ⊢[PRAAx] le j i) :
    Γ ⊢[PRAAx] matEq (colVec R p i) (colVec S p i) p one := by
  ipra_elim h at i with [hi,hj] using [agreeTail,subst_matEq,subst_colVec]

theorem difference_column (hi : Γ ⊢[PRAAx] lt i r)
    (eq : Γ ⊢[PRAAx] matEq (colVec (matMul R A p r r) p i) (colVec (matMul S A p r r) p i) p one) :
    Γ ⊢[PRAAx] matEq (colVec (matMul (matSub R S p r) A p r r) p i) (zeroMat p one) p one := by
  have bound : Γ ⊢[PRAAx] le (i+one) r := by ipra_le! with [hi]
  have read (X : PTm n) := matMul_subMat_cols X A p r i one r bound
  have same := matEq_trans (read R) (matEq_trans eq (matEq_symm (read S)))
  refine matEq_trans (matEq_symm (read _)) (matEq_trans (matMul_sub_left R S _ p r one) ?_)
  exact matEq_trans (matSub_congr_matEq same (matEq_refl _ p one)) (matSub_self _ p one)

theorem tail_of_agree (h : Γ ⊢[PRAAx] agreeTail (matMul R A p r r) (matMul S A p r r) p r j) :
    Γ ⊢[PRAAx] tailZero (matMul (matSub R S p r) A p r r) p r j := by
  unfold tailZero
  ipra_enter [hi,hj] with [h] using
    [subst_agreeTail,subst_matMul,subst_matSub,subst_colVec,subst_zeroMat,subst_matEq]
  exact difference_column hi (agree_tail_at h hi hj)

#print axioms tail_of_agree

end LeanProofs.IPRA.Analysis.RationalSplitColumn
