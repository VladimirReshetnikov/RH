import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPermutationMatrix

/-! # Compose two row selections

The product selects the row given by the second index map applied
to the first. Only the first map needs a range hypothesis. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 15000

namespace LeanProofs.IPRA.Analysis.RationalPermutationMatrix

open_ipra
open GaussianPolynomialDeterminantTerms (subst_cell)
open GaussianRationalPermutationSum (boundedRange subst_boundedRange range_at)
open RationalArgmin (subst_rationalEq)
open RationalDivision (rationalEq_of_eq rationalEq_trans)
open RationalMatrixAlgebra (matEq matEqRow matEq_symm matMul subst_matMul cell_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {p q r : PTm 2} {N x y z : PTm n}

def composes (p q r : PTm 2) (N x y z : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    inst2 r (var 0) (Syn.shift z) ≐ inst2 q (inst2 p (var 0) (Syn.shift x)) (Syn.shift y))

ipra_subst composes [Syn.shift_subst,Syn.subst_shift,subst_inst2]

theorem composes_at (e : Γ ⊢[PRAAx] composes p q r N x y z) {i : PTm n}
    (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] inst2 r i z ≐ inst2 q (inst2 p i x) y := by
  ipra_elim e at i with [hi] using [composes,subst_inst2]

theorem product (range : Γ ⊢[PRAAx] boundedRange p N x)
    (e : Γ ⊢[PRAAx] composes p q r N x y z) :
    Γ ⊢[PRAAx] matEq (matrix r N z) (matMul (matrix p N x) (matrix q N y) N N N) N N := by
  apply matEq_symm
  unfold matEq matEqRow
  ipra_enter [hi,hj] with [range,e] using
    [subst_boundedRange,subst_composes,subst_rationalEq,subst_cell,subst_matrix,subst_matMul]
  refine rationalEq_trans (mul_at _ range hi hj) (rationalEq_of_eq ?_)
  exact (matrix_at q _ (range_at _ _ _ _ range hi) hj).eqTrans
    ((cell_congr (.eqRefl _) (composes_at e hi).eqSymm (.eqRefl _)).eqTrans
      (matrix_at r _ hi hj).eqSymm)

#print axioms product

end LeanProofs.IPRA.Analysis.RationalPermutationMatrix
