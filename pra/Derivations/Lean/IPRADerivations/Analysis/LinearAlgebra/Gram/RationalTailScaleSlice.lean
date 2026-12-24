import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTailScaleHeight
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalRowSliceBound

/-! # Evaluating rows before and after the scaling boundary -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2100000

namespace LeanProofs.IPRA.Analysis.RationalTailScale

open_ipra
open LeanProofs.IPRA.IntOrder (zabs subst_zabs)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalBlockMatrices (subMat subst_subMat)
open RationalColumnBudget (scalar subst_scalar)
open RationalIntegralBlocks (integerRect subst_integerRect)
open RationalMatrixAlgebra (matEq subst_matEq matMul subst_matMul)
open RationalRowEvaluation (value subst_value slice_value)

variable {n : ℕ} {Γ : List (Fm PTm n)} {G v U d a b i j : PTm n}

theorem head_slice (s : PTm n) (dim : Γ ⊢[PRAAx] d ≐ a+b)
    (ig : Γ ⊢[PRAAx] integerRect G d d) (iv : Γ ⊢[PRAAx] integerRect v d one)
    (hi : Γ ⊢[PRAAx] lt i a) (slice : Γ ⊢[PRAAx] matEq (subMat G i zero one d) U one d) :
    Γ ⊢[PRAAx] scalar (cell (matMul (matrix G a b s) v d d one) i zero) ≐
      one * zabs (value U d v) := by
  ipra_rw [dim] at ig using [subst_integerRect]
  ipra_rw [dim] at iv using [subst_integerRect]
  ipra_rw [dim] at slice using [subst_matEq,subst_subMat]
  ipra_rw [dim] using [subst_scalar,subst_cell,subst_matMul,subst_zabs,subst_value]
  exact (head_eq s ig iv hi).eqTrans
    ((slice_value v (Order.lt_add_right b hi) slice).eqTrans (one_mul _).eqSymm)

theorem tail_slice (s : PTm n) (dim : Γ ⊢[PRAAx] d ≐ a+b)
    (ig : Γ ⊢[PRAAx] integerRect G d d) (iv : Γ ⊢[PRAAx] integerRect v d one)
    (hj : Γ ⊢[PRAAx] lt j b) (slice : Γ ⊢[PRAAx] matEq (subMat G (a+j) zero one d) U one d) :
    Γ ⊢[PRAAx] scalar (cell (matMul (matrix G a b s) v d d one) (a+j) zero) ≐
      s * zabs (value U d v) := by
  ipra_rw [dim] at ig using [subst_integerRect]
  ipra_rw [dim] at iv using [subst_integerRect]
  ipra_rw [dim] at slice using [subst_matEq,subst_subMat]
  ipra_rw [dim] using [subst_scalar,subst_cell,subst_matMul,subst_zabs,subst_value]
  exact (tail_eq s ig iv hj).eqTrans
    (congrMul (.eqRefl s) (slice_value v (Order.add_lt_add_left a hj) slice))

#print axioms head_slice
#print axioms tail_slice

end LeanProofs.IPRA.Analysis.RationalTailScale
