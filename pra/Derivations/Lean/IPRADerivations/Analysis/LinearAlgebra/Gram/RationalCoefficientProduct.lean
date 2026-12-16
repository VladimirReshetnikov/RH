import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalCoefficientPair

/-! # Right multiplication of a coefficient pairing

The i-th row of the pairing is the t-th row of the i-th basis
matrix. Multiplication on the right preserves this equality. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianPolynomialDeterminantTerms (cell)
open RationalAlgebra (multiply_congr)
open RationalArgmin (rationalEq)
open RationalDivision (rationalEq_trans rationalEq_symm rationalEq_of_eq)
open RationalFiniteSum (sum_ext termwiseEq)
open RationalMatrixAlgebra (matMul)
open RationalStarAlgebraTraceForm (matMul_cell_eq_ratSum inst2_matMulSumBody)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E t h i j : PTm n}

theorem coefficient_product (B : PTm n) (ht : Γ ⊢[PRAAx] lt t h)
    (hi : Γ ⊢[PRAAx] lt i h) (hj : Γ ⊢[PRAAx] lt j h) :
    Γ ⊢[PRAAx] rationalEq (cell (matMul (coefficientPair E t h) B h h h) i j)
      (cell (matMul (entry E i) B h h h) t j) := by
  refine rationalEq_trans (matMul_cell_eq_ratSum _ B h h h i j hi hj)
    (rationalEq_trans ?_ (rationalEq_symm (matMul_cell_eq_ratSum _ B h h h t j ht hj)))
  refine rationalEq_of_eq (sum_ext _ _ h _ _ ?_)
  unfold termwiseEq
  ipra_enter [hk] with [hi] using [subst_pairT,subst_coefficientPair,subst_entry]
  have eq := coefficientPair_at (Syn.shift E) (Syn.shift t) _ _ _ hi hk
  exact rationalEq_of_eq ((inst2_matMulSumBody _ _ _ _ _).eqTrans
    ((multiply_congr eq (.eqRefl _)).eqTrans (inst2_matMulSumBody _ _ _ _ _).eqSymm))

#print axioms coefficient_product

end LeanProofs.IPRA.Analysis.RationalMetricGraph
