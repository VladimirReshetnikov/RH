import IPRADerivations.Analysis.LinearAlgebra.Local.RationalSelectorIsometry
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalInterleaveMatrix

/-! # Read the first column of each block and exchange row indices -/

set_option autoImplicit false
set_option maxHeartbeats 450000

namespace LeanProofs.IPRA.Analysis

open_ipra
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table table_lookup subst_table)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalDivision (rationalEq_of_eq rationalEq_trans)
open RationalMatrixAlgebra
open RationalPermutationSum (exchange interleave_permutes interleave_at)

variable {n : ℕ} {Γ : List (Fm PTm n)} {m k N i j : PTm n}

namespace RationalIndependentColumns

def originIndices (k N : PTm n) := table (var 1 * var 2) one k N
def originSelector (k N : PTm n) := selectionMap (originIndices k N) (k*N) k

ipra_subst originIndices [subst_table]
ipra_subst originSelector [subst_selectionMap,subst_originIndices]

theorem origin_lt (hn : Γ ⊢[PRAAx] le one N) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] lt (j*N) (k*N) :=
  lt_congr (add_zero _) (.eqRefl _) (Order.mul_add_lt_mul hj hn)

theorem product_origin_at (A : PTm n) (hn : Γ ⊢[PRAAx] le one N)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] rationalEq (cell (matMul A (originSelector k N) m (k*N) k) i j) (cell A i (j*N)) := by
  have eq : Γ ⊢[PRAAx] cell (originIndices k N) zero j ≐ j*N := by
    refine (table_lookup (var 1 * var 2) one k N zero j (le_refl one) hj).eqTrans ?_
    simp only [PTm.subst_mul,Syn.subst_var,Matrix.cons_val_two,Matrix.cons_val_one,Matrix.cons_val_zero]
    exact .eqRefl _
  have pick := lt_congr eq.eqSymm (.eqRefl _) (origin_lt hn hj)
  exact rationalEq_trans (product_selection_at A m hi hj pick)
    (rationalEq_of_eq (cell_congr (.eqRefl _) (.eqRefl _) eq))

#print axioms product_origin_at

end RationalIndependentColumns

namespace RationalPermutationMatrix

theorem shuffle_at (A : PTm n) (hm : Γ ⊢[PRAAx] le one m) (hn : Γ ⊢[PRAAx] le one N)
    (hi : Γ ⊢[PRAAx] lt i (m*N)) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] rationalEq (cell (matMul (shuffle m N) A (m*N) (N*m) k) i j)
      (cell A (exchange m N i) j) := by
  ipra_rw [mul_comm N m] using [subst_matMul,subst_cell,subst_rationalEq]
  exact rationalEq_trans (mul_at A (interleave_permutes hm hn).andE₁ hi hj)
    (rationalEq_of_eq (cell_congr (.eqRefl _) (interleave_at _ _ _) (.eqRefl _)))

#print axioms shuffle_at

end RationalPermutationMatrix

end LeanProofs.IPRA.Analysis
