import IPRADerivations.Analysis.LinearAlgebra.Matrices.TableLookupTactic
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalStarAlgebraTraceForm
import IPRADerivations.Core.LogicTactics

/-! # Selecting rows of a matrix product by an index list -/

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 19000

namespace LeanProofs.IPRA.Analysis.RationalRowLookup

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table subst_table)
open RationalAlgebra (multiply_congr)
open RationalArgmin (rationalEq)
open RationalDivision (rationalEq_trans rationalEq_symm rationalEq_of_eq)
open RationalFiniteSum (sum_ext termwiseEq)
open RationalMatrixAlgebra
open RationalStarAlgebraTraceForm (matMul_cell_eq_ratSum inst2_matMulSumBody)

variable {n : ℕ} {Γ : List (Fm PTm n)} {i j m k r b : PTm n}

private def body : PTm 3 :=
  cell (fstT (var 2)) (entry (sndT (var 2)) (var 0)) (var 1)

/-- Row i is the row whose index is stored at i in the list F. -/
def rows (F A r k : PTm n) := table body r k (pairT A F)

ipra_subst rows [subst_table,subst_pairT]

theorem rows_at (F A : PTm n) (hi : Γ ⊢[PRAAx] lt i r) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] cell (rows F A r k) i j ≐ cell A (entry F i) j := by
  ipra_table hi hj [body, subst_cell, subst_entry]

theorem product_at (F A B k : PTm n) (hi : Γ ⊢[PRAAx] lt i r)
    (valid : Γ ⊢[PRAAx] lt (entry F i) m) (hj : Γ ⊢[PRAAx] lt j b) :
    Γ ⊢[PRAAx] rationalEq (cell (matMul (rows F A r k) B r k b) i j)
      (cell (matMul A B m k b) (entry F i) j) := by
  refine rationalEq_trans (matMul_cell_eq_ratSum _ _ _ _ _ _ _ hi hj)
    (rationalEq_trans ?_ (rationalEq_symm (matMul_cell_eq_ratSum _ _ _ _ _ _ _ valid hj)))
  refine rationalEq_of_eq (sum_ext _ _ k _ _ ?_)
  unfold termwiseEq
  ipra_enter [hs] with [hi] using [subst_pairT,subst_rows,subst_entry]
  exact rationalEq_of_eq ((inst2_matMulSumBody _ _ _ _ _).eqTrans
    ((multiply_congr (rows_at _ _ hi hs) (.eqRefl _)).eqTrans (inst2_matMulSumBody _ _ _ _ _).eqSymm))

#print axioms rows_at
#print axioms product_at

end LeanProofs.IPRA.Analysis.RationalRowLookup
