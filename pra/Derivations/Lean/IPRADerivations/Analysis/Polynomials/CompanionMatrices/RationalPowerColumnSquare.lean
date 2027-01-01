import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalPowerColumnField
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicConstantRows

/-! # Reading a square root of minus one from a regular action

The first column of a regular multiplication matrix gives the coefficients
in ascending power order. Reverse it to recover the polynomial and read the
square of the matrix back as a reduced product in the monic quotient. -/

set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 1200000

namespace LeanProofs.IPRA.Analysis.RationalPowerColumn

open_ipra
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianPolynomialMonicCompanion (rowShape)
open GaussianPolynomialMultiplicationMatrix (slot slot_range slot_complement)
open RationalAlgebra (negative_congr negative_minus_multiply)
open RationalArgmin (subst_rationalEq rationalEq_congr)
open RationalArithmetic (negative select_one select_zero)
open RationalBlockTriangular (matNeg matNeg_at subst_matNeg)
open RationalDivision (rationalEq_of_eq multiply_zero_right)
open RationalGaussianEmbedding (embed scalarOne scalarZero subst_scalarOne)
open RationalMatrixAlgebra
open RationalMonicConstant (constant subst_constant)
open RationalMonicScalarRemainderSpecialization (scalarRows)
open RationalMonicSplitProduct (productRemainder)
open RationalStarAlgebraTraceForm (stdCol inRegAlg regRep_congr_matEq matMul_stdCol
  colOfMat colOfMat_at subst_colOfMat)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E F U G m i : PTm n}

theorem double_ascending (U m : PTm n) :
    Γ ⊢[PRAAx] matEq (ascending (ascending U m) m) (colOfMat U zero m) m one := by
  unfold matEq matEqRow
  ipra_enter [hi,hj] using [subst_rationalEq,subst_cell,subst_ascending,subst_colOfMat]
  ipra_scope [i,_] _ _ shifting [U,m]
  ipra_rw [Order.eq_zero_of_lt_one hj] using [subst_rationalEq,subst_cell]
  exact rationalEq_of_eq ((ascending_at _ hi).eqTrans
    ((ascending_at U' (slot_range _ _ hi)).eqTrans
      ((cell_congr (.eqRefl U') (slot_complement m' i hi) (.eqRefl zero)).eqTrans
        (colOfMat_at _ _ _ _ hi).eqSymm)))

theorem operator_of_regular (hm : Γ ⊢[PRAAx] le one m) (hf : Γ ⊢[PRAAx] rowShape F m zero)
    (u : Γ ⊢[PRAAx] inRegAlg E (stdCol m zero) m U)
    (reg : Γ ⊢[PRAAx] inRegAlg E (stdCol m zero) m (operator F (ascending U m) m)) :
    Γ ⊢[PRAAx] matEq (operator F (ascending U m) m) U m m := by
  have e := matEq_trans (operator_first F (ascending U m) m hm hf)
    (matEq_trans (double_ascending U m) (matEq_symm (matMul_stdCol U m m zero hm)))
  exact matEq_trans reg (matEq_trans (regRep_congr_matEq e) (matEq_symm u))

private theorem negative_at (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] cell (matNeg (identityMat m) m m) (slot m i) zero ≐
      cell (constant (negative scalarOne) m) i zero := by
  have hs := slot_range m i hi
  have hm := le_trans (Common.one_le_succ i) hi
  refine (matNeg_at _ _ _ _ _ hs hm).eqTrans
    (Prf.eqTrans ?_ (RationalMonicConstant.lookup _ _ _ hi).eqSymm)
  ipra_rcases eq_or_ne (i+one) m as eq | ne with [hs,hm,hi]
  · have z := (congrMonus (.eqRefl m) ((succ_eq_add_one i).eqTrans eq)).eqTrans (monus_self _)
    exact (negative_congr (identityMat_diag _ _ _ hs hm z)).eqTrans
      (select_one _ _ _ (eqb_of_eq eq)).eqSymm
  · have nz : neg (i+one ≐ m) :: Γ ⊢[PRAAx] neg (slot m i ≐ zero) := by
      refine .impI (ne.wk.impE ?_)
      exact (succ_eq_add_one i).eqSymm.eqTrans ((add_zero _).eqSymm.eqTrans
        ((congrAdd (.eqRefl _) Prf.hyp0.eqSymm).eqTrans (eq_add_of_le hi.wk).eqSymm))
    exact (negative_congr (identityMat_off _ _ _ hs hm nz)).eqTrans
      ((negative_minus_multiply scalarZero).eqTrans
        ((multiply_zero_right _).eqTrans (select_zero _ _ _ (eqb_of_ne ne)).eqSymm))

theorem negative_of_operator (hm : Γ ⊢[PRAAx] le one m) (hf : Γ ⊢[PRAAx] rowShape F m zero)
    (h : Γ ⊢[PRAAx] matEq (operator F G m) (matNeg (identityMat m) m m) m m) :
    Γ ⊢[PRAAx] matEq G (constant (negative scalarOne) m) m one := by
  have e := matEq_trans (matEq_symm (operator_first F G m hm hf))
    (matEq_trans (matMul_congr_left (stdCol m zero) m m one h) (matMul_stdCol _ _ _ _ hm))
  unfold matEq matEqRow
  ipra_enter [hi,hj] with [e] using [subst_rationalEq,subst_cell,subst_ascending,subst_matEq,
    subst_colOfMat,subst_matNeg,subst_identityMat,subst_constant,RationalArithmetic.subst_negative,
    subst_scalarOne]
  ipra_scope [i,_] _ _ shifting [G,m]
  ipra_rw [Order.eq_zero_of_lt_one hj] using [subst_rationalEq,subst_cell]
  have hs := slot_range _ _ hi
  exact rationalEq_congr
    ((ascending_at G' hs).eqTrans (cell_congr (.eqRefl G') (slot_complement m' i hi) (.eqRefl zero)))
    ((colOfMat_at _ _ _ _ hs).eqTrans (negative_at hi)) (matEq_at e hs (le_refl one))

theorem square_negative_one (hm : Γ ⊢[PRAAx] le one m) (len : Γ ⊢[PRAAx] length F ≐ m)
    (hf : Γ ⊢[PRAAx] rowShape F m zero)
    (op : Γ ⊢[PRAAx] matEq (operator F G m) U m m)
    (sq : Γ ⊢[PRAAx] matEq (matMul U U m m m) (matNeg (identityMat m) m m) m m) :
    Γ ⊢[PRAAx] matEq (productRemainder F G G m) (constant (negative scalarOne) m) m one := by
  apply negative_of_operator hm hf
  exact ipra_chain matEq_trans [
    operator_product F G G m hm len hf,
    matMul_congr_left _ _ _ _ op,
    matMul_congr_right _ _ _ _ op, sq]

theorem negative_rows (hm : Γ ⊢[PRAAx] le one m)
    (e : Γ ⊢[PRAAx] matEq G (constant (negative scalarOne) m) m one) :
    Γ ⊢[PRAAx] scalarRows G m ≐ GaussianRationalMonicReduction.constant (embed (negative scalarOne)) m := by
  have eq := (matrix_eq_iff _ _ _ _).iffMpr e
  unfold scalarRows
  ipra_rw [eq] using [GaussianPolynomialMonicCompanion.subst_values]
  exact RationalMonicConstantRows.constant_rows _ _ hm

#print axioms double_ascending
#print axioms operator_of_regular
#print axioms negative_at
#print axioms negative_of_operator
#print axioms square_negative_one
#print axioms negative_rows

end LeanProofs.IPRA.Analysis.RationalPowerColumn
