import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalStarAlgebraTraceForm
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicRepresentation

/-! # Ascending powers from a column of descending coefficients -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalPowerColumn

open_ipra
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianPolynomialMultiplicationMatrix (slot subst_slot slot_range slot_complement)
open RationalFirstColumnSolver (read subst_read)
open RationalScalarRows (rows subst_rows)
open RationalArgmin (subst_rationalEq)
open RationalDivision (rationalEq_of_eq)
open RationalMatrixAlgebra (matEq matEqRow)
open RationalStarAlgebraTraceForm (stdCol subst_stdCol stdCol_diag stdCol_off)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def ascending (G h : PTm n) := rows (read G h) h

ipra_subst ascending [subst_rows,subst_read]

theorem ascending_at (G : PTm n) {b h : PTm n} (hb : Γ ⊢[PRAAx] lt b h) :
    Γ ⊢[PRAAx] cell (ascending G h) b zero ≐ cell G (slot h b) zero :=
  RationalMonicRepresentation.read_at G h b hb

private theorem slot_congr (h : PTm n) {i b : PTm n} (e : Γ ⊢[PRAAx] i ≐ b) :
    Γ ⊢[PRAAx] slot h i ≐ slot h b :=
  congrMonus (.eqRefl h) (congrSucc e)

private theorem standard_entry {i b h : PTm n} (hi : Γ ⊢[PRAAx] lt i h)
    (hb : Γ ⊢[PRAAx] lt b h) :
    Γ ⊢[PRAAx] cell (stdCol h (slot h b)) (slot h i) zero ≐ cell (stdCol h b) i zero := by
  have si := slot_range h i hi
  have sb := slot_range h b hb
  ipra_rcases eq_or_ne i b as e | ne with [hi,hb,si,sb]
  · exact (stdCol_diag _ _ _ si sb (slot_congr h e)).eqTrans (stdCol_diag _ _ _ hi hb e).eqSymm
  · refine (stdCol_off _ _ _ si sb ?_).eqTrans (stdCol_off _ _ _ hi hb ne).eqSymm
    refine .impI (ne.wk.impE ?_)
    exact (slot_complement h i hi.wk).eqSymm.eqTrans
      ((slot_congr h Prf.hyp0).eqTrans (slot_complement h b hb.wk))

theorem ascending_standard {b h : PTm n} (hb : Γ ⊢[PRAAx] lt b h) :
    Γ ⊢[PRAAx] matEq (ascending (stdCol h (slot h b)) h) (stdCol h b) h one := by
  unfold matEq matEqRow
  ipra_enter [hi,hj] with [hb] using
    [subst_rationalEq, subst_cell, subst_ascending, subst_stdCol, subst_slot]
  ipra_rw [Order.eq_zero_of_lt_one hj] using [subst_rationalEq, subst_cell]
  exact rationalEq_of_eq ((ascending_at _ hi).eqTrans (standard_entry hi hb))

#print axioms subst_ascending
#print axioms ascending_at
#print axioms ascending_standard

end LeanProofs.IPRA.Analysis.RationalPowerColumn
