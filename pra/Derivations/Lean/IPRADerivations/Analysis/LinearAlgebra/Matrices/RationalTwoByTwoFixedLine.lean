import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTwoByTwoAlgebra

/-! # Fixed vectors of a matrix with first row (1,1) -/

set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalTwoByTwo

open_ipra

open LeanProofs.IPRA.Foundations.BackwardViability (bit_of_lt_two)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalAlgebra (add_congr add_commutative multiply_congr)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalArithmetic (add negative)
open RationalDivision (rationalEq_of_eq rationalEq_trans rationalEq_symm rationalEq_recode
  subtract_rationalEq_congr subtract_self multiply_one_left multiply_one_right
  add_rationalEq_congr multiply_zero_right)
open RationalGaussianEmbedding (scalarZero scalarOne)
open RationalLocalInversion (scaleMat scaleMat_at)
open RationalMatrixAlgebra
open RationalStarAlgebraTraceForm (stdCol colOfMat_at)
open private lt_one_eq_zero from
  IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalStarAlgebraTraceForm

variable {n : ℕ} {Γ : List (Fm PTm n)} {a b v A B : PTm n}

theorem zero_of_add_fixed (h : Γ ⊢[PRAAx] rationalEq (add a b) a) :
    Γ ⊢[PRAAx] rationalEq b scalarZero := by
  have sub := subtract_rationalEq_congr h (RationalDivision.rationalEq_refl a)
  have cancel := (add_congr (add_commutative (Γ := Γ) a b) (.eqRefl (negative a))).eqTrans
    (RationalAlgebra.add_associative b a (negative a))
  have eq := cancel.eqTrans ((add_congr (.eqRefl _) (subtract_self a)).eqTrans
    (RationalDivision.add_zero_right b))
  exact rationalEq_trans (rationalEq_symm (rationalEq_recode b))
    (rationalEq_of_eq (eq.eqSymm.eqTrans (sub.eqTrans (subtract_self a))))

theorem fixed_second (ha : Γ ⊢[PRAAx] cell A zero zero ≐ scalarOne)
    (hb : Γ ⊢[PRAAx] cell A zero one ≐ scalarOne)
    (fix : Γ ⊢[PRAAx] matEq (matMul A v two two one) v two one) :
    Γ ⊢[PRAAx] rationalEq (cell v one zero) scalarZero := by
  have hz : Γ ⊢[PRAAx] lt (zero : PTm n) one := le_refl one
  have eq := (product_at A v low hz).eqTrans
    ((dot_congr ha hb (.eqRefl _) (.eqRefl _)).eqTrans
      ((add_congr (multiply_one_left _) (multiply_one_left _)).eqTrans
        (add_rationalEq_congr (rationalEq_recode _) (rationalEq_recode _))))
  exact zero_of_add_fixed (rationalEq_trans (rationalEq_of_eq eq.eqSymm) (matEq_at fix low hz))

theorem column_eq (l : Γ ⊢[PRAAx] rationalEq (cell A zero zero) (cell B zero zero))
    (r : Γ ⊢[PRAAx] rationalEq (cell A one zero) (cell B one zero)) :
    Γ ⊢[PRAAx] matEq A B two one := by
  unfold matEq matEqRow
  ipra_enter [hi,hj] with [l,r] using [subst_rationalEq,subst_cell]
  ipra_rw [lt_one_eq_zero hj] using [subst_rationalEq,subst_cell]
  ipra_rcases bit_of_lt_two hi as z | o with [l,r]
  · ipra_rw [z] using [subst_rationalEq,subst_cell]
    exact l
  · ipra_rw [o] using [subst_rationalEq,subst_cell]
    exact r

theorem first_line (z : Γ ⊢[PRAAx] rationalEq (cell v one zero) scalarZero) :
    Γ ⊢[PRAAx] matEq v (scaleMat (cell v zero zero) (stdCol two zero) two one) two one := by
  have hz : Γ ⊢[PRAAx] lt (zero : PTm n) one := le_refl one
  have ne : Γ ⊢[PRAAx] neg ((one : PTm n) ≐ zero) := Order.ne_symm (Common.ne_of_lt hz)
  have e := (colOfMat_at (Γ := Γ) (identityMat two) zero two zero low).eqTrans
    (identityMat_diag _ _ _ low low (.eqRefl _))
  have f := (colOfMat_at (identityMat two) zero two one high).eqTrans
    (identityMat_off _ _ _ high low ne)
  apply column_eq
  · apply rationalEq_symm
    exact rationalEq_trans (rationalEq_of_eq ((scaleMat_at _ _ _ _ _ _ low hz).eqTrans
      ((multiply_congr (.eqRefl _) e).eqTrans (multiply_one_right _)))) (rationalEq_recode _)
  · exact rationalEq_trans z (rationalEq_of_eq ((scaleMat_at _ _ _ _ _ _ high hz).eqTrans
      ((multiply_congr (.eqRefl _) f).eqTrans (multiply_zero_right _))).eqSymm)

#print axioms fixed_second
#print axioms first_line

end LeanProofs.IPRA.Analysis.RationalTwoByTwo
