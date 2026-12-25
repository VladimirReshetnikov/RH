import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalEvaluationRadius
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalComplexFormError
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixProducts

/-! # Pairing and outer product cells on standard columns -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1200000

namespace LeanProofs.IPRA.Analysis.RationalRowEvaluation

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalRowIndependence (transpose transpose_lookup)
open RationalArgmin (rationalEq)
open RationalArithmetic (multiply)
open RationalDivision (rationalEq_trans rationalEq_of_eq multiply_rationalEq_congr)
open RationalFunctionalPairing (form form_cell outer)
open RationalMatrixAlgebra (matMul matEq_at matEq_symm matMul_congr_left matMul_replace_right
  matMul_cell_single)
open RationalStarAlgebraTraceForm (stdCol algMul regRep_stdCol)

variable {n : ℕ} {Γ : List (Fm PTm n)} {d i j : PTm n}

theorem standard_form (E R : PTm n) (hi : Γ ⊢[PRAAx] lt i d) (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] rationalEq (cell (form E d R) i j)
      (dot R d (algMul E d (stdCol d i) (stdCol d j))) := by
  have basis := matMul_congr_left (stdCol d j) d d one (matEq_symm (regRep_stdCol E d i hi))
  exact rationalEq_trans (rationalEq_of_eq (form_cell E R hi hj))
    (rationalEq_trans (standard_dot (matMul R (entry E i) one d d) hj)
      (matEq_at (matMul_replace_right R one basis) (le_refl one) (le_refl one)))

theorem standard_outer (R S : PTm n) (hi : Γ ⊢[PRAAx] lt i d) (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] rationalEq (cell (outer R S d) i j)
      (multiply (dot R d (stdCol d i)) (dot S d (stdCol d j))) := by
  have single : Γ ⊢[PRAAx] cell (outer R S d) i j ≐
      multiply (cell (transpose R one d) i zero) (cell S zero j) := by
    unfold outer
    refine matMul_cell_single hi hj (le_refl one) ?_
    ipra_enter [hk,hne]
    exact .botE _ (hne.impE (Order.eq_zero_of_lt_one hk))
  have left := rationalEq_trans (rationalEq_of_eq (transpose_lookup R one d i zero hi (le_refl one)))
    (standard_dot R hi)
  exact rationalEq_of_eq (single.eqTrans (multiply_rationalEq_congr left (standard_dot S hj)))

#print axioms standard_form
#print axioms standard_outer

end LeanProofs.IPRA.Analysis.RationalRowEvaluation
