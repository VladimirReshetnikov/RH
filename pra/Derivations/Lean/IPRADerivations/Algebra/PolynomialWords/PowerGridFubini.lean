import IPRADerivations.Algebra.PolynomialWords.PowerGrid
import IPRADerivations.Core.Fubini

/-! # Evaluating a weighted sum of polynomials

Each row contains the coefficients of one polynomial. Sum the columns
with arbitrary natural weights and evaluate. Equivalently, evaluate the
rows and take their weighted sum. -/

set_option autoImplicit false
set_option maxHeartbeats 960000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.Algebra.PolynomialWords.PowerGrid

open_ipra
open LeanProofs.IPRA.Fubini (row_pt col_pt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def kernel (w : PTm 2) (A : PTm 3) : PTm 3 :=
  inst2 w (var 0) (var 2) * A

def evaluated (w : PTm 2) (A : PTm 3) : PTm 3 :=
  inst3 (kernel w A) (var 0) (var 1) (sndT (var 2)) * pw (fstT (var 2)) (var 1)

theorem kernel_at (w : PTm 2) (A : PTm 3) (i j x : PTm n) :
    inst3 (kernel w A) i j x = inst2 w i x * inst3 A i j x := by
  ipra_eval [kernel]

theorem evaluated_at (w : PTm 2) (A : PTm 3) (i j x z : PTm n) :
    Γ ⊢[PRAAx] inst3 (evaluated w A) i j (pairT z x) ≐
      inst3 (kernel w A) i j x * pw z j := by
  rw [kernel_at]
  ipra_eval! [evaluated,pw,subst_inst3]

theorem column_term (w : PTm 2) (A : PTm 3) (M x z j : PTm n) :
    Γ ⊢[PRAAx] inst2 (pB (evaluated w A)) j (pairT M (pairT z x)) ≐
      inst2 (monomial (pB (kernel w A))) j (pairT z (pairT M x)) := by
  ipra_rw [pB_at,monomial_value,pB_at,mul_comm _ (pw z j)]
  refine sum_scale_bounded _ _ _ _ _ _ ?_
  ipra_enter [_hi]
  ipra_rw [col_pt,evaluated_at,col_pt]
  exact mul_comm _ _

theorem row_term (w : PTm 2) (A : PTm 3) (J x z i : PTm n) :
    Γ ⊢[PRAAx] inst2 (oB (evaluated w A)) i (pairT J (pairT z x)) ≐
      inst2 w i x * value (rowB A) J (pairT i x) z := by
  refine (oB_at _ _ _ _).eqTrans (sum_scale_bounded _ _ _ _ _ _ ?_)
  ipra_enter [_hj]
  ipra_rw [row_pt,evaluated_at,monomial_value,row_pt]
  rw [kernel_at]
  exact mul_assoc _ _ _

theorem evaluate_columns (w : PTm 2) (A : PTm 3) (M J x z : PTm n) :
    Γ ⊢[PRAAx] value (pB (kernel w A)) J (pairT M x) z ≐
      ap2 (sumF (oB (evaluated w A))) M (pairT J (pairT z x)) := by
  refine Prf.eqSymm ((fubini _ _ _ _).eqTrans (sum_congr_bounded _ _ _ _ _ ?_))
  ipra_enter [_hj]
  exact column_term _ _ _ _ _ _

#print axioms kernel_at
#print axioms evaluated_at
#print axioms column_term
#print axioms row_term
#print axioms evaluate_columns

end LeanProofs.IPRA.Algebra.PolynomialWords.PowerGrid
