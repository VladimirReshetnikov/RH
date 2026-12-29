import IPRADerivations.Analysis.LinearAlgebra.Local.RationalMatrixAlgebra
import IPRADerivations.Core.BinderTactics

/-! # Products at equal rows with different indices

Equal rational rows give identical codes in the product with a
common right factor, even if the input rows use different codes.
An identity row therefore selects a row of the right factor. -/

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 17500

namespace LeanProofs.IPRA.Analysis.RationalMatrixAlgebra

open_ipra


open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalArgmin (rationalEq)
open RationalArithmetic (subst_multiply)
open RationalDivision (multiply_rationalEq_congr rationalEq_refl rationalEq_of_eq rationalEq_trans)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A B M N K R i r j : PTm n}

theorem matMul_matching_rows (X : PTm n)
    (hi : Γ ⊢[PRAAx] lt i M) (hr : Γ ⊢[PRAAx] lt r R) (hj : Γ ⊢[PRAAx] lt j N)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift K) ⟶
      rationalEq (cell (Syn.shift A) (Syn.shift i) (var 0))
        (cell (Syn.shift B) (Syn.shift r) (var 0)))) :
    Γ ⊢[PRAAx] cell (matMul A X M K N) i j ≐ cell (matMul B X R K N) r j := by
  refine matMul_cell_ext hi hj hr hj ?_
  ipra_enter [hk] using [subst_multiply,subst_cell]
  exact multiply_rationalEq_congr (h.allOpen.wk.impE hk) (rationalEq_refl _)

theorem matMul_select_row (X : PTm n)
    (hi : Γ ⊢[PRAAx] lt i M) (hr : Γ ⊢[PRAAx] lt r K) (hj : Γ ⊢[PRAAx] lt j N)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift K) ⟶
      rationalEq (cell (Syn.shift A) (Syn.shift i) (var 0))
        (cell (Syn.shift (identityMat K)) (Syn.shift r) (var 0)))) :
    Γ ⊢[PRAAx] rationalEq (cell (matMul A X M K N) i j) (cell X r j) :=
  rationalEq_trans (rationalEq_of_eq (matMul_matching_rows X hi hr hj h))
    (matEq_at (matMul_id_left X K N) hr hj)

#print axioms matMul_matching_rows
#print axioms matMul_select_row

end LeanProofs.IPRA.Analysis.RationalMatrixAlgebra
