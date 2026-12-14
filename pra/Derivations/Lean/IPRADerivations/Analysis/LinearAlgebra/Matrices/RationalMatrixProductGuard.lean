import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixProductDeterminant
import IPRADerivations.Core.RewriteTactics

/-! Each in-range entry of a rational matrix product is a normalized finite sum. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalMatrixProductGuard

open_ipra
open GaussianPolynomialDeterminantTerms (cell)
open RationalMatrixProductDeterminant (product product_cell)
open RationalNormalForm (wellFormed subst_wellFormed)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem product_cell_guard (A B m i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] wellFormed (cell (product A B m) i j) := by
  ipra_rw [product_cell A B m i j hi hj] using [subst_wellFormed]
  exact RationalFiniteSum.sum_well_formed _ _ _

#print axioms product_cell_guard

end LeanProofs.IPRA.Analysis.RationalMatrixProductGuard
