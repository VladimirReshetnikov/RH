import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicActionVanish
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicConstantNorm

/-! # Integral and scalar actions in a monic quotient

Integral coefficients give an integral action matrix. A constant
representative acts by a scalar in the power basis. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open CyclotomicRowsIntegerCompanion (integerRows subst_integerRows)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianScalarDiagonalDeterminant (diagonal subst_diagonal)
open RationalBivariateGaussianEmbedding (embedded_row_shape)
open RationalGaussianEmbedding (embed subst_embed scalarZero subst_scalarZero)
open RationalMonicConstantNorm (constantValues subst_constantValues constant_matrix_cell)
open RationalRowSpanGaussianEmbedding (matrix subst_matrix)
open RationalSquareComposition (same sameRow)
open SpreadNeighborIntegral (integer)
open SpreadNeighborIntegralResidue (subst_holds)

variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace RationalMonicAction

theorem scalar_of_values (F G m d : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (h : Γ ⊢[PRAAx] constantValues (matrix G m one) m (embed scalarZero) d) :
    Γ ⊢[PRAAx] same (action F G m) (diagonal d m m) m := by
  unfold same sameRow
  ipra_enter [hi,hj] with [hm,h] using [subst_action,subst_diagonal,subst_constantValues,
    subst_matrix,subst_embed,subst_scalarZero,subst_cell]
  ipra_scope [i,j] sh Δ
  exact constant_matrix_cell (matrix (sh F) (sh m) one) (matrix (sh G) (sh m) one)
    (sh m) (embed scalarZero) (sh d) i j hm
    (embedded_row_shape _ _ _) (embedded_row_shape _ _ _) h hi hj

/-- Vanishing modulo one retains exactly the integrality part of a residue test. -/
theorem integer_at (F G m i j : PTm n)
    (hf : Γ ⊢[PRAAx] integerRows F m zero) (hg : Γ ⊢[PRAAx] integerRows G m zero)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] integer (cell (action F G m) i j) := by
  refine (action_vanishes F G m i j one (le_refl one) hf ?_ hi hj).andE₁
  ipra_enter [hb] with [hg] using [subst_integerRows,subst_holds,subst_embed,subst_cell]
  exact .andI (row_holds one _ _ _ hg hb).andE₁
    ((Division.rem_by_one _).eqTrans (Division.rem_by_one zero).eqSymm)

#print axioms scalar_of_values
#print axioms integer_at

end RationalMonicAction

end LeanProofs.IPRA.Analysis
