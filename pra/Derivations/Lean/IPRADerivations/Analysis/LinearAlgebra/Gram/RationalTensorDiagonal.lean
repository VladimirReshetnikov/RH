import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalMetricGramOrder
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalBorderScale
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalIdentityMetric
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalKroneckerProduct

/-! # Multiplying diagonal bounds under a Kronecker product

Only the second factor needs nonnegative diagonal entries, since the
upper bound for the first factor is already nonnegative. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalDeterminantOrder

open_ipra
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalL1 (nonnegative_of_lower)
open GaussianRationalSyntheticBounds (natCode natCode_nonnegative natCode_multiply natCode_congr)
open RationalAlgebra (multiply_congr multiply_monotone₂)
open RationalArgmin (rationalLE rationalLE_congr subst_rationalLE)
open RationalBorderScale (border subst_border)
open RationalDivision (rationalEq_symm)
open RationalIdentityMetric (sym pivots)
open RationalKroneckerProduct (matKron subst_matKron matKron_at kron_quo_lt lt_factor_right)
open RationalLocalInversion (scaleMat_at)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram subst_metricGram)
open RationalOrthogonalBasis (metricGram_diag_eq_quadForm)
open RationalPositiveDefiniteInverse (quadForm_nonneg rationalLE_of_rationalEq_right)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {A p q m k X Y N M i : PTm n}

theorem border_diag_at (N : PTm n) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] cell (border N m) i i ≐ natCode N :=
  (scaleMat_at (natCode N) _ _ _ _ _ hi hi).eqTrans
    ((multiply_congr (.eqRefl _) (identityMat_diag m i i hi hi (.eqRefl _))).eqTrans
      ((natCode_multiply N one).eqTrans (natCode_congr (Common.mul_one_right N))))

theorem tensor_diagonal_at (ga : Γ ⊢[PRAAx] diagLe A (border N m) m)
    (gb : Γ ⊢[PRAAx] diagLe (metricGram (identityMat q) Y q k) (border M k) k)
    (hi : Γ ⊢[PRAAx] lt i (m*k)) :
    Γ ⊢[PRAAx] rationalLE (cell (matKron A (metricGram (identityMat q) Y q k) m m k k) i i)
      (cell (border (N*M) (m*k)) i i) := by
  have hr := kron_quo_lt hi
  have hs := (div_mod_at (x := i) (lt_factor_right hi)).andE₂
  have pos := rationalLE_of_rationalEq_right
    (rationalEq_symm (metricGram_diag_eq_quadForm (identityMat q) Y q k _ hs))
    (quadForm_nonneg _ _ _ (sym q) (pivots q))
  have bound := multiply_monotone₂ _ _ _ _
    (nonnegative_of_lower _ _ (natCode_nonnegative zero) pos) (natCode_nonnegative N)
    (rationalLE_congr (.eqRefl _) (border_diag_at N hr) (diagLe_at ga hr))
    (rationalLE_congr (.eqRefl _) (border_diag_at M hs) (diagLe_at gb hs))
  exact rationalLE_congr (matKron_at _ _ _ _ _ _ i i hi hi).eqSymm
    ((natCode_multiply N M).eqTrans (border_diag_at (N*M) hi).eqSymm) bound

theorem tensor_diagonal (ga : Γ ⊢[PRAAx] diagLe (metricGram (identityMat p) X p m) (border N m) m)
    (gb : Γ ⊢[PRAAx] diagLe (metricGram (identityMat q) Y q k) (border M k) k) :
    Γ ⊢[PRAAx] diagLe (matKron (metricGram (identityMat p) X p m) (metricGram (identityMat q) Y q k)
      m m k k) (border (N*M) (m*k)) (m*k) := by
  unfold diagLe
  ipra_enter [hi] with [ga,gb] using [subst_diagLe,subst_border,subst_metricGram,
    subst_identityMat,subst_matKron,subst_cell,subst_rationalLE]
  exact tensor_diagonal_at ga gb hi

#print axioms tensor_diagonal_at
#print axioms tensor_diagonal

end LeanProofs.IPRA.Analysis.RationalDeterminantOrder
