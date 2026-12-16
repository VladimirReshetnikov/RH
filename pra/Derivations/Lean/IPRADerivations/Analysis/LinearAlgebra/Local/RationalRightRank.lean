import IPRADerivations.Analysis.LinearAlgebra.Local.RationalSelectedProjection

/-! # Invariance of the selected rank

An invertible change of columns gives factorizations in both directions.
For two positive metrics each selected family spans the same columns,
so the respective dimensions bound each other. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalIntegralProjection

open_ipra
open RationalIdentityMetric (sym pivots)
open RationalIndependentColumns (selectedRank selected_factorization rank_of_factor rank_nullity)
open RationalMatrixAlgebra
open RationalPositiveDefiniteInverse (ratInv ratInv_mul_right)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalSymmetricFactorization (symmetric positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem rank_change (P S b m : PTm n) (nz : Γ ⊢[PRAAx] nonzero (determinant S m)) :
    Γ ⊢[PRAAx] rank (matMul P S b m m) b m ≐ rank P b m := by
  have back := matEq_trans (matMul_assoc P S (ratInv S m) b m m m)
    (matEq_trans (matMul_congr_right P b m m (ratInv_mul_right S m nz)) (matMul_id_right P b m))
  exact le_antisymm (rank_of_factor (sym b) (pivots b) (matEq_refl (matMul P S b m m) b m))
    (rank_of_factor (sym b) (pivots b) back)

theorem rank_metric (G P b m : PTm n) (sg : Γ ⊢[PRAAx] symmetric G b)
    (pg : Γ ⊢[PRAAx] positivePivots G b) :
    Γ ⊢[PRAAx] selectedRank G P b m ≐ rank P b m := by
  have std := selected_factorization (Γ := Γ) (identityMat b) P b m (sym b) (pivots b)
  have alt := selected_factorization G P b m sg pg
  exact le_antisymm (le_trans (rank_of_factor sg pg std.andE₂.andE₁)
    (le_of_eq_add (rank_nullity _ _ sg pg))) (rank_le alt.andE₂.andE₁)

#print axioms rank_change
#print axioms rank_metric

end LeanProofs.IPRA.Analysis.RationalIntegralProjection
