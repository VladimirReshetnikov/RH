import IPRADerivations.Analysis.LinearAlgebra.Local.RationalEnergyIntegral

/-! # Integrality of the dual metric after clearing denominators

The same dual columns that clear the adjoint supply an integral
representative for the scaled inverse form. The ambient metric
and its denominator do not occur in this test. -/

set_option autoImplicit false
set_option maxHeartbeats 2350000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.RationalProjectedEnergy

open_ipra

open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open GaussianRationalRowIndependence (transpose)
open RationalArithmetic (multiply)
open RationalDeterminantPrimeIntegral (integral)
open RationalDivision (rationalEq_refl)
open RationalMatrixAlgebra
open RationalMatrixScaling (scaleMat scaleMat_congr_matEq scaleMat_scaleMat)
open RationalPositiveDefiniteInverse (ratInv ratInv_mul_right)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p H s a h E : PTm n}

theorem dual_columns (hn : Γ ⊢[PRAAx] nonzero (determinant H s))
    (dual : Γ ⊢[PRAAx] matEq (matMul (transpose E s s) H s s s)
      (scaleMat h (identityMat s) s s) s s) :
    Γ ⊢[PRAAx] matEq (transpose E s s) (scaleMat h (ratInv H s) s s) s s := by
  refine matEq_trans (matEq_symm (matMul_inverse_pair_right _ _ (ratInv_mul_right H s hn))) ?_
  ipra_mat_expr [dual]

theorem integral_dual_metric (hp : Γ ⊢[PRAAx] prime p)
    (hn : Γ ⊢[PRAAx] nonzero (determinant H s))
    (dual : Γ ⊢[PRAAx] matEq (matMul (transpose E s s) H s s s)
      (scaleMat h (identityMat s) s s) s s)
    (ie : Γ ⊢[PRAAx] integralRect p (scaleMat h E s s) s s)
    (ia : Γ ⊢[PRAAx] integral p a) :
    Γ ⊢[PRAAx] integralRect p (scaleMat (multiply a (multiply h h)) (ratInv H s) s s) s s := by
  have rep : Γ ⊢[PRAAx] matEq (transpose (scaleMat h E s s) s s)
      (scaleMat (multiply h h) (ratInv H s) s s) s s := by
    refine matEq_trans ?_ (scaleMat_scaleMat h h _ _ _)
    ipra_mat_expr [dual_columns hn dual]
  have eq := matEq_trans (scaleMat_congr_matEq (rationalEq_refl a) rep)
    (scaleMat_scaleMat a (multiply h h) _ _ _)
  ipra_mat_integral using matEq_symm eq

#print axioms dual_columns
#print axioms integral_dual_metric

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy
