import IPRADerivations.Analysis.LinearAlgebra.Local.RationalRowTransport
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLocalInversion

/-! # A locally integral action has integral determinant on every stable subspace

The columns spanning the subspace need only be linearly independent.
The local row basis changes coordinates to make the restriction integral.
No denominator estimate for the columns or determinant is required. -/

set_option autoImplicit false
set_option maxHeartbeats 490000

namespace LeanProofs.IPRA.Analysis.RationalLocalLattice

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalAlgebra (multiply_commutative)
open RationalArithmetic (multiply multiply_guard)
open RationalDeterminantPrimeIntegral (integral determinant_integral)
open RationalDivision (rationalEq_refl rationalEq_symm rationalEq_trans rationalEq_of_eq)
open RationalFullRankSolver (fullColumns leftInverse left_inverse)
open RationalIndependentColumns (right_of_equal_width)
open RationalLocalInversion (scaleMat scaleMat_mul_left scaleMat_mul_right scaleMat_congr_matEq
  determinant_scaleMat)
open RationalMatrixAlgebra
open RationalPrimeIntegralTransfer (integral_of_equal)
open RationalScalarDeterminantGaussianEmbedding (determinant determinant_well_formed)
open RationalScalarPowerGaussianEmbedding (power)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p V A C m k M : PTm n}

theorem integral_restriction (hp : Γ ⊢[PRAAx] prime p)
    (hv : Γ ⊢[PRAAx] fullColumns V m k)
    (act : Γ ⊢[PRAAx] matEq (matMul V C m k k) (matMul A V m m k) m k)
    (ha : Γ ⊢[PRAAx] integralRect p A m m) :
    Γ ⊢[PRAAx] integral p (determinant C k) := by
  let E := rowBasis p V m k
  let Z := leftInverse E k k
  have inv := right_of_equal_width (.eqRefl _) (left_inverse E k k (row_basis_full hp hv))
  exact integral_of_equal _ _ _ hp (determinant_well_formed C k)
    (rationalEq_symm (determinant_conj_inv E Z C k inv))
    (determinant_integral _ _ _ hp (integralMatrix_of_integralRect (row_transport hp hv hv act ha)))

theorem integral_scaled_restriction (hp : Γ ⊢[PRAAx] prime p)
    (hv : Γ ⊢[PRAAx] fullColumns V m k)
    (act : Γ ⊢[PRAAx] matEq (matMul V C m k k) (matMul A V m m k) m k)
    (ha : Γ ⊢[PRAAx] integralRect p (scaleMat M A m m) m m) :
    Γ ⊢[PRAAx] integral p (multiply (determinant C k) (power M k)) := by
  have h := matEq_trans (scaleMat_mul_left M V C m k k)
    (matEq_trans (scaleMat_congr_matEq (rationalEq_refl M) act)
      (matEq_symm (scaleMat_mul_right M A V m m k)))
  exact integral_of_equal _ _ _ hp (multiply_guard _ _)
    (rationalEq_trans (rationalEq_of_eq (multiply_commutative _ _))
      (rationalEq_symm (determinant_scaleMat M C k)))
    (integral_restriction hp hv h ha)

#print axioms integral_restriction
#print axioms integral_scaled_restriction

end LeanProofs.IPRA.Analysis.RationalLocalLattice
