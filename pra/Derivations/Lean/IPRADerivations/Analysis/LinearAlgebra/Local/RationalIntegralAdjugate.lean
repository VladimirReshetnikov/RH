import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCofactorScale

/-! # Integrality of the inverse scaled by the absolute determinant

The local adjugate is integral at each prime. Uniqueness of inverses
identifies its inverse with the fixed rational one, and changing sign
preserves integrality. The finite prime test then gives denominator one. -/

set_option autoImplicit false
set_option maxHeartbeats 560000

namespace LeanProofs.IPRA.Analysis.RationalIntegralAdjugate

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open GaussianRationalSyntheticBounds (natCode)
open RationalBlockTriangular (integralRect_matNeg)
open RationalDeterminantPrimeIntegral (integerMatrix determinant_denominator_one subst_integerMatrix)
open RationalIntegralBlocks (integer_of_rectTests integral_of_integer rectTests)
open RationalLocalExceptional (adjMat integralRect_adjMat matInv_unique)
open RationalLocalInversion (scaleMat wellFormedRect_scaleMat scaleMat_congr_matEq
  ratSmithInv ratSmithInv_mul_right)
open RationalMatrixAlgebra
open RationalPositiveDefiniteInverse (ratInv ratInv_mul_left)
open RationalPrimeValuation (nonzero subst_nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A p q : PTm n}

theorem local_integral (hq : Γ ⊢[PRAAx] prime q)
    (ia : Γ ⊢[PRAAx] integerMatrix A p)
    (nz : Γ ⊢[PRAAx] nonzero (determinant A p)) :
    Γ ⊢[PRAAx] integralRect q (adj A p) p p := by
  have inv := matInv_unique A (ratInv A p) (ratSmithInv q A p) p
    (ratInv_mul_left A p nz) (ratSmithInv_mul_right q A p hq nz)
  have signed := integralRect_adjMat q A p hq (integral_of_integer hq ia) nz
  have wf := wellFormedRect_scaleMat (Γ := Γ) (natCode (weight A p)) (ratInv A p) p p
  ipra_rcases magnitude_sign (determinant_denominator_one A p ia) as pos | neg
    with [inv,signed,wf,hq]
  · exact integralRect_congr_matEq q _ (adjMat q A p) p p hq wf
      (scaleMat_congr_matEq pos inv) signed
  exact integralRect_congr_matEq q _ _ p p hq wf
    (matEq_trans (scaleMat_congr_matEq neg inv) (negative_scale _ _ _ _))
    (integralRect_matNeg q _ p p hq signed)

theorem integral (ia : Γ ⊢[PRAAx] integerMatrix A p)
    (nz : Γ ⊢[PRAAx] nonzero (determinant A p)) :
    Γ ⊢[PRAAx] integerMatrix (adj A p) p := by
  apply integer_of_rectTests
  ipra_enter [_bound,hq] with [ia,nz] using [rectTests,subst_adj,subst_prime,subst_integralRect,
    subst_integerMatrix,subst_nonzero,subst_determinant]
  exact local_integral hq ia nz

#print axioms local_integral
#print axioms integral

end LeanProofs.IPRA.Analysis.RationalIntegralAdjugate
