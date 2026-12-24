import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIntegerPrimeQuotient
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixProducts

/-! # Integer matrix equations from a factorization of a prime scalar

Given J C = pI, solve J X = B using X = C B / p. It suffices to
check that C B vanishes modulo p. This works for rectangular factors
and requires no rank calculation. -/

set_option autoImplicit false
set_option maxHeartbeats 750000

namespace LeanProofs.IPRA.Analysis.RationalIntegralBlocks

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalDivision (rationalEq_refl rationalEq_of_eq)
open RationalLocalInversion (scaleMat subst_scaleMat scaleMat_mul_left scaleMat_mul_right
  scaleMat_congr_matEq)
open RationalLocalModuleLength (peDivRect pInvPow subst_pInvPow scaleMat_pInvPow_pPow)
open RationalMatrixAlgebra
open RationalMatrixValuation (pPow_one)
open RationalSignedInteger (natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p J C B m s r : PTm n}

def primeSolution (p C B s m r : PTm n) :=
  scaleMat (pInvPow p one) (matMul C B s m r) s r
ipra_subst primeSolution [subst_scaleMat,subst_pInvPow,subst_matMul]

theorem prime_solution (B r : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (fac : Γ ⊢[PRAAx] matEq (matMul J C m s m)
      (scaleMat (natCode p) (identityMat m) m m) m m) :
    Γ ⊢[PRAAx] matEq (matMul J (primeSolution p C B s m r) m s r) B m r := by
  let Q := pInvPow p one
  have product := matEq_trans (matMul_replace_left B r fac)
    (matEq_trans (scaleMat_mul_right (natCode p) (identityMat m) B m m r)
      (scaleMat_congr_matEq (rationalEq_of_eq (pPow_one p).eqSymm) (matMul_id_left B m r)))
  exact matEq_trans (scaleMat_mul_left Q J (matMul C B s m r) m s r)
    (matEq_trans (scaleMat_congr_matEq (rationalEq_refl Q) product)
      (scaleMat_pInvPow_pPow p one B m r hp))

theorem solution_integer (hp : Γ ⊢[PRAAx] prime p)
    (ic : Γ ⊢[PRAAx] integerRect C s m) (ib : Γ ⊢[PRAAx] integerRect B m r)
    (vanish : Γ ⊢[PRAAx] peDivRect p one (matMul C B s m r) s r) :
    Γ ⊢[PRAAx] integerRect (primeSolution p C B s m r) s r :=
  integer_quotient hp (integer_mul ic ib) vanish

#print axioms subst_primeSolution
#print axioms prime_solution
#print axioms solution_integer

end LeanProofs.IPRA.Analysis.RationalIntegralBlocks
