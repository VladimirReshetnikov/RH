import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIntegralProduct
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalNaturalCongruence
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.TeichmullerCharacter

/-! # Exact integer quotients from a single prime test

For an integer matrix, divisibility by a power of p only needs to be
checked locally at p. At every other prime the divisor is a unit. -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.Analysis.RationalIntegralBlocks

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic (prime_not_dvd_power)
open RationalLocalInversion (scaleMat subst_scaleMat wellFormedRect_scaleMat)
open RationalLocalModuleLength (peDivRect subst_peDivRect pInvPow subst_pInvPow scaleMat_pPow_pInvPow)
open RationalMatrixAlgebra
open RationalMatrixValuation (integral_of_bound unscale natural_unit of_equal of_integral pPow_code)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p q k A m r : PTm n}

private theorem local_quotient (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] prime q)
    (x : Γ ⊢[PRAAx] integerRect A m r) (d : Γ ⊢[PRAAx] peDivRect p k A m r) :
    Γ ⊢[PRAAx] integralRect q (scaleMat (pInvPow p k) A m r) m r := by
  ipra_cases eq_or_ne q p as [eq,ne] with [hp,hq,x,d]
  · ipra_rw [eq] using [subst_integralRect,subst_scaleMat,subst_pInvPow]
    exact d
  have off : _ ⊢[PRAAx] neg (dvd q p) :=
    .impI (ne.wk.impE (prime_eq_of_dvd hp.wk hq.andE₁.wk .hyp0))
  have unit := natural_unit hq (pw_one_le (le_trans Common.one_le_two hp.andE₁) k)
    (prime_not_dvd_power q p k hq off)
  have cancel := scaleMat_pPow_pInvPow p k A m r hp
  ipra_rw [pPow_code] at cancel using [subst_matEq,subst_scaleMat]
  exact integral_of_bound hq (wellFormedRect_scaleMat _ _ _ _)
    (unscale hq unit (of_equal hq cancel (of_integral hq (integral_of_integer hq x))))

theorem integer_quotient (hp : Γ ⊢[PRAAx] prime p) (x : Γ ⊢[PRAAx] integerRect A m r)
    (d : Γ ⊢[PRAAx] peDivRect p k A m r) :
    Γ ⊢[PRAAx] integerRect (scaleMat (pInvPow p k) A m r) m r := by
  apply integer_of_rectTests
  ipra_enter [_bound,hq] with [hp,x,d] using [rectTests,subst_prime,subst_integerRect,
    subst_peDivRect,subst_integralRect,subst_scaleMat,subst_pInvPow]
  exact local_quotient hp hq x d

#print axioms integer_quotient

end LeanProofs.IPRA.Analysis.RationalIntegralBlocks
