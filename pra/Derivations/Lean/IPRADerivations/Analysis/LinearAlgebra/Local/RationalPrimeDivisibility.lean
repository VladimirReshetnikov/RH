import IPRADerivations.Analysis.LinearAlgebra.Local.RationalValuationProduct
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLocalModuleLength

/-! # Prime-power division and valuation bounds on rational matrices -/

set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalMatrixValuation

open_ipra

open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open GaussianPolynomialDeterminantTerms (subst_cell)
open RationalDeterminantPrimeIntegral (subst_integral)
open RationalLocalInversion (scaleMat subst_scaleMat scaleMat_at)
open RationalLocalModuleLength (peDivRect subst_peDivRect peDivRect_at subst_pInvPow
  integral_mul_pInvPow_of_atLeast
  peDivRect_scale_pPow pPow pInvPow subst_pPow scaleMat_pInvPow_pPow)
open RationalMatrixAlgebra
open RationalPrimeSumFloor (subst_atLeast)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p A m k e : PTm n}

theorem divide_integral (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] bound p A m k (ZT.ofNat e)) :
    Γ ⊢[PRAAx] integralRect p (scaleMat (pInvPow p e) A m k) m k := by
  unfold integralRect integralRectRow
  ipra_enter [hi,hj] with [hp,h] using [subst_prime,subst_bound,subst_scaleMat,subst_pInvPow,
    subst_integral,subst_cell]
  exact integral_congr (.eqRefl _) (scaleMat_at _ _ _ _ _ _ hi hj).eqSymm
    (integral_mul_pInvPow_of_atLeast _ _ _ hp (cell_bound h hi hj))

theorem bound_of_divisible (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] peDivRect p e A m k) : Γ ⊢[PRAAx] bound p A m k (ZT.ofNat e) := by
  unfold bound boundRow
  ipra_enter [hi,hj] with [hp,h] using [subst_prime,subst_peDivRect,subst_atLeast,subst_cell]
  exact peDivRect_at hp h hi hj

theorem scaled_bound (e : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] integralRect p A m k) :
    Γ ⊢[PRAAx] bound p (scaleMat (pPow p e) A m k) m k (ZT.ofNat e) :=
  bound_of_divisible hp (peDivRect_scale_pPow hp h)

theorem cancel_scale (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] bound p (scaleMat (pPow p e) A m k) m k (ZT.ofNat e)) :
    Γ ⊢[PRAAx] bound p A m k (ZT.ofNat zero) :=
  of_equal hp (matEq_symm (scaleMat_pInvPow_pPow _ _ _ _ _ hp))
    (of_integral hp (divide_integral hp h))

#print axioms divide_integral
#print axioms bound_of_divisible
#print axioms cancel_scale

end LeanProofs.IPRA.Analysis.RationalMatrixValuation
