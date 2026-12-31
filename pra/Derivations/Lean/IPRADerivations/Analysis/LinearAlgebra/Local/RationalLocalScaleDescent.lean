import IPRADerivations.Analysis.LinearAlgebra.Local.RationalNaturalCongruence
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalValuationClearing

/-! # Removing one prime factor from a cleared denominator -/

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 950000

namespace LeanProofs.IPRA.Analysis.RationalMatrixValuation

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalLocalModuleLength (pPow subst_pPow)
open RationalMatrixAlgebra
open RationalMatrixScaling (scaleMat subst_scaleMat scaleMat_one wellFormedRect_scaleMat)
open RationalSignedInteger (natCode subst_natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p X m r i : PTm n}

theorem zero_scale_bound (hp : Γ ⊢[PRAAx] prime p)
    (z : Γ ⊢[PRAAx] integralRect p (scaleMat (pPow p zero) X m r) m r) :
    Γ ⊢[PRAAx] bound p X m r (ZT.ofNat zero) := by
  ipra_rw [pPow_code,pw_zero] at z using [subst_integralRect,subst_scaleMat,subst_natCode]
  exact of_equal hp (matEq_symm (scaleMat_one _ _ _)) (of_integral hp z)

theorem cancel_next_scale (hp : Γ ⊢[PRAAx] prime p)
    (v : Γ ⊢[PRAAx] bound p (scaleMat (pPow p (succ i)) X m r) m r (ZT.ofNat one)) :
    Γ ⊢[PRAAx] integralRect p (scaleMat (pPow p i) X m r) m r := by
  refine integral_of_bound hp (wellFormedRect_scaleMat _ _ _ _) (cancel_scale (e := one) hp ?_)
  ipra_rw [pPow_code p one,Common.pw_one,pPow_code p i] using
    [subst_bound,subst_scaleMat,subst_natCode]
  ipra_rw [pPow_code,pw_succ] at v using [subst_bound,subst_scaleMat,subst_natCode,pw]
  exact of_equal hp (matEq_trans (nat_scale_mul _ _ _ _ _) (nat_scale_congr _ _ _ (mul_comm _ _))) v

#print axioms zero_scale_bound
#print axioms cancel_next_scale

end LeanProofs.IPRA.Analysis.RationalMatrixValuation
