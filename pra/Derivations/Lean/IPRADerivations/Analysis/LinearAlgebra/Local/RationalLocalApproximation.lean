import IPRADerivations.Analysis.LinearAlgebra.Local.RationalAwayLevel
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLevelMultiple
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalUnitClearing

/-! # A rational correction supported at one prime

Clear the q-denominators using qᵃ. On the resulting q-integral matrix
apply an integer multiplier which clears every other denominator and
is 1 modulo q^(a+1). Dividing back by qᵃ leaves one digit of agreement
at q and preserves integrality away from q. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalLocalApproximation

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalColumnDenominator (patchFactor subst_patchFactor patchFactor_residue patchFactor_integral)
open RationalLocalInversion (clearMatExp subst_clearMatExp)
open RationalLocalModuleLength (pInvPow subst_pInvPow)
open RationalMatrixAlgebra
open RationalMatrixScaling (scaleMat subst_scaleMat scaleMat_one integralRect_scaleMat)
open RationalMatrixValuation
open RationalPrimeValuationOrder (not_dvd_one_of_prime)
open RationalSignedInteger (natCode subst_natCode)
open RationalSlicedFrame (integral_inverse_away)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def correction (q A r s : PTm n) :=
  let a := clearMatExp q A r s
  let X := scaleMat (natCode (pw q a)) A r s
  let c := patchFactor q (a+one) one X r s
  scaleMat (pInvPow q a) (scaleMat (natCode c) X r s) r s

ipra_subst correction [subst_clearMatExp,subst_scaleMat,subst_natCode,subst_patchFactor,
  subst_pInvPow,pw,subst_ap2]

theorem correction_precise (q A r s : PTm n) (hq : Γ ⊢[PRAAx] prime q) :
    Γ ⊢[PRAAx] modAt q one (correction q A r s) A r s := by
  let a := clearMatExp q A r s
  let X := scaleMat (natCode (pw q a)) A r s
  let c := patchFactor q (a+one) one X r s
  have ix : Γ ⊢[PRAAx] integralRect q X r s := RationalEntryExpansion.of_exponent hq (le_refl a)
  have res := patchFactor_residue hq (le_add_left one a) (not_dvd_one_of_prime hq) ix
  exact cancelPowerAt (e := a) hq (congrAt hq (reduceAt c (a+one) hq ix)
    (clear_power_inverse a _ r s hq)
    (matEq_trans (nat_scale_congr X r s res) (scaleMat_one X r s)))

theorem correction_here (q A r s : PTm n) (hq : Γ ⊢[PRAAx] prime q) :
    Γ ⊢[PRAAx] modAt q zero (correction q A r s) A r s :=
  lowerAt (zero_le one) (correction_precise q A r s hq)

theorem correction_away (q A r s p : PTm n) (hq : Γ ⊢[PRAAx] prime q)
    (hp : Γ ⊢[PRAAx] prime p) (hne : Γ ⊢[PRAAx] neg (p ≐ q)) :
    Γ ⊢[PRAAx] integralRect p (correction q A r s) r s := by
  have nd : Γ ⊢[PRAAx] neg (dvd p q) :=
    .impI (.impE hne.wk (prime_eq_of_dvd hq.wk hp.andE₁.wk Prf.hyp0))
  exact integralRect_scaleMat _ _ _ r s hp (integral_inverse_away _ hq hp nd)
    (patchFactor_integral q _ one _ r s hp)

#print axioms subst_correction
#print axioms correction_precise
#print axioms correction_here
#print axioms correction_away

end LeanProofs.IPRA.Analysis.RationalLocalApproximation
