import IPRADerivations.Analysis.LinearAlgebra.Local.RationalColumnScale
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalImageTransport
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalMatrixDenominator
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPrecisionCongruence
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.NonzeroResidue

/-! # A multiple clearing the level and preserving one prime-power residue

Multiply the level D and a common denominator by their product's
inverse modulo p^k. The resulting factor is 1 modulo p^k whenever
the input is p-integral and p does not divide D. The exact integral
quotient after dividing the scaled matrix by D works at every prime. -/

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 17500

namespace LeanProofs.IPRA.Analysis.RationalColumnDenominator

open_ipra

open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic (primePowerInverse
  subst_primePowerInverse prime_power_inverse prime_not_dvd_mul)
open RationalDivision (rationalEq_refl)
open RationalImageTransport (integer_scale)
open RationalIntegralBlocks (integerRect integral_of_integer)
open RationalMatrixAlgebra
open RationalMatrixScaling (scaleMat subst_scaleMat scaleMat_congr_matEq scaleMat_comm
  wellFormedRect_scaleMat)
open RationalMatrixValuation (nat_scale_mul)
open RationalSignedInteger (natCode subst_natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p k D X m r q : PTm n}

def patchFactor (p k D X m r : PTm n) :=
  let c := D * scale X m r
  primePowerInverse p k c * c

def patchQuotient (p k D X m r : PTm n) :=
  let s := scale X m r
  let i := primePowerInverse p k (D*s)
  scaleMat (natCode i) (scaleMat (natCode s) X m r) m r

ipra_subst patchFactor [subst_primePowerInverse,subst_scale]
ipra_subst patchQuotient [subst_scaleMat,subst_natCode,subst_primePowerInverse,subst_scale]

theorem patchFactor_residue (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le one k)
    (hd : Γ ⊢[PRAAx] neg (dvd p D)) (ix : Γ ⊢[PRAAx] integralRect p X m r) :
    Γ ⊢[PRAAx] rem (patchFactor p k D X m r) (pw p k) ≐ one :=
  prime_power_inverse p k (D * scale X m r) hp hk
    (prime_not_dvd_mul hp hd (scale_unit p X m r hp ix))

theorem patchQuotient_integer (p k D X m r : PTm n) :
    Γ ⊢[PRAAx] integerRect (patchQuotient p k D X m r) m r :=
  integer_scale (primePowerInverse p k (D * scale X m r)) (RationalMatrixDenominator.integer X m r)

theorem patchFactor_multiple (p k D X m r : PTm n) :
    Γ ⊢[PRAAx] matEq (scaleMat (natCode (patchFactor p k D X m r)) X m r)
      (scaleMat (natCode D) (patchQuotient p k D X m r) m r) m r := by
  let s := scale X m r
  let i := primePowerInverse p k (D*s)
  exact ipra_chain matEq_trans [matEq_symm (nat_scale_mul i (D*s) X m r),
    scaleMat_congr_matEq (rationalEq_refl (natCode i)) (matEq_symm (nat_scale_mul D s X m r)),
    scaleMat_comm (natCode i) (natCode D) (scaleMat (natCode s) X m r) m r]

theorem patchFactor_integral (p k D X m r : PTm n) (hq : Γ ⊢[PRAAx] prime q) :
    Γ ⊢[PRAAx] integralRect q (scaleMat (natCode (patchFactor p k D X m r)) X m r) m r :=
  integralRect_congr_matEq _ _ _ _ _ hq (wellFormedRect_scaleMat _ _ _ _)
    (patchFactor_multiple p k D X m r)
    (integral_of_integer hq (integer_scale D (patchQuotient_integer p k D X m r)))

#print axioms patchFactor_residue
#print axioms patchQuotient_integer
#print axioms patchFactor_multiple
#print axioms patchFactor_integral

end LeanProofs.IPRA.Analysis.RationalColumnDenominator
