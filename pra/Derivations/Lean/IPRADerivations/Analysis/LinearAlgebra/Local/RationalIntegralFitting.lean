import IPRADerivations.Analysis.LinearAlgebra.Local.RationalHornerDenominators
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalHornerScaling
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCommonCharacteristic
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalStablePolynomial
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalFittingScaling

/-! # Integral polynomial representatives of a scaled stable projector

The first m power traces of the chosen representative determine
the polynomial. The matrix under test can first be multiplied by
a positive natural number to clear denominators. The second scale
clears the polynomial coefficients and multiplies the projector. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 21900

namespace LeanProofs.IPRA.Analysis.RationalMatrixHorner

open_ipra


open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalCharacteristicVariation (coefficients common_characteristic)
open RationalCyclicAction (sameTraces)
open RationalDivision (rationalEq_refl)
open RationalMatrixAlgebra
open RationalMatrixScaling (scaleMat scaleMat_congr_matEq)
open RationalSignedInteger (natCode subst_natCode)
open RationalStableProjector (fitting fitting_nat_scale)
open RationalSumLinearity (scaledBody)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p a A b m U : PTm n}

def stableDepth (p m U : PTm n) :=
  coefficientDepth companionCoefficients p (pred m) (stableData coefficients m (pairT U m))

def stableArgs (p a m U : PTm n) :=
  pairT (natCode (pw p a)) (stableData coefficients m (pairT U m))

ipra_subst stableDepth [subst_coefficientDepth,PTm.subst_pred,subst_stableData,subst_pairT]
ipra_subst stableArgs [subst_pairT,subst_natCode,subst_ap2,subst_stableData]

theorem stable_coefficients (hp : Γ ⊢[PRAAx] prime p)
    (high : Γ ⊢[PRAAx] le (stableDepth p m U) a) :
    Γ ⊢[PRAAx] coefficientsIntegral (scaledBody companionCoefficients) p (pred m) (stableArgs p a m U) :=
  scaled_coefficientsIntegral hp high

theorem scaled_stable_polynomial (p a : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (hb : Γ ⊢[PRAAx] le one b)
    (tr : Γ ⊢[PRAAx] sameTraces U (scaleMat (natCode b) A m m) m) :
    Γ ⊢[PRAAx] matEq (scalarHorner (scaledBody companionCoefficients)
      (scaleMat (natCode b) A m m) m (pred m) (stableArgs p a m U) (succ (pred m)))
      (scaleMat (natCode (pw p a)) (fitting A m) m m) m m := by
  have e := matEq_trans (stable_polynomial hm (common_characteristic tr)) (fitting_nat_scale A m hb)
  exact matEq_trans (scalarHorner_scaled companionCoefficients _ m _ _ (le_refl (succ (pred m))))
    (scaleMat_congr_matEq (rationalEq_refl _) e)

#print axioms stable_coefficients
#print axioms scaled_stable_polynomial

end LeanProofs.IPRA.Analysis.RationalMatrixHorner
