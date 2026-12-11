import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaReciprocalOriginalMajorants
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaReciprocalDetectorFold

/-! The compact portion of the original low-time Mellin sum is
bounded by the unchanged detector score once the finite Poisson
comparison is supplied at each original right endpoint. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaReciprocalOriginalFold

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianEuclideanDistanceName (fraction)
open GaussianRationalFiniteSum (sum)
open GaussianRationalMetric (bounded)
open RationalArgmin (rationalLE)
open RationalArithmetic (add)
open TwistThetaAmplitudes (unitAmplitudes)
open TwistThetaLeftMellinPowerNorm (halfReal)
open TwistThetaPanelSchedule (mesh precision)
open TwistThetaReciprocalDetectorClock (normClock)
open TwistThetaReciprocalDetectorFold (compact_fold_bound)
open TwistThetaReciprocalDetectorRange (refinement)
open TwistThetaReciprocalOriginalMajorants (poissonRows original_rows_dominated)
open TwistThetaReciprocalOriginalRows (originalBody originalData)
open TwistThetaRefinedGridQuadrature (refinedGrid)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Transfer the original detector's finite cap to the actual
low-time source sum on the compact reflected interval. -/
theorem original_compact_bound (f g : PTm 2) (P V A L N S K T H Hpow prime k p q x y z w B C D : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hV : Γ ⊢[PRAAx] le one V) (hA : Γ ⊢[PRAAx] le one A)
    (hN : Γ ⊢[PRAAx] le one N) (hS : Γ ⊢[PRAAx] le one S)
    (hK : Γ ⊢[PRAAx] le one K) (hT : Γ ⊢[PRAAx] le one T) (hH : Γ ⊢[PRAAx] le one H)
    (hB : Γ ⊢[PRAAx] le one B) (hD : Γ ⊢[PRAAx] le one D)
    (powerLate : Γ ⊢[PRAAx] le (two*H) Hpow) (half : Γ ⊢[PRAAx] halfReal w B)
    (below : Γ ⊢[PRAAx] le ((A+L)*T) V) (conductor : Γ ⊢[PRAAx] le P (T*T))
    (ceiling : Γ ⊢[PRAAx] le V (num 16*(P*A)))
    (hk : Γ ⊢[PRAAx] le k one) (lowCoefficients : Γ ⊢[PRAAx] unitAmplitudes f N x)
    (highCoefficients : Γ ⊢[PRAAx] unitAmplitudes g S y)
    (meshPaid : Γ ⊢[PRAAx] le (mesh S (normClock T H) z*((num 16*num 16)*P)) V)
    (clockQ : Γ ⊢[PRAAx] le (precision S (normClock T H)) q)
    (poisson : Γ ⊢[PRAAx] poissonRows f g P V A L N S prime k p q x y z T H)
    (detector : Γ ⊢[PRAAx] rationalLE
      (add (refinedGrid g S prime K T (refinement P V A L) k q y z H) (fraction (num 32) H)) (fraction C D)) :
    Γ ⊢[PRAAx] bounded
      (sum (originalBody f) L (originalData N prime A V k p x z Hpow V w B)) (C*H+num 32*D) (H*D) := by
  let d := originalData N prime A V k p x z Hpow V w B
  have floor : Γ ⊢[PRAAx] le (P*(A+L)) (T*V) :=
    le_trans (mul_le_mul_right (A+L) conductor)
      (le_congr (by ipra_ring) (.eqRefl _) (mul_le_mul_left T below))
  have majorant := original_rows_dominated f g P V A L N S prime k p q x y z T H Hpow w B
    hP hV hA hN hT hH hB powerLate half below conductor hk lowCoefficients poisson
  exact compact_fold_bound g (originalBody f) P V A L K T S H prime k q q y z d C D
    hP hV hA hK hT hS hH hD floor ceiling hk highCoefficients meshPaid clockQ clockQ detector majorant

#print axioms original_compact_bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaReciprocalOriginalFold
