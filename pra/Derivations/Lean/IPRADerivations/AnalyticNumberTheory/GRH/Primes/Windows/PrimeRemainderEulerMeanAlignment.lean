import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderEulerMeanRows
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderPrincipalEulerAlignment
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderRealMeanName

/-! Read the complete normalized original mean from the retained
progression quotients and the variable strict-right principal Euler moment. -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderEulerMeanAlignment

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalMetric (distanceBounded qsub)
open PrimeRemainderEulerMeanRows (observation_against_euler_operand poleAndConstant strictRightEulerMean)
open PrimeRemainderPrincipalEulerAlignment (eulerPrecision rawPrecision report_against_principal_euler)
open PrimeRemainderPrincipalRatioAlignment (workingPrecision)
open PrimeRemainderPrincipalSlopeAlignment (stageFloor)
open PrimeRemainderRealMean (observation)
open PrimeRemainderRealMeanName (source)
open PrincipalRightVaryingMomentName (input nameF)
open PrincipalRightVaryingMomentProduct (namePrecision)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def principalPrecision (r q b : PTm n) : PTm n :=
  namePrecision (eulerPrecision r q) b

def principalReport (r q J b g : PTm n) : PTm n :=
  stageFloor (workingPrecision (rawPrecision r q b) q J) q J b g

def eulerObservation (s t q d b g : PTm n) : PTm n :=
  let E := ap2 nameF t (input q (b+g) b zero zero b zero)
  qsub (strictRightEulerMean s q d b g E) (poleAndConstant q b g)

/-- An independent late principal Euler observation replaces the actual
principal report in the whole normalized augmented character sum. -/
theorem observation_against_euler_mean (r s t u q d J b g : PTm n)
    (hs : Γ ⊢[PRAAx] source q d J b g)
    (ht : Γ ⊢[PRAAx] le (principalPrecision r q b) t)
    (hu : Γ ⊢[PRAAx] le (principalReport r q J b g) u) :
    Γ ⊢[PRAAx] distanceBounded (observation s u q d J b g)
      (eulerObservation s t q d b g) one (unit r) :=
  observation_against_euler_operand s u q d J b g _ one (unit r) hs.andE₁.andE₁ (unit_positive r)
    (report_against_principal_euler r t q J u b g hs.andE₁.andE₁ hs.andE₂.andE₁ hs.andE₂.andE₂.andE₁
      hs.andE₂.andE₂.andE₂.andE₂ ht hu)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderEulerMeanAlignment
