import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderSharedScanSchedule
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.SignedGammaDyadicFineClock
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.RetainedReportRadiusBudget

/-! A polynomial cutoff demand gives a linear bound on the original
scan ratio in the dyadic fine-grid exponent. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderDyadicScanClock

open_ipra
open LeanProofs.IPRA.Analysis
open CenteredGeometricPrimeLiteralDirections (literalError)
open CenteredGeometricPrimePhysicalWindow (linearMassCap)
open SignedGammaPhysicalWindowClock (splitCost)
open SignedGammaSharpPhysicalStep (fineFloor)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDescentClockArithmetic (power_composition)
open GaussianRootSchedule (binaryLength binary_length_correct)
open PrimeRemainderMeshChargePayment (chargeTarget)
open PrimeRemainderSharedScanSchedule (chartPrimePrecision sharedRatio sharedTarget)
open PrimeRemainderZerothGridSchedule (horizonRatio)
open RetainedReportRadiusBudget (binary_length_le_of_unit)
open SignedGammaDyadicFineClock (paidFineIndex paid_fine_clock)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def targetCoefficient (A W B : PTm n) : PTm n := W*A+num 4*A*A+B

private def constantCost (A W B : PTm n) : PTm n :=
  num 2+binaryLength A+binaryLength (num 40*succ A)+binaryLength (targetCoefficient A W B)

private def linearCost (K e : PTm n) : PTm n := succ K+(succ K+e)

/-- This scan coefficient is fixed before choosing the fine
denominator. It depends on the supplied polynomial cutoff envelope. -/
def scanCoefficient (A K W B e : PTm n) : PTm n :=
  succ (two*(constantCost A W B+linearCost K e))

private theorem target_bound (A K W B e Q demand : PTm n)
    (hQ : Γ ⊢[PRAAx] le one Q)
    (hDemand : Γ ⊢[PRAAx] le demand (B*pw Q e)) :
    Γ ⊢[PRAAx] le (sharedTarget A W (pw Q (succ K)) demand)
      (targetCoefficient A W B*pw Q (succ K+e)) := by
  let J := pw Q (succ K+e)
  let D := pw Q (succ K)
  have chart := pw_le_pw_exp hQ (le_add_right (succ K) e)
  have extra := le_trans hDemand (mul_le_mul_left B (pw_le_pw_exp hQ (le_add_left e (succ K))))
  have charge := add_le_add₂ (mul_le_mul_left (W*A) chart) (mul_le_mul_left (num 4*A*A) chart)
  change Γ ⊢[PRAAx] le (W*A*D+num 4*A*A*D+demand) (targetCoefficient A W B*J)
  exact le_congr (.eqRefl _) (by dsimp only [targetCoefficient]; ipra_ring) (add_le_add₂ charge extra)

/-- Read the actual shared scan budget at a dyadic fine denominator. -/
theorem scan_ratio_le_linear (A K W B e t demand : PTm n)
    (hDemand : Γ ⊢[PRAAx] le demand (B*pw (unit t) e)) :
    Γ ⊢[PRAAx] le (succ (sharedRatio A W (pw (unit t) (succ K)) demand))
      (succ t*scanCoefficient A K W B e) := by
  let Q := unit t
  let D := pw Q (succ K)
  let X := sharedTarget A W D demand
  let C := targetCoefficient A W B
  let c := constantCost A W B
  let l := linearCost K e
  have dPower : Γ ⊢[PRAAx] D ≐ unit (t*succ K) := power_composition two t (succ K)
  have dBits := binary_length_le_of_unit D (t*succ K) (le_congr dPower.eqSymm (.eqRefl _) (le_refl _))
  have target := target_bound A K W B e Q demand (unit_positive t) hDemand
  have powerRead : Γ ⊢[PRAAx] unit (binaryLength C)*pw Q (succ K+e) ≐
      unit (binaryLength C+t*(succ K+e)) :=
    (congrMul (.eqRefl _) (power_composition two t (succ K+e))).eqTrans
      (pw_add two (binaryLength C) (t*(succ K+e))).eqSymm
  have upper : Γ ⊢[PRAAx] le X (unit (binaryLength C+t*(succ K+e))) :=
    le_trans target (le_congr (.eqRefl _) powerRead (mul_le_mul_right _ (binary_length_correct C).andE₁))
  have bits := binary_length_le_of_unit X _ upper
  have precision : Γ ⊢[PRAAx] le (succ (chartPrimePrecision A D)) (num 2+t*succ K+binaryLength A) :=
    le_congr (.eqRefl _) (by ipra_ring)
      (Order.succ_le_succ (add_le_add_right (binaryLength A) (Order.succ_le_succ dBits)))
  have sum := add_le_add₂ (add_le_add_right (binaryLength (num 40*succ A)) precision) bits
  have cost : Γ ⊢[PRAAx] le (succ (sharedRatio A W D demand)) (succ (two*(c+t*l))) := by
    unfold sharedRatio horizonRatio
    apply Order.succ_le_succ
    apply mul_le_mul_left two
    exact le_congr (.eqRefl _) (by dsimp only [c, l, constantCost, linearCost, C]; ipra_ring) sum
  have product : Γ ⊢[PRAAx] le (succ (two*(c+t*l))) (succ t*scanCoefficient A K W B e) := by
    refine le_of_eq_add (d := two*l+t*(one+two*c)) ?_
    dsimp only [scanCoefficient]
    ipra_ring
  exact le_trans cost product

def fineIndex (a K W B e E C extra : PTm n) : PTm n :=
  paidFineIndex a K (scanCoefficient (pw a (num 3)) K W B e) E C extra

/-- The explicit fine mesh pays the physical step and moment error
for its own induced scan. The cutoff demand can be any value inside
the supplied independent polynomial envelope. -/
theorem cofinal_fine_clock (a K W B e E C extra demand : PTm n) :
    let t := fineIndex a K W B e E C extra
    let Q := unit t
    let A := pw a (num 3)
    let T := succ (sharedRatio A W (pw Q (succ K)) demand)
    (Γ ⊢[PRAAx] le demand (B*pw Q e)) →
    (Γ ⊢[PRAAx] le one Q ⋏ le (fineFloor a T) Q ⋏
      le (splitCost K (literalError a K T E (linearMassCap A T C))) Q ⋏ le extra Q) := by
  intro t Q A T hDemand
  exact paid_fine_clock a K (scanCoefficient A K W B e) E C extra T
    (scan_ratio_le_linear A K W B e t demand hDemand)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderDyadicScanClock
