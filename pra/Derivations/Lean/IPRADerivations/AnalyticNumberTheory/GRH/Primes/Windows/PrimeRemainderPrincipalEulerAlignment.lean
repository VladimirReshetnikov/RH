import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.RightLine.PrincipalRightVaryingMomentProduct
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderPrincipalEulerOperand

/-! A common cutoff and clocks for the actual regularized principal report
and the ordinary strictly-right principal Euler moment. -/

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderPrincipalEulerAlignment

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.DemandClosure (maximum maximum_left maximum_right)
open GaussianRationalHorner (canonical canonical_congr positive_product)
open GaussianRationalFiniteSum (sum_canonical)
open GaussianRationalMetric (distanceBounded qsub)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDominantPairAlgebra (radiusPoint)
open GaussianExponentialReference (unit_monotone)
open GaussianRootSchedule (binaryLength binary_length_correct)
open GaussianRootAdequacySchedule (binary_power_budget)
open PrimeRemainderPrincipalEulerOperand (report_against_euler_operand)
open PrimeRemainderPrincipalLogDerivative (reportStage)
open PrimeRemainderPrincipalRatioAlignment (rawFloor workingPrecision)
open PrimeRemainderPrincipalRealLogDerivative (collarScale logDerivative)
open PrimeRemainderPrincipalSlopeAlignment (bareCutoff phaseFloor reserve stageFloor weightFloor)
open PrincipalRightVaryingMomentName (input momentClock nameF sample_at)
open PrincipalRightVaryingMomentProduct (namePrecision named_product_against_logHead phaseClock sourceCutoff)
open RetainedVaryingEulerCutoffClock (clock_accepts_floor cutoffClock cutoff_clock_valid)
open PrimeRemainderRetainedDerivativeClock (cutoffBits rate shell tailOffset)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Every explicit finite cutoff is covered by increasing the precision
of the original derivative observation, without replacing its cutoff. -/
theorem requested_cutoff_le_bare (r q J b X : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (hr : Γ ⊢[PRAAx] le (binaryLength X) r) :
    Γ ⊢[PRAAx] le X (bareCutoff r q J b) := by
  let w := reserve r q J
  have ratePos : Γ ⊢[PRAAx] le one (rate b) := positive_product _ _ Common.one_le_two hb
  have reservePos : Γ ⊢[PRAAx] le r w := le_add_right _ _
  have offsetPos : Γ ⊢[PRAAx] le w (tailOffset w b) :=
    le_trans (le_trans (le_trans (le_add_right _ _) (le_add_right _ _)) (le_add_right _ _)) (le_add_right _ _)
  have shellPos : Γ ⊢[PRAAx] le (tailOffset w b) (shell w q J b) := le_add_left _ _
  have bitsPos : Γ ⊢[PRAAx] le (shell w q J b) (cutoffBits w q J b) :=
    le_congr (Common.mul_one_right _) (.eqRefl _) (mul_le_mul_left (shell w q J b) ratePos)
  exact le_trans (binary_length_correct X).andE₁
    (unit_monotone (le_trans (le_trans (le_trans (le_trans hr reservePos) offsetPos) shellPos) bitsPos))

/-- The dyadic precision that pays for cancelling the original raw
Dirichlet factor at its proved positive lower bound. -/
def eulerPrecision (r q : PTm n) : PTm n := succ r+binaryLength (num 4*rawFloor q)

/-- Increase the original principal derivative precision to cover the
larger Euler cutoff while retaining its original observation schedule. -/
def rawPrecision (r q b : PTm n) : PTm n :=
  maximum (succ r) (binaryLength (sourceCutoff (eulerPrecision r q) b))

/-- At every sufficiently late original report stage on the rational
pole collar, the principal report approximates its simple pole minus
the ordinary principal Euler moment. The shared raw cutoff and the
harmonic, phase and root observations are paid constructively. -/
theorem report_against_principal_euler (r s q J u b g : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hb : Γ ⊢[PRAAx] le one b) (hg : Γ ⊢[PRAAx] le one g)
    (hNear : Γ ⊢[PRAAx] le (collarScale q J*g) b)
    (hs : Γ ⊢[PRAAx] le (namePrecision (eulerPrecision r q) b) s)
    (hu : Γ ⊢[PRAAx] le (stageFloor (workingPrecision (rawPrecision r q b) q J) q J b g) u) :
    Γ ⊢[PRAAx] distanceBounded (logDerivative q J (reportStage q J u) (b+g) b)
      (qsub (radiusPoint b g) (ap2 nameF s (input q (b+g) b zero zero b zero))) one (unit r) := by
  let a := b+g
  let e := eulerPrecision r q
  let t := rawPrecision r q b
  let w := workingPrecision t q J
  let X := bareCutoff w q J b
  let c := momentClock (namePrecision e b) b zero
  let p₀ := maximum (phaseClock e X) c
  let p := maximum p₀ (phaseFloor w q J b g)
  let K := cutoffClock X (maximum c (weightFloor w q J b g p)) p a b zero zero b
  let E := ap2 nameF s (input q a b zero zero b zero)
  have hgap : Γ ⊢[PRAAx] lt b a :=
    le_congr (succ_eq_add_one b).eqSymm (.eqRefl _) (add_le_add_left b hg)
  have hX : Γ ⊢[PRAAx] le (sourceCutoff e b) X :=
    requested_cutoff_le_bare w q J b _ hb (le_trans (maximum_right _ _) (le_add_right _ _))
  have hphase : Γ ⊢[PRAAx] le p₀ p := maximum_left _ _
  have hroot : Γ ⊢[PRAAx] le (maximum c (weightFloor w q J b g p)) K :=
    clock_accepts_floor X _ p a b zero zero b
  have comparison := named_product_against_logHead e s q K p a b zero zero b X hq hb hgap hb hs hX
    (le_trans (maximum_left _ _) hphase) (le_trans (maximum_right _ _) hphase)
    (le_trans (maximum_left _ _) hroot) (cutoff_clock_valid X _ p a b zero zero b)
  have hE : Γ ⊢[PRAAx] canonical E :=
    canonical_congr (sample_at s q a b zero zero b zero) (sum_canonical _ _ _)
  have hPay : Γ ⊢[PRAAx] le ((rawFloor q*num 4)*unit (succ r)) (unit e) :=
    le_congr (congrMul (mul_comm _ _) (.eqRefl _)) (.eqRefl _) (binary_power_budget (num 4*rawFloor q) (succ r))
  exact report_against_euler_operand r t q J u p K b g E (num 4) (unit e) hq hb hg hNear
    (maximum_left _ _) hu (maximum_right _ _) (le_trans (maximum_right _ _) hroot) hE (unit_positive e) hPay comparison

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderPrincipalEulerAlignment
