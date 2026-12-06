import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderDyadicScanClock
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderChartCutoffGrowth
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderUniformCenterCap

/-! One dyadic fine mesh for the two exact finite Euler charts and the
common physical window. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderPairFineClock

open_ipra
open LeanProofs.IPRA.Analysis
open CenteredGeometricPrimeLiteralDirections (literalError)
open CenteredGeometricPrimePhysicalWindow (linearMassCap)
open GaussianCoefficientNameBounds (unit unit_positive)
open PrimeRemainderChartCutoffGrowth (chartCutoff chart_cutoff_le_polynomial cutoffCoefficient cutoffExponent)
open PrimeRemainderDyadicScanClock (cofinal_fine_clock fineIndex)
open PrimeRemainderSharedScanSchedule (sharedRatio)
open PrimeRemainderSignedLocalMean (tailCost)
open PrimeRemainderUniformCenterCap (cap)
open SignedGammaPhysicalWindowClock (splitCost)
open SignedGammaSharpPhysicalStep (fineFloor)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The exact chosen-vertex error after the prime payment at the fine denominator. -/
def chosenRowError (q d J A K : PTm n) : PTm n :=
  one+(one+A+cap q d J)+two+(one+(one+(tailCost q d J K K+pw K (succ K))))

def cutoffDemand (q m a Q K external : PTm n) : PTm n :=
  external+(chartCutoff q a Q K+chartCutoff m a Q K)

private def demandCoefficient (q m a external : PTm n) : PTm n :=
  external+(cutoffCoefficient q a+cutoffCoefficient m a)

def pairFineDenominator (q m d J a K external extra : PTm n) : PTm n :=
  let A := pw a (num 3)
  let W := cap q d J+cap m d J
  let E := chosenRowError q d J A K+chosenRowError m d J A K
  unit (fineIndex a K W (demandCoefficient q m a external) (cutoffExponent a K) E W extra)

private theorem demand_bound (q m a Q K external : PTm n)
    (ha : Γ ⊢[PRAAx] le one a) (hQ : Γ ⊢[PRAAx] le one Q) :
    Γ ⊢[PRAAx] le (cutoffDemand q m a Q K external)
      (demandCoefficient q m a external*pw Q (cutoffExponent a K)) := by
  let P := pw Q (cutoffExponent a K)
  have hExt : Γ ⊢[PRAAx] le external (external*P) :=
    le_congr (Common.mul_one_right external) (.eqRefl _) (mul_le_mul_left external (pw_one_le hQ _))
  have combined := add_le_add₂ hExt (add_le_add₂ (chart_cutoff_le_polynomial q a Q K ha hQ)
    (chart_cutoff_le_polynomial m a Q K ha hQ))
  exact le_congr (.eqRefl _) (by unfold demandCoefficient; dsimp only [P]; ipra_ring) combined

private theorem window_budget_mono (a K T E S C W : PTm n)
    (e : Γ ⊢[PRAAx] le E S) (c : Γ ⊢[PRAAx] le C W) :
    let A := pw a (num 3)
    Γ ⊢[PRAAx] le (splitCost K (literalError a K T E (linearMassCap A T C)))
      (splitCost K (literalError a K T S (linearMassCap A T W))) := by
  intro A
  have mass : Γ ⊢[PRAAx] le (linearMassCap A T C) (linearMassCap A T W) :=
    mul_le_mul_left (A*T) (mul_le_mul_right (one+A*T) (add_le_add_left (num 17) c))
  let U := two*A
  have chart := mul_le_mul_left (pw two K) e
  have kernel := mul_le_mul_right (SignedGammaNormalizedErrorPayment.kernelCost T U K)
    (mul_le_mul_right (pw U K) mass)
  exact mul_le_mul_left _ (add_le_add₂ kernel chart)

/-- Both original chart allowances fit the same computed fine
denominator, using the exact scan induced by their joint demand. -/
theorem pair_fine_clock (q m d J a K external extra : PTm n) (ha : Γ ⊢[PRAAx] le one a) :
    let A := pw a (num 3)
    let Q := pairFineDenominator q m d J a K external extra
    let W := cap q d J+cap m d J
    let X := cutoffDemand q m a Q K external
    let T := succ (sharedRatio A W (pw Q (succ K)) X)
    let E := chosenRowError q d J A K
    let F := chosenRowError m d J A K
    Γ ⊢[PRAAx] le one Q ⋏ le (fineFloor a T) Q ⋏
      le (splitCost K (literalError a K T E (linearMassCap A T (cap q d J)))) Q ⋏
      le (splitCost K (literalError a K T F (linearMassCap A T (cap m d J)))) Q ⋏ le extra Q := by
  intro A Q W X T E F
  have positive : Γ ⊢[PRAAx] le one Q := unit_positive _
  have paid := cofinal_fine_clock a K W (demandCoefficient q m a external) (cutoffExponent a K)
    (E+F) W extra X (demand_bound q m a Q K external ha positive)
  have first := window_budget_mono (Γ := Γ) a K T E (E+F) (cap q d J) W
    (le_add_right E F) (le_add_right (cap q d J) (cap m d J))
  have second := window_budget_mono (Γ := Γ) a K T F (E+F) (cap m d J) W
    (le_add_left F E) (le_add_left (cap m d J) (cap q d J))
  have budget := paid.andE₂.andE₂.andE₁
  exact .andI positive (.andI paid.andE₂.andE₁
    (.andI (le_trans first budget) (.andI (le_trans second budget) paid.andE₂.andE₂.andE₂)))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderPairFineClock
