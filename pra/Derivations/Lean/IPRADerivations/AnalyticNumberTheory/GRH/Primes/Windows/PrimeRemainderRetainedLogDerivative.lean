import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderRetainedCenterCofinality
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Kernel.RetainedLocalAxisMargin

/-! The original retained logarithmic derivative at physical s = 1
has a cofinal finite schedule with the denominator floor of the actual
retained value name. -/

set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderRetainedLogDerivative

open_ipra
open LeanProofs.IPRA.Analysis
open CountedDiskPrincipalPoleCollar (polePoint)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_symmetric distance_triangle_same)
open GaussianRationalLowerBounds (lower lower_congr)
open GaussianRationalMetric (distanceBounded bounded)
open GaussianRationalQuotientPerturbation (quotient quotient_distance)
open GaussianRationalReciprocal (bound_congr)
open GaussianRootSchedule (binaryLength binary_length_correct)
open GeneratedExponentTables (count)
open PrimeRemainderChartCenter (constant_at_one retainedTable retained_center_readback)
open PrimeRemainderRetainedCenterCofinality (center_admitted derivativeAtOne derivative_readback
  derivatives_at_precision workingPrecision meshExponent)
open QuarticTaylorBudgets (termCountFor)
open RetainedLocalAxisMargin (center_lower denominator denominator_positive targetClock)
open RetainedTaylorEvaluationName (clock later_sample sample source)
open RetainedTaylorUniformDerivativeBound (derivativeCap scheduled_derivative_bounded)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def centerValue (s q o J : PTm n) : PTm n := sample s q o J (polePoint J)

theorem center_value_readback (s q o J : PTm n) :
    Γ ⊢[PRAAx] centerValue s q o J ≐ RetainedEulerCenterReadback.center s q o J one zero zero :=
  (constant_at_one (retainedTable s q o J) (pred (termCountFor q J (clock s))) J).eqSymm.eqTrans
    (retained_center_readback s q o J)

def logDerivativeAtOne (s q o J : PTm n) : PTm n :=
  quotient (derivativeAtOne s q o J) (centerValue s q o J)

/-- This finite quotient is the one produced from the two physical
center coefficients of the original retained Taylor table. -/
theorem logarithmic_derivative_readback (s q o J : PTm n) :
    Γ ⊢[PRAAx] logDerivativeAtOne s q o J ≐
      PrimeRemainderChartCenter.logDerivativeAtOne (retainedTable s q o J)
        (pred (termCountFor q J (clock s))) J := by
  let d := pred (termCountFor q J (clock s))
  let C := retainedTable s q o J
  let A := PrimeRemainderChartCenter.centeredTable C d J
  have eq : Γ ⊢[PRAAx] logDerivativeAtOne s q o J ≐
      quotient (GaussianBalancedRadiusSyntax.coefficient A d one)
        (GaussianBalancedRadiusSyntax.coefficient A d zero) := by
    unfold logDerivativeAtOne
    have num : Γ ⊢[PRAAx] derivativeAtOne s q o J ≐ GaussianBalancedRadiusSyntax.coefficient A d one := .eqRefl _
    have den : Γ ⊢[PRAAx] centerValue s q o J ≐ GaussianBalancedRadiusSyntax.coefficient A d zero :=
      (constant_at_one C d J).eqSymm
    ipra_congr (quotient (var 0) (var 1) : PTm 2) with [num,den]
  exact eq.eqTrans (PrimeRemainderChartCenter.log_derivative_coefficients C d J
    (PrimeRemainderChartCenter.scheduled_degree_positive q J (clock s)))

def floorDenominator (q : PTm n) : PTm n := two*denominator q

def quotientCost (q J : PTm n) : PTm n :=
  let B := floorDenominator q
  B+derivativeCap q J*(B*B*two)

def quotientClock (s q o J : PTm n) : PTm n :=
  targetClock q o J+workingPrecision (s+binaryLength (quotientCost q J)) q J

/-- At both actual table observations the denominator is separated by
the same explicit center floor. Their logarithmic derivatives agree
to the requested unit at every pair of later clocks. -/
theorem logarithmic_derivatives_at_precision (s q o J k l : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hk : Γ ⊢[PRAAx] le (quotientClock s q o J) k)
    (hl : Γ ⊢[PRAAx] le (quotientClock s q o J) l) :
    Γ ⊢[PRAAx] distanceBounded (logDerivativeAtOne k q o J) (logDerivativeAtOne l q o J)
      one (unit s) := by
  let B := floorDenominator q
  let M := derivativeCap q J
  let C := quotientCost q J
  let v := s+binaryLength C
  let W := quotientClock s q o J
  have hk' : Γ ⊢[PRAAx] le (workingPrecision v q J) k := le_trans (le_add_left _ _) hk
  have hl' : Γ ⊢[PRAAx] le (workingPrecision v q J) l := le_trans (le_add_left _ _) hl
  have vv : Γ ⊢[PRAAx] le v (workingPrecision v q J) :=
    le_trans (le_add_left v (meshExponent v q J)) (le_add_right _ _)
  have lower (r : PTm n) (hr : Γ ⊢[PRAAx] le W r) : Γ ⊢[PRAAx] lower (centerValue r q o J) one B :=
    lower_congr (center_value_readback r q o J).eqSymm (.eqRefl _) (.eqRefl _)
      (center_lower q o J r (Common.one_le_of_pos hq) ho (le_trans (le_add_right _ _) hr))
  have hz := center_admitted (Γ := Γ) J
  have hs : Γ ⊢[PRAAx] source q o J (polePoint J) := .andI hq (.andI ho hz)
  have hU := unit_positive (Γ := Γ) v
  have dv : Γ ⊢[PRAAx] distanceBounded (centerValue k q o J) (centerValue l q o J) two (unit v) :=
    distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _)
      (distance_triangle_same _ _ _ _ _ _ hU (later_sample v k q o J (polePoint J) hs (le_trans vv hk'))
        (distance_symmetric _ _ _ _ hU (later_sample v l q o J (polePoint J) hs (le_trans vv hl'))))
  have du := derivatives_at_precision v q o J k l hq ho hk' hl'
  have hm : Γ ⊢[PRAAx] bounded (derivativeAtOne l q o J) M one :=
    bound_congr (derivative_readback l q o J).eqSymm (.eqRefl _) (.eqRefl _)
      (scheduled_derivative_bounded q o J (clock l) (polePoint J) hq ho hz.andE₂)
  have hB : Γ ⊢[PRAAx] le one B := Common.one_le_mul _ _ Common.one_le_two (denominator_positive q)
  have ratio := quotient_distance (derivativeAtOne k q o J) (derivativeAtOne l q o J)
    (centerValue k q o J) (centerValue l q o J) one two B B M (unit v)
    hB hB hU (lower k hk) (lower l hl) hm du dv
  have payment : Γ ⊢[PRAAx] le (C*unit s) (one*unit v) :=
    le_congr (mul_comm _ _) ((pw_add two s (binaryLength C)).eqSymm.eqTrans (one_mul _).eqSymm)
      (mul_le_mul_left (unit s) (binary_length_correct C).andE₁)
  exact distance_radius_mono _ _ C (unit v) one (unit s) hU (unit_positive s) payment
    (distance_congr (.eqRefl _) (.eqRefl _)
      (congrAdd (one_mul B) (.eqRefl _)) (.eqRefl _) ratio)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderRetainedLogDerivative
