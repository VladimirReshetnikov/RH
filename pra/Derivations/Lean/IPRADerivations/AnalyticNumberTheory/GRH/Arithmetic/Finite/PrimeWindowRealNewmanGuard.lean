import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Finite.PrimeWindowRealScheduledLogDerivative

/-! The real-character near-one guard in the original Newman parameter. -/

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowRealNewmanGuard

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.DemandClosure (maximum maximum_left maximum_right)
open GaussianCoefficientNameBounds (bounded_radius_mono_same)
open GaussianRationalHorner (positive_product qmul)
open GaussianRationalLowerBounds (lower)
open GaussianRationalMetric (bounded)
open GaussianRationalReciprocal (reciprocal)
open GeneratedExponentTables (count)
open GeneratedRealCharacterDigits (squarePrincipal)
open PrimeWindowRealFixedNeighborhood (radiusDenominator)
open PrimeWindowRealScheduledLogDerivative (logDerivativeCap scheduled_bounds stageFloor)
open PrincipalRawPoleSample (lower_weaken)
open QuadraticRightBoxGrid (centeredVertex)
open QuarticTaylorBudgets (coefficientPrecisionFor)
open RetainedAxisGridDistance (withinAxis axisDisplacement)
open RetainedTaylorEvaluationName (scheduled)
open RetainedTaylorHornerRefinement (tableAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private abbrev four : PTm n := two*two

/-- A computable lower threshold for the original parameter (X).
The threshold depends on the base conductor alone. -/
def threshold (M : PTm n) :=
  maximum (radiusDenominator M) (maximum (logDerivativeCap M) (num 16*(M*M)))

private theorem narrow (S H i r A B : PTm n) (hAB : Γ ⊢[PRAAx] le A B)
    (h : Γ ⊢[PRAAx] withinAxis S H i r B) :
    Γ ⊢[PRAAx] withinAxis S H i r A :=
  le_trans (mul_le_mul_right (ComplexLogarithmRemainder.normSq (axisDisplacement S H i r))
    (Common.mul_le_mul hAB hAB)) h

/-- In the original disk of radius (1/X) around one, the actual
real-character scheduled Taylor value is separated from zero and its
actual logarithmic derivative is at most (X). This uses one
base-conductor threshold for all exponents. -/
theorem uniform_guard (M k o J f S H i r X : PTm n)
    (hM : Γ ⊢[PRAAx] le two M) (h4 : Γ ⊢[PRAAx] dvd four M) (hk : Γ ⊢[PRAAx] le two k)
    (ho : Γ ⊢[PRAAx] lt o (count (pw M k))) (h : Γ ⊢[PRAAx] squarePrincipal (pw M k) o)
    (hS : Γ ⊢[PRAAx] le one S) (hH : Γ ⊢[PRAAx] le H (num 8))
    (hi₁ : Γ ⊢[PRAAx] le S (num 32*i)) (hi₂ : Γ ⊢[PRAAx] le i (num 4*S))
    (hr : Γ ⊢[PRAAx] lt r (two*(S*H))) (hX : Γ ⊢[PRAAx] le (threshold M) X)
    (near : Γ ⊢[PRAAx] withinAxis S H i r X) (hf : Γ ⊢[PRAAx] le (stageFloor M k J S) f) :
    let P := pw M k
    let z := centeredVertex J S H i r
    let V := scheduled P o J f z
    let D := GaussianRationalHornerDerivative.evaluate (tableAt P o J f (coefficientPrecisionFor P J f)) z
    Γ ⊢[PRAAx] lower V one X ⋏ bounded (qmul D (reciprocal V)) X one := by
  let P := pw M k
  let Q := M*M
  let z := centeredVertex J S H i r
  let V := scheduled P o J f z
  let A := radiusDenominator M
  let B := logDerivativeCap M
  let E := num 16*Q
  have hm := le_of_lt hM
  have hE := positive_product (num 16) Q (Common.one_le_succ (num 15)) (Common.one_le_mul M M hm hm)
  have rad := le_trans (maximum_left A (maximum B E)) hX
  have der := le_trans (maximum_left B E) (le_trans (maximum_right A (maximum B E)) hX)
  have val := le_trans (maximum_right B E) (le_trans (maximum_right A (maximum B E)) hX)
  have orig := scheduled_bounds M k o J f S H i r hM h4 hk ho h hS hH hi₁ hi₂ hr
    (narrow S H i r A X rad near) hf
  exact .andI (lower_weaken V one X one E (le_trans hE val) hE (mul_le_mul_left one val) orig.andE₁)
    (bounded_radius_mono_same (le_refl one) der orig.andE₂)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowRealNewmanGuard
