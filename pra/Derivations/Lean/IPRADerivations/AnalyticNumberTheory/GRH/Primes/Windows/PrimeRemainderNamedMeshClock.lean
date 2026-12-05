import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderNamedRateReplacement
import IPRADerivations.Core.SumLemmas

/-! A common computable observation clock for the complete finite mesh. -/

set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderNamedMeshClock

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit)
open GaussianGammaCanonicalExponent (constantF)
open GaussianNameArithmetic (multiplyModulus)
open GaussianPositiveRationalExponentialDecay (negF)
open GaussianPositiveRationalLogarithm (logF)
open GaussianRationalMetric (distanceBounded)
open PrimeRemainderHarmonicEntryReadback (mesh)
open PrimeRemainderHarmonicSlopeLog (clockFloor)
open PrimeRemainderNamedRateReplacement (argumentBudget argumentPrecision coefficient commonRadius
  exponential_at_precision exponentialBudget finiteNodeData nodeData nodeExpData nodeExpF workingPrecision)
open SignedGammaNamedGeometricCenter (slopeData)
open RationalHarmonicInterval (horizon)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def floor (S a i Q r : PTm n) : PTm n :=
  let p := workingPrecision S a i Q r
  let t := argumentPrecision S a i Q p
  p+(t+clockFloor a (unit t))

private def clockSchema : PTm 5 := floor (var 1) (var 2) (var 0) (var 3) (var 4)
private def clockBody : PTm 2 := Syn.subst (Matrix.vecCons (var 0) (pairVectorField 3 (var 1))) clockSchema
private def clockData (S a Q r : PTm n) : PTm n := pairVector 3 ![S,a,Q,r]

/-- The sum of the local clock floors over the (N) nodes bounds
each of the four clocks at every index below (N). -/
def clock (S a Q N r : PTm n) : PTm n := ap2 (sumF clockBody) N (clockData S a Q r)

private theorem argument_budget_def (S a i Q : PTm n) :
    argumentBudget S a i Q =
      i*(one+(two+GaussianNaturalScaleProductName.sampleCost logF (pw a (num 3))
        (GaussianPositiveRationalLogarithm.data (succ S) S))) +
      (multiplyModulus constantF logF (coefficient i Q) (slopeData S (pw a (num 3)))+one) := rfl

private theorem floor_at (S a i Q r : PTm n) :
    Γ ⊢[PRAAx] inst2 clockBody i (clockData S a Q r) ≐ floor S a i Q r := by
  have read := subst_pairVector_eq (Γ := Γ) clockSchema i ![S,a,Q,r]
  change Γ ⊢[PRAAx] inst2 clockBody i (clockData S a Q r) ≐ Syn.subst ![i,S,a,Q,r] clockSchema at read
  have unpack : Syn.subst ![i,S,a,Q,r] clockSchema = floor S a i Q r := by
    simp [clockSchema, floor, workingPrecision, argumentPrecision, commonRadius,
      exponentialBudget, argument_budget_def, nodeData, coefficient, slopeData, clockFloor]
  rwa [← unpack]

/-- All fine-node comparisons can use the same harmonic, logarithm,
and exponential clocks, each independently later than a common floor. -/
theorem exponential_at_mesh_precision (S a i Q N l L r x y v : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hQ : Γ ⊢[PRAAx] le one Q)
    (hi : Γ ⊢[PRAAx] lt i N)
    (hL : Γ ⊢[PRAAx] le (horizon (succ S) S (mesh l)) L)
    (hl : Γ ⊢[PRAAx] le (clock S a Q N r) l)
    (hv : Γ ⊢[PRAAx] le (clock S a Q N r) v)
    (hx : Γ ⊢[PRAAx] le (clock S a Q N r) x)
    (hy : Γ ⊢[PRAAx] le (clock S a Q N r) y) :
    Γ ⊢[PRAAx] distanceBounded (ap2 negF x (finiteNodeData S a i Q l L))
      (ap2 nodeExpF y (nodeExpData S a i Q)) one (unit r) := by
  let p := workingPrecision S a i Q r
  let t := argumentPrecision S a i Q p
  let u := clockFloor a (unit t)
  have hFloor : Γ ⊢[PRAAx] le (floor S a i Q r) (clock S a Q N r) :=
    le_congr (floor_at S a i Q r) (.eqRefl _) (term_le_sum clockBody hi)
  have hp := le_trans (le_add_right p (t+u)) hFloor
  have ht := le_trans (le_add_right t u) (le_trans (le_add_left (t+u) p) hFloor)
  have hu := le_trans (le_add_left u t) (le_trans (le_add_left (t+u) p) hFloor)
  exact exponential_at_precision S a i Q l L r x y v hS hQ hL
    (le_trans hu hl) (le_trans hu hv) (le_trans ht hv) (le_trans hp hx) (le_trans hp hy)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderNamedMeshClock
