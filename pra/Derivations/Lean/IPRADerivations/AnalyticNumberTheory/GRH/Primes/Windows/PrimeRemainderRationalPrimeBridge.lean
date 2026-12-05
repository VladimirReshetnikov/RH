import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderRationalTerminalFold
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderRationalEntrySchedule
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderZerothGridSchedule

/-! One paid original prime fold at a variable rational mesh vertex. -/

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderRationalPrimeBridge

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.Products (fact)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDominantPairAlgebra (radiusPoint)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_triangle_same)
open GaussianRationalFiniteSum (sum sum_multiply)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalRiemannRefinement (sum_distance termsDistance)
open GaussianReciprocalHorner (qmul_associative)
open PrimeRemainderDirectTwistedFubini (parameters weightedBody)
open PrimeRemainderGeometricHinge (lastCutoff)
open PrimeRemainderHarmonicBound (SmoothingData)
open PrimeRemainderObservedEntryFold (Observation)
open PrimeRemainderRationalActiveFold (observedInput observedRows)
open PrimeRemainderRationalActiveFoldTerminal (entryInput entryRows)
open PrimeRemainderRationalEntrySchedule (entryError entryPrecision entry_precision_payment)
open PrimeRemainderRationalFold (normalizedSeries)
open PrimeRemainderRationalTerminalFold (terminal_fold_bound)
open PrimeRemainderSignedLocalMean (meanFactor)
open PrimeRemainderVariableFiniteEuler (observedMean weightBody weightData)
open PrimeRemainderZerothGridSchedule (cutoffExponent horizonRatio tail_payment)
open SignedGammaWindowSelection.Grid (scalarAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem observation_sum (q d c l K b m X : PTm n) :
    Γ ⊢[PRAAx] sum observedRows X (observedInput q d c l K b m) ≐
      qmul (radiusPoint b (b+m)) (observedMean q d c l K b m X) := by
  let B := radiusPoint b (b+m)
  let M := meanFactor q
  let f := weightedBody weightBody
  let Y := parameters q d c (weightData l K (b+m) b)
  exact (sum_multiply f (qmul B M) X Y).eqTrans (qmul_associative B M (sum f X Y))

/-- The actual normalized rational prime fold approaches the actual
variable Euler mean contribution. Both the terminal and entry errors
are paid on the same requested dyadic radius. -/
theorem prime_fold_against_finite (o : Observation) (U V : PTm 1) (data : SmoothingData)
    (x q d c l K b m r target : PTm n)
    (hS : Γ ⊢[PRAAx] le one (scalarAt o.grid.denominator x))
    (hN : Γ ⊢[PRAAx] le one (scalarAt o.length x))
    (hV : Γ ⊢[PRAAx] le one (scalarAt V x))
    (huv : Γ ⊢[PRAAx] lt (scalarAt U x) (scalarAt V x))
    (gap : Γ ⊢[PRAAx] le (scalarAt V x)
      (succ (scalarAt o.grid.denominator x)*monus (scalarAt V x) (scalarAt U x)))
    (hX : Γ ⊢[PRAAx] le (scalarAt (lastCutoff o.grid (pred o.length)) x) (scalarAt data.cutoff x))
    (hCut : Γ ⊢[PRAAx] le one (scalarAt data.cutoff x))
    (hM : Γ ⊢[PRAAx] le one (scalarAt data.mesh x))
    (hL : Γ ⊢[PRAAx] le (scalarAt data.mesh x*scalarAt data.cutoff x) (scalarAt data.horizon x))
    (hCheb : Γ ⊢[PRAAx] le (scalarAt data.mesh x*pw two (two*(two*scalarAt data.cutoff x)))
      (scalarAt data.horizon x)) :
    let A := pw (scalarAt o.grid.scale x) (num 3)
    let R := horizonRatio A (succ r) target
    let C := unit (cutoffExponent A R)
    let X := scalarAt (lastCutoff o.grid (pred o.length)) x
    let H := fact (scalarAt data.cutoff x)*fact (scalarAt data.horizon x)
    let e := entryPrecision (succ r) C
    (Γ ⊢[PRAAx] le (scalarAt o.grid.denominator x*R) (scalarAt o.length x)) →
    (Γ ⊢[PRAAx] le (scalarAt data.cutoff x) C) →
    (Γ ⊢[PRAAx] termsDistance (entryRows o.grid o.length U V data) observedRows X
      (entryInput data x) (observedInput q d c l K b m) (entryError C) (unit e)) →
    (Γ ⊢[PRAAx] distanceBounded (qmul (radiusPoint one H) (normalizedSeries o.grid o.length U V data x))
      (qmul (radiusPoint b (b+m)) (observedMean q d c l K b m X)) one (unit r)) := by
  intro A R C X H e hTail cap rows
  let V' := unit (succ r)
  have hR := unit_positive (Γ := Γ) R
  have hE := unit_positive (Γ := Γ) e
  have hV' := unit_positive (Γ := Γ) (succ r)
  have tail := terminal_fold_bound o U V data x R hS hN hV huv gap hTail hX hCut hM hL hCheb
  have first := distance_radius_mono _ _ _ _ one V' hR hV'
    (le_congr (.eqRefl _) (one_mul _).eqSymm (tail_payment A (succ r) target (scalarAt data.cutoff x) cap)) tail
  have entries := sum_distance _ _ X _ _ (entryError C) (unit e) hE rows
  have second := distance_radius_mono _ _ _ _ one V' hE hV'
    (le_congr (.eqRefl _) (one_mul _).eqSymm (entry_precision_payment (succ r) C X (le_trans hX cap))) entries
  have near := distance_triangle_same _ _ _ _ _ _ hV' first second
  have doubled : Γ ⊢[PRAAx] (one+one)*unit r ≐ V' :=
    (congrMul (by ipra_ring : Γ ⊢[PRAAx] one+one ≐ two) (.eqRefl (unit r))).eqTrans
      ((pw_succ two r).eqTrans (mul_comm _ _)).eqSymm
  have pay : Γ ⊢[PRAAx] le ((one+one)*unit r) (one*V') :=
    le_congr doubled.eqSymm (one_mul V').eqSymm (le_refl V')
  exact distance_congr (.eqRefl _) (observation_sum q d c l K b m X) (.eqRefl _) (.eqRefl _)
    (distance_radius_mono _ _ _ _ one (unit r) hV' (unit_positive r) pay near)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderRationalPrimeBridge
