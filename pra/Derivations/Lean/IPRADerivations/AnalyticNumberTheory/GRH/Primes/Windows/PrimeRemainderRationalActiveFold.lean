import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderRationalFoldSupport
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderRationalFoldZero
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderRationalActiveEntry

/-! Lift the active literal row comparison to the original normalized
prime series and its actual variable finite Euler observation. -/

set_option autoImplicit false
set_option maxHeartbeats 820000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderRationalActiveFold

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.Products (fact)
open GaussianDominantPairAlgebra (radiusPoint)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalFiniteSum (multiplyBody multiply_body_at sum sum_canonical sum_multiply sum_shift_first)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalPowerAlgebra (commute_nested)
open GaussianRationalRiemannRefinement (sum_distance termsDistance)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr qzero_add)
open GaussianReciprocalHorner (qmul_associative)
open PrimeRemainderDirectTwistedColumn (signedColumn)
open PrimeRemainderDirectTwistedFubini (parameters weightedBody)
open PrimeRemainderGeometricHinge (lastCutoff)
open PrimeRemainderHarmonicBound (SmoothingData)
open PrimeRemainderObservedEntryFold (Observation)
open PrimeRemainderRationalFold (foldBody foldData largeBaseAt normalizedSeries)
open PrimeRemainderRationalFoldSupport (original_series_active_prefix)
open PrimeRemainderRationalFoldZero (original_fold_initial_zero)
open PrimeRemainderRationalHinge (originalHinge reweight)
open PrimeRemainderSignedLocalMean (meanFactor)
open PrimeRemainderVariableFiniteEuler (entryWeight observed_entry_at observedMean weightBody weightData)
open SignedGammaWindowSelection (Grid)
open SignedGammaWindowSelection.Grid (scalarAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def originalRows (grid : Grid) (horizon U V : PTm 1) (data : SmoothingData) : PTm 2 :=
  multiplyBody (shiftBody (foldBody (reweight (originalHinge grid horizon data) horizon U V)))

def originalInput (grid : Grid) (horizon U V : PTm 1) (data : SmoothingData) (x : PTm n) : PTm n :=
  let N := scalarAt horizon x
  let u := scalarAt U x
  let v := scalarAt V x
  let H := fact (scalarAt data.cutoff x)*fact (scalarAt data.horizon x)
  pairT (radiusPoint one H)
    (foldData (radiusPoint (monus v u) v) (pw (v*largeBaseAt grid x) N) N x)

def observedRows : PTm 2 := multiplyBody (weightedBody weightBody)

def observedInput (q d c l K b m : PTm n) : PTm n :=
  pairT (qmul (radiusPoint b (b+m)) (meanFactor q))
    (parameters q d c (weightData l K (b+m) b))

/-- Read the normalized original fold at the corresponding positive
integer, with the original arithmetic denominators. -/
theorem original_row_at (grid : Grid) (horizon U V : PTm 1) (data : SmoothingData) (i x : PTm n) :
    let g := reweight (originalHinge grid horizon data) horizon U V
    let N := scalarAt horizon x
    let u := scalarAt U x
    let v := scalarAt V x
    let H := fact (scalarAt data.cutoff x)*fact (scalarAt data.horizon x)
    Γ ⊢[PRAAx] inst2 (originalRows grid horizon U V data) i (originalInput grid horizon U V data x) ≐
      qmul (radiusPoint one H) (inst2 (foldBody g) (succ i)
        (foldData (radiusPoint (monus v u) v) (pw (v*largeBaseAt grid x) N) N x)) := by
  intro g N u v H
  simpa only [originalRows,originalInput,inst2_shiftBody] using
    multiply_body_at (Γ := Γ) (shiftBody (foldBody g)) (radiusPoint one H) i
      (foldData (radiusPoint (monus v u) v) (pw (v*largeBaseAt grid x) N) N x)

/-- The observed row reads the switched variable Euler summand and the
same external factor b/(b+m) as the original geometric entry theorem. -/
theorem observed_row_at (q d c l K b m i : PTm n) :
    let t := succ i
    let W := entryWeight l K (b+m) b t
    Γ ⊢[PRAAx] inst2 observedRows i (observedInput q d c l K b m) ≐
      qmul (radiusPoint b (b+m)) (qmul W (qmul (meanFactor q) (signedColumn q d c t))) := by
  intro t W
  let B := radiusPoint b (b+m)
  let M := meanFactor q
  let C := signedColumn q d c t
  let Y := parameters q d c (weightData l K (b+m) b)
  exact (multiply_body_at (weightedBody weightBody) (qmul B M) i Y).eqTrans
    ((qmul_congr (.eqRefl _) (observed_entry_at q d c l K b m i)).eqTrans
      ((qmul_associative B M (qmul W C)).eqTrans (qmul_congr (.eqRefl B) (commute_nested M W C))))

/-- The original finite rational series, after clearing its two
factorials, is exactly the sum of its supported positive rows. -/
theorem original_active_sum (o : Observation) (U V : PTm 1) (data : SmoothingData) (x : PTm n)
    (hS : Γ ⊢[PRAAx] le one (scalarAt o.grid.denominator x))
    (hN : Γ ⊢[PRAAx] le one (scalarAt o.length x))
    (hV : Γ ⊢[PRAAx] le one (scalarAt V x))
    (hX : Γ ⊢[PRAAx] le (scalarAt (lastCutoff o.grid (pred o.length)) x) (scalarAt data.cutoff x)) :
    let X := scalarAt (lastCutoff o.grid (pred o.length)) x
    let H := fact (scalarAt data.cutoff x)*fact (scalarAt data.horizon x)
    Γ ⊢[PRAAx] qmul (radiusPoint one H) (normalizedSeries o.grid o.length U V data x) ≐
      sum (originalRows o.grid o.length U V data) X (originalInput o.grid o.length U V data x) := by
  intro X H
  let grid := o.grid
  let horizon := o.length
  let g := reweight (originalHinge grid horizon data) horizon U V
  let f := foldBody g
  let N := scalarAt horizon x
  let u := scalarAt U x
  let v := scalarAt V x
  let D := pw (v*largeBaseAt grid x) N
  let y := foldData (radiusPoint (monus v u) v) D N x
  let R := radiusPoint one H
  have keep := original_series_active_prefix o U V data x hS hN hV hX
  have head := original_fold_initial_zero grid horizon U V data x hV
  have shift : Γ ⊢[PRAAx] sum f (succ X) y ≐ sum (shiftBody f) X y :=
    (sum_shift_first f X y).eqTrans ((qadd_congr head (.eqRefl _)).eqTrans
      (qzero_add _ (sum_canonical _ _ _)))
  exact (qmul_congr (.eqRefl R) (keep.eqTrans shift)).eqTrans (sum_multiply (shiftBody f) R X y).eqSymm

/-- A common pointwise approximation on the actual positive prefix
transfers to the original normalized prime series and the variable finite mean. -/
theorem active_fold_against_observation (o : Observation) (U V : PTm 1) (data : SmoothingData) (x q d c l K b m A D : PTm n)
    (hS : Γ ⊢[PRAAx] le one (scalarAt o.grid.denominator x))
    (hN : Γ ⊢[PRAAx] le one (scalarAt o.length x))
    (hV : Γ ⊢[PRAAx] le one (scalarAt V x))
    (hX : Γ ⊢[PRAAx] le (scalarAt (lastCutoff o.grid (pred o.length)) x) (scalarAt data.cutoff x))
    (hD : Γ ⊢[PRAAx] le one D) :
    let X := scalarAt (lastCutoff o.grid (pred o.length)) x
    let H := fact (scalarAt data.cutoff x)*fact (scalarAt data.horizon x)
    (Γ ⊢[PRAAx] termsDistance (originalRows o.grid o.length U V data) observedRows X
      (originalInput o.grid o.length U V data x) (observedInput q d c l K b m) A D) →
    (Γ ⊢[PRAAx] distanceBounded (qmul (radiusPoint one H) (normalizedSeries o.grid o.length U V data x))
      (qmul (radiusPoint b (b+m)) (observedMean q d c l K b m X)) (X*A) D) := by
  intro X H rows
  let B := radiusPoint b (b+m)
  let M := meanFactor q
  let f := weightedBody weightBody
  let Y := parameters q d c (weightData l K (b+m) b)
  have align : Γ ⊢[PRAAx] sum observedRows X (observedInput q d c l K b m) ≐
      qmul B (observedMean q d c l K b m X) :=
    (sum_multiply f (qmul B M) X Y).eqTrans (qmul_associative B M (sum f X Y))
  exact distance_congr (original_active_sum o U V data x hS hN hV hX).eqSymm align (.eqRefl _) (.eqRefl _)
    (sum_distance _ _ X _ _ A D hD rows)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderRationalActiveFold
