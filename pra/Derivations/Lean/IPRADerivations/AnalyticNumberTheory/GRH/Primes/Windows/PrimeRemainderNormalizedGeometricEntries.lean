import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderNormalizedEulerProjection
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderObservationSchedule

/-! Quantitative comparison of the two actual geometric entry folds and
the sampled strict-right Euler prefix on their original factorial scale. -/

set_option autoImplicit false
set_option maxHeartbeats 750000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderNormalizedGeometricEntries

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.Products (fact)
open GaussianDominantPairAlgebra (radius_bounded radiusPoint)
open GaussianRationalDistanceOrder (distance_radius_mono)
open GaussianRationalFiniteSum (sum)
open GaussianRationalHorner (positive_product qmul)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalRoundedPower (distance_mul_left)
open PrimeRemainderDecaySchedule (negativeCost weightClockFloor)
open PrimeRemainderEntryFold (weightedBody)
open PrimeRemainderGeometricHinge (arithmeticCoefficient)
open PrimeRemainderHarmonicBound (SmoothingData)
open PrimeRemainderNormalizedEulerProjection (normalizedSample)
open PrimeRemainderObservationSchedule
  (budgets logPowerMultiplier positive_fold_at_precision signed_fold_at_precision)
open PrimeRemainderObservedEntryFold (Observation cutoffClocks geometricBody negativeBody)
open SignedGammaWindowSelection.Grid (scalarAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def normalizedEntry (negative : Bool) (data : Observation) (smoothing : SmoothingData) (x : PTm n) : PTm n :=
  let N := scalarAt smoothing.cutoff x
  let F := fact N*fact (scalarAt smoothing.horizon x)
  let W := weightedBody (arithmeticCoefficient smoothing) (if negative then negativeBody data else geometricBody data)
  qmul (radiusPoint one F) (sum W (succ N) x)

private theorem normalize_distance (z w F T C : PTm n)
    (hF : Γ ⊢[PRAAx] le one F) (hT : Γ ⊢[PRAAx] le one T)
    (h : Γ ⊢[PRAAx] distanceBounded z w (C*F) T) :
    Γ ⊢[PRAAx] distanceBounded (qmul (radiusPoint one F) z) (qmul (radiusPoint one F) w) C T := by
  have scaled := distance_mul_left hF hT (radius_bounded one F hF) h
  exact distance_radius_mono _ _ _ _ C T (positive_product _ _ hF hT) hT
    (le_of_eq_add (d := zero) (by ipra_ring)) scaled

/-- At order zero, the logarithm-power discretization costs vanish.
Only the original root-sample tolerance pays the positive row error. -/
theorem zeroth_positive_budget (data : Observation) (T x : PTm n)
    (hOrder : Γ ⊢[PRAAx] scalarAt data.order x ≐ zero)
    (hTol : Γ ⊢[PRAAx] le (num 3*T) (scalarAt data.tolerance x)) :
    Γ ⊢[PRAAx] budgets data T x := by
  let k := scalarAt data.order x
  let R := scalarAt data.logRadius x
  let J := logPowerMultiplier R k
  have hJ : Γ ⊢[PRAAx] J ≐ zero :=
    (congrMul hOrder (.eqRefl _)).eqTrans (zero_mul _)
  have hPow : Γ ⊢[PRAAx] pw R k ≐ one := (congrAp2 powF hOrder (.eqRefl R)).eqTrans (pw_zero _)
  have positive : Γ ⊢[PRAAx] le (num 3*T*pw R k) (scalarAt data.tolerance x) :=
    le_congr ((congrMul (.eqRefl _) hPow).eqTrans (Common.mul_one_right _)).eqSymm (.eqRefl _) hTol
  have zeroCost (B C : PTm n) : Γ ⊢[PRAAx] le (num 3*T*(J*B)) C := by
    have e : Γ ⊢[PRAAx] num 3*T*(J*B) ≐ zero :=
      (congrMul (.eqRefl _) (congrMul hJ (.eqRefl _))).eqTrans (by ipra_ring)
    exact le_congr e.eqSymm (.eqRefl _) (zero_le _)
  exact .andI positive (.andI (zeroCost _ _) (zeroCost _ _))

/-- Both literal entry signs share the exact same normalized sampled
prefix and hence the same active clipped cutoff. -/
theorem normalized_zeroth_entries (data : Observation) (smoothing : SmoothingData) (T x : PTm n)
    (hN : Γ ⊢[PRAAx] le one (scalarAt smoothing.cutoff x))
    (hMesh : Γ ⊢[PRAAx] le one (scalarAt smoothing.mesh x))
    (hL : Γ ⊢[PRAAx] le (scalarAt smoothing.mesh x*scalarAt smoothing.cutoff x)
      (scalarAt smoothing.horizon x))
    (hHorizon : Γ ⊢[PRAAx] le (scalarAt smoothing.mesh x*pw two (two*(two*scalarAt smoothing.cutoff x)))
      (scalarAt smoothing.horizon x))
    (hClocks : Γ ⊢[PRAAx] cutoffClocks data (scalarAt smoothing.cutoff x) x)
    (hK : Γ ⊢[PRAAx] le (weightClockFloor (scalarAt smoothing.cutoff x) (scalarAt data.order x)
      (scalarAt data.tolerance x)) (scalarAt data.weightClock x))
    (hT : Γ ⊢[PRAAx] le one T)
    (hOrder : Γ ⊢[PRAAx] scalarAt data.order x ≐ zero)
    (hTol : Γ ⊢[PRAAx] le (num 3*((two*(scalarAt data.logRadius x+num 4))*T))
      (scalarAt data.tolerance x))
    (hPay : Γ ⊢[PRAAx] le
      (T*negativeCost (pw (scalarAt data.grid.scale x) (num 3)) (scalarAt data.order x))
      (succ (scalarAt data.grid.denominator x))) :
    Γ ⊢[PRAAx] distanceBounded (normalizedSample data smoothing x)
      (normalizedEntry false data smoothing x) one T ⋏
      distanceBounded (normalizedSample data smoothing x) (normalizedEntry true data smoothing x) two T := by
  let F := fact (scalarAt smoothing.cutoff x)*fact (scalarAt smoothing.horizon x)
  have hF : Γ ⊢[PRAAx] le one F :=
    positive_product _ _ (GammaEulerMesh.factorial_positive _) (GammaEulerMesh.factorial_positive _)
  have pay := zeroth_positive_budget data ((two*(scalarAt data.logRadius x+num 4))*T) x hOrder hTol
  have pos := positive_fold_at_precision data smoothing T x hN hMesh hL hHorizon hClocks hT pay
  have neg := signed_fold_at_precision data smoothing T x hN hMesh hL hHorizon hClocks hK hT pay hPay
  have pos' : Γ ⊢[PRAAx] distanceBounded (normalizedSample data smoothing x)
      (normalizedEntry false data smoothing x) one T :=
    normalize_distance _ _ F T one hF hT
      (GaussianRationalDistanceOrder.distance_congr (.eqRefl _) (.eqRefl _) (one_mul F).eqSymm (.eqRefl _) pos)
  have neg' : Γ ⊢[PRAAx] distanceBounded (normalizedSample data smoothing x)
      (normalizedEntry true data smoothing x) two T :=
    normalize_distance _ _ F T two hF hT
      (GaussianRationalDistanceOrder.distance_congr (.eqRefl _) (.eqRefl _)
        (by dsimp only [F]; ipra_ring) (.eqRefl _) neg)
  exact .andI pos' neg'

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderNormalizedGeometricEntries
