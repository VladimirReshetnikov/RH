import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderZerothWeightedEntries
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderZerothEntryCombination
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderZerothSampleBound
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderFiniteEulerMeanObserved

/-! Compare the original normalized zeroth prime mass with its strict-right
Euler mean, including the exact geometric factor at the cubic node. -/

set_option autoImplicit false
set_option maxHeartbeats 950000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderZerothPrimeMean

open_ipra
open LeanProofs.IPRA.Analysis
open GammaEulerConstantName (mesh)
open GaussianCoefficientNameBounds (unit)
open GaussianDominantPairAlgebra (radius_bounded radiusPoint)
open GaussianHarmonicLogarithmName (clock)
open GaussianRationalDistanceOrder (distance_symmetric)
open GaussianRationalHorner (qmul qmul_canonical)
open GaussianRationalMetric (bounded distanceBounded qsub)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRootSchedule (binaryLength)
open PrimeRemainderCenterName (source)
open PrimeRemainderDecaySchedule (negativeCost weightClockFloor)
open PrimeRemainderDirectTwistedPrefix (activeCutoff)
open PrimeRemainderEulerMeanRows (strictRightEulerMean)
open PrimeRemainderFiniteEulerMeanAlignment (floors originals)
open PrimeRemainderFiniteEulerMeanObserved (normalized_sample_against_named_mean projectionPhase)
open PrimeRemainderFiniteEulerMeanSchedule (meanPrecision)
open PrimeRemainderHarmonicBound (SmoothingData)
open PrimeRemainderNormalizedEulerProjection (normalizedSample)
open PrimeRemainderNormalizedGeometricEntries (normalizedEntry normalized_zeroth_entries)
open PrimeRemainderObservedEntryFold (Observation cutoffClocks)
open PrimeRemainderZerothEntryCombination (combined_entries_distance)
open PrimeRemainderZerothPrimeMass (normalizedPrimeMass)
open PrimeRemainderZerothSampleBound (normalized_sample_bound)
open PrimeRemainderZerothWeightedEntries (coefficient normalized_prime_mass_against_entries)
open PrincipalRightVaryingMomentName (input nameF)
open SignedGammaWindowSelection.Grid (scalarAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def precision (r : PTm n) : PTm n := r+num 3

/-- The literal finite prime moment uses the complete totient-normalized
strict-right Euler mean and the cubic-node multiplier (1/(1+1/b)).
The mass, cutoff and character clocks are all explicit. -/
theorem normalized_prime_mass_against_euler (o : Observation) (smoothing : SmoothingData)
    (r v x floor p t : PTm n) :
    let w := precision r
    let U := unit w
    let b := pw (scalarAt o.grid.scale x) (num 3)
    let S := scalarAt o.grid.denominator x
    let H := scalarAt o.length x
    let N := scalarAt smoothing.cutoff x
    let X := activeCutoff o x
    let q := scalarAt smoothing.modulus x
    let d := scalarAt smoothing.twist x
    let s := meanPrecision (succ w) q d b
    (Γ ⊢[PRAAx] le one b) →
    (Γ ⊢[PRAAx] le one S) →
    (Γ ⊢[PRAAx] le one H) →
    (Γ ⊢[PRAAx] le (S*v) H) →
    (Γ ⊢[PRAAx] scalarAt o.grid.order x ≐ zero) →
    (Γ ⊢[PRAAx] scalarAt o.order x ≐ zero) →
    (Γ ⊢[PRAAx] le one N) →
    (Γ ⊢[PRAAx] le X N) →
    (Γ ⊢[PRAAx] le one (scalarAt smoothing.mesh x)) →
    (Γ ⊢[PRAAx] scalarAt smoothing.mesh x ≐ mesh (clock (scalarAt o.logarithmClock x))) →
    (Γ ⊢[PRAAx] le (scalarAt smoothing.mesh x*N) (scalarAt smoothing.horizon x)) →
    (Γ ⊢[PRAAx] le (scalarAt smoothing.mesh x*pw two (two*(two*N))) (scalarAt smoothing.horizon x)) →
    (Γ ⊢[PRAAx] cutoffClocks o N x) →
    (Γ ⊢[PRAAx] le (weightClockFloor N (scalarAt o.order x) (scalarAt o.tolerance x)) (scalarAt o.weightClock x)) →
    (Γ ⊢[PRAAx] le (num 3*((two*(scalarAt o.logRadius x+num 4))*U)) (scalarAt o.tolerance x)) →
    (Γ ⊢[PRAAx] le (U*negativeCost b (scalarAt o.order x)) (succ S)) →
    (Γ ⊢[PRAAx] le ((num 4*(binaryLength N+num 4))*U) (unit v)) →
    (Γ ⊢[PRAAx] le ((X*(two*binaryLength X))*b*U) (succ S)) →
    (Γ ⊢[PRAAx] le (projectionPhase o smoothing (succ w) x) (p+num 552)) →
    (Γ ⊢[PRAAx] source q d) →
    (Γ ⊢[PRAAx] originals o x b X floor p) →
    (Γ ⊢[PRAAx] floors b X floor p s t) →
    let E := ap2 nameF t (input q (succ b) b zero zero b zero)
    Γ ⊢[PRAAx] distanceBounded (normalizedPrimeMass o.grid o.length smoothing x)
      (qmul (radiusPoint b (succ b)) (strictRightEulerMean s q d b one E)) one (unit r) := by
  intro w U b S H N X q d s hb hS hH hTail hGridOrder hOrder hN hX hMesh hM hL hCheb
    hClocks hK hTol hNeg hTailPay hRatePay hPhase hs ho hf E
  let A := succ S
  let C := radiusPoint b (succ b)
  let Y := normalizedSample o smoothing x
  let P := normalizedPrimeMass o.grid o.length smoothing x
  let P₀ := normalizedEntry false o smoothing x
  let N₀ := normalizedEntry true o smoothing x
  let F := qsub P₀ (qmul (coefficient o x) N₀)
  let Z := strictRightEulerMean s q d b one E
  have hU : Γ ⊢[PRAAx] le one U := by ipra_pos
  have hC : Γ ⊢[PRAAx] bounded C one one := by
    ipra_radius_mono (radius_bounded b (succ b) (by ipra_pos))
  have hY : Γ ⊢[PRAAx] bounded Y (X * (two * binaryLength X)) one :=
    normalized_sample_bound o smoothing x hS hH hX hM hL hOrder
  have weighted := normalized_prime_mass_against_entries o smoothing v x
    hS hTail hGridOrder hOrder hN hMesh hL hCheb
  have first : Γ ⊢[PRAAx] distanceBounded P F one U := by ipra_radius_mono weighted with [hTailPay]
  ipra_rcases normalized_zeroth_entries o smoothing U x hN hMesh hL hCheb hClocks hK hU hOrder hTol hNeg as ⟨sp, sn⟩
  have combine := combined_entries_distance P₀ N₀ Y (X * (two * binaryLength X)) S b U hb hU
    (qmul_canonical _ _) hY (distance_symmetric _ _ _ _ hU sp) (distance_symmetric _ _ _ _ hU sn)
  have second : Γ ⊢[PRAAx] distanceBounded F (qmul C Y) (num 4) U := by
    ipra_radius_mono combine with [mul_le_mul_right U hRatePay] using [A]
  have sampled : Γ ⊢[PRAAx] distanceBounded Y Z one U :=
    normalized_sample_against_named_mean o smoothing w x b floor p t hb hS hH hX hM hL hPhase hs ho hf
  have third : Γ ⊢[PRAAx] distanceBounded (qmul C Y) (qmul C Z) one U := by
    ipra_radius_mono (distance_mul_left_one hU hC sampled)
  have total : Γ ⊢[PRAAx] distanceBounded P (qmul C Z) (num 6) U := by
    ipra_metric_chain [first, second, third]
  have hpow : Γ ⊢[PRAAx] U ≐ num 8 * unit r := by
    dsimp only [U, w, precision]
    ipra_pow_eq
  ipra_radius_mono total with [hpow]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderZerothPrimeMean
