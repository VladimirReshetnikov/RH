import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderSignedEulerPrefix
import IPRADerivations.Analysis.RationalArithmetic.Directions.GaussianRationalTravelScaling
import IPRADerivations.Analysis.Polynomials.RootFinding.Adequacy.GaussianRootAdequacySchedule

/-! Normalize the signed Euler projection before paying its approximation
error. The original factorials and both character counts cancel exactly. -/

set_option autoImplicit false
set_option maxHeartbeats 700000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderNormalizedEulerProjection

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA (shiftBody)
open LeanProofs.IPRA.Analysis.Products (fact)
open GaussianRationalHorner (qmul positive_product)
open GaussianRationalSyntheticDivision (qmul_congr qone)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianReciprocalHorner (qmul_associative qmul_one_right)
open GaussianRationalFiniteSum (sum sum_canonical)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalRoundedPower (distance_mul_left)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono)
open GaussianDominantPairAlgebra (radiusPoint radius_congr radius_multiply radius_bounded)
open GaussianRootSchedule (binaryLength binary_length_correct)
open GaussianCoefficientNameBounds (unit_positive)
open StandardGaussianFiniteFolds (naturalPoint)
open GeneratedExponentTables (count)
open SignedGammaWindowSelection.Grid (scalarAt)
open PrimeRemainderHarmonicBound (SmoothingData)
open PrimeRemainderGeometricHinge (lastCutoff arithmeticCoefficient)
open PrimeRemainderObservedEntryFold (Observation sampledBody)
open PrimeRemainderEntryFold (weightedBody)
open PrimeRemainderEulerPrefixReadback (selectedBody sampled_fold_as_euler_prefix)
open PrimeRemainderSignedEulerProjection (clearingCount)
open PrimeRemainderSignedEulerPrefix (projectedBody projected_prefix)
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open RetainedCharacterColumnCancellation (relativeColumnPrecision)
open GaussianHarmonicLogarithmName (clock)
open GammaEulerConstantName (mesh)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem reciprocal_cancel (u z : PTm n) (hu : Γ ⊢[PRAAx] le one u)
    (hz : Γ ⊢[PRAAx] GaussianRationalHorner.canonical z) :
    Γ ⊢[PRAAx] qmul (radiusPoint one u) (qmul (naturalPoint u) z) ≐ z := by
  have inv : Γ ⊢[PRAAx] qmul (radiusPoint one u) (naturalPoint u) ≐ qone := by
    change Γ ⊢[PRAAx] qmul (radiusPoint one u) (radiusPoint u one) ≐ qone
    exact (radius_multiply _ _ _ _ hu (le_refl one)).eqTrans
      ((radius_congr (one_mul u) (Common.mul_one_right u)).eqTrans
        (GaussianRationalTravelScaling.diagonal_point u hu))
  exact (qmul_associative _ _ _).eqSymm.eqTrans
    ((qmul_congr inv (.eqRefl _)).eqTrans ((qmul_commutative _ _).eqTrans (qmul_one_right z hz)))

private def initialCutoff (data : Observation) (x : PTm n) : PTm n :=
  scalarAt (lastCutoff data.grid (pred data.length)) x

/-- The original observed fold normalized by both of its factorials. -/
def normalizedSample (data : Observation) (smoothing : SmoothingData) (x : PTm n) : PTm n :=
  let N := scalarAt smoothing.cutoff x
  let F := fact N*fact (scalarAt smoothing.horizon x)
  let W := weightedBody (arithmeticCoefficient smoothing) (sampledBody data)
  qmul (radiusPoint one F) (sum W (succ N) x)

/-- The same actual finite prefix, evaluated via the two generated
character columns and divided by their common augmented count. -/
def normalizedProjection (data : Observation) (smoothing : SmoothingData) (x p : PTm n) : PTm n :=
  let q := scalarAt smoothing.modulus x
  let d := scalarAt smoothing.twist x
  qmul (radiusPoint one (clearingCount q d))
    (sum (projectedBody data smoothing) (initialCutoff data x) (pairT p x))

/-- The precision cost after canceling both factorials and both character
counts. Only the actual number of terms, logarithmic order and product
modulus enter the final numerator. -/
def errorNumerator (X q d b k : PTm n) : PTm n :=
  (X*(b*pw b k))*(one+two*(q*d))

/-- A common sample clock for the two projections. -/
def phaseClock (q d s : PTm n) : PTm n :=
  phasePrecisionFloor (relativeColumnPrecision q s)+phasePrecisionFloor (relativeColumnPrecision (q*d) s)

/-- Direct normalized comparison with no factorial or character-count
factor in the error radius. -/
theorem normalized_projection (data : Observation) (smoothing : SmoothingData) (x p s b : PTm n)
    (hS : Γ ⊢[PRAAx] le one (scalarAt data.grid.denominator x))
    (hH : Γ ⊢[PRAAx] le one (scalarAt data.length x))
    (hN : Γ ⊢[PRAAx] le (initialCutoff data x) (scalarAt smoothing.cutoff x))
    (hM : Γ ⊢[PRAAx] scalarAt smoothing.mesh x ≐ mesh (clock (scalarAt data.logarithmClock x)))
    (hL : Γ ⊢[PRAAx] le (scalarAt smoothing.mesh x*scalarAt smoothing.cutoff x) (scalarAt smoothing.horizon x))
    (hb : Γ ⊢[PRAAx] le (initialCutoff data x) (pw two b))
    (hq : Γ ⊢[PRAAx] le one (scalarAt smoothing.modulus x))
    (hd : Γ ⊢[PRAAx] le one (scalarAt smoothing.twist x))
    (hQ : Γ ⊢[PRAAx] le two (scalarAt smoothing.modulus x*scalarAt smoothing.twist x))
    (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor (relativeColumnPrecision (scalarAt smoothing.modulus x) s)) p)
    (hP : Γ ⊢[PRAAx] le (phasePrecisionFloor
      (relativeColumnPrecision (scalarAt smoothing.modulus x*scalarAt smoothing.twist x) s)) p) :
    let X := initialCutoff data x
    let q := scalarAt smoothing.modulus x
    let d := scalarAt smoothing.twist x
    Γ ⊢[PRAAx] distanceBounded (normalizedProjection data smoothing x p) (normalizedSample data smoothing x)
      (errorNumerator X q d b (scalarAt data.order x)) (pw two s) := by
  intro X q d
  let k := scalarAt data.order x
  let D := clearingCount q d
  let N := scalarAt smoothing.cutoff x
  let L := scalarAt smoothing.horizon x
  let F := fact N*fact L
  let E := pw two s
  let A := errorNumerator X q d b k
  let g := shiftBody (selectedBody data smoothing)
  let S := sum g X x
  let J := normalizedProjection data smoothing x p
  let T := normalizedSample data smoothing x
  have hE : Γ ⊢[PRAAx] le one E := unit_positive s
  have hD : Γ ⊢[PRAAx] le one D := positive_product _ _ (Common.one_le_succ _) (Common.one_le_succ _)
  have hF : Γ ⊢[PRAAx] le one F := positive_product _ _
    (GammaEulerMesh.factorial_positive N) (GammaEulerMesh.factorial_positive L)
  have literal : Γ ⊢[PRAAx] T ≐ S :=
    (qmul_congr (.eqRefl _) (sampled_fold_as_euler_prefix data smoothing x hS hH hN hM hL)).eqTrans
      (reciprocal_cancel F S hF (sum_canonical g X x))
  have projected := distance_mul_left hD hE (radius_bounded one D hD)
    (projected_prefix data smoothing X x p s b hb hq hd hQ hp hP)
  change Γ ⊢[PRAAx] distanceBounded J (qmul (radiusPoint one D) (qmul (naturalPoint D) S))
    (one*(X*((b*pw b k)*(D*(one+two*(q*d)))))) (D*E) at projected
  have scaled : Γ ⊢[PRAAx] distanceBounded J T (D*A) (D*E) :=
    distance_congr (.eqRefl _) ((reciprocal_cancel D S hD (sum_canonical g X x)).eqTrans literal.eqSymm)
      (by dsimp only [A,errorNumerator]; ipra_ring) (.eqRefl _) projected
  exact distance_radius_mono J T (D*A) (D*E) A E (positive_product _ _ hD hE) hE
    (le_of_eq_add (d := zero) (by ipra_ring)) scaled

/-- Supply a primitive-recursive phase clock that pays any requested
dyadic precision in the normalized comparison. -/
theorem computed_normalized_projection (data : Observation) (smoothing : SmoothingData) (x r : PTm n)
    (hS : Γ ⊢[PRAAx] le one (scalarAt data.grid.denominator x))
    (hH : Γ ⊢[PRAAx] le one (scalarAt data.length x))
    (hN : Γ ⊢[PRAAx] le (initialCutoff data x) (scalarAt smoothing.cutoff x))
    (hM : Γ ⊢[PRAAx] scalarAt smoothing.mesh x ≐ mesh (clock (scalarAt data.logarithmClock x)))
    (hL : Γ ⊢[PRAAx] le (scalarAt smoothing.mesh x*scalarAt smoothing.cutoff x) (scalarAt smoothing.horizon x))
    (hq : Γ ⊢[PRAAx] le one (scalarAt smoothing.modulus x))
    (hd : Γ ⊢[PRAAx] le one (scalarAt smoothing.twist x))
    (hQ : Γ ⊢[PRAAx] le two (scalarAt smoothing.modulus x*scalarAt smoothing.twist x)) :
    let X := initialCutoff data x
    let q := scalarAt smoothing.modulus x
    let d := scalarAt smoothing.twist x
    let b := binaryLength X
    let s := r+binaryLength (errorNumerator X q d b (scalarAt data.order x))
    Γ ⊢[PRAAx] distanceBounded (normalizedProjection data smoothing x (phaseClock q d s))
      (normalizedSample data smoothing x) one (pw two r) := by
  intro X q d b s
  let A := errorNumerator X q d b (scalarAt data.order x)
  let p := phaseClock q d s
  have old := normalized_projection data smoothing x p s b hS hH hN hM hL
    (binary_length_correct X).andE₁ hq hd hQ (le_add_right _ _) (le_add_left _ _)
  exact distance_radius_mono _ _ A _ one _ (unit_positive s) (unit_positive r)
    (le_congr (.eqRefl _) (one_mul _).eqSymm (GaussianRootAdequacySchedule.binary_power_budget A r)) old

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderNormalizedEulerProjection
