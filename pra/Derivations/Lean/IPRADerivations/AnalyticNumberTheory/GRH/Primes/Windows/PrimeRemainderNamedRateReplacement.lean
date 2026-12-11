import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderHarmonicSlopeLog
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.SignedGammaNamedGeometricCenter
import IPRADerivations.Analysis.Names.Order.GaussianNamedRealOrderLinear
import IPRADerivations.Analysis.Exponential.PositiveAxis.FiniteEstimates.GaussianPositiveRationalExponentialDecay
import IPRADerivations.Analysis.Polynomials.RootFinding.Adequacy.GaussianRootAdequacySchedule
import IPRADerivations.Core.BinderTactics
import IPRADerivations.Analysis.RationalArithmetic.Distances.MetricTactics

/-! Compare the literal rational exponential at each fine node with the
exponential of the original logarithm of the geometric rate. -/

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderNamedRateReplacement

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.Products (fact)
open CenteredGeometricPrimeMoment (harmonicSlope harmonic_slope_bounds)
open GammaEulerMesh (factorial_positive)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded radius_congr radius_multiply)
open GaussianEuclideanDistanceName (pointCN)
open GaussianExponentialRadiusIndependence (input_widen same_input_cross)
open GaussianExponentialReference (unit_monotone)
open GaussianGammaCanonicalExponent (constantF constant_at constant_regular)
open GaussianGammaFiniteApproximantName (exponentialInputData exponential_input)
open GaussianNameArithmetic (multiplyF multiplyData multiplyModulus multiply_fast)
open GaussianNameEquivalence (crossEquivalent cross_at cross_trans)
open GaussianNameRingLaws (negativeF negativeData multiply_sample_error)
open GaussianPositiveRationalExponentialDecay (actual_positive_input negData negF)
open GaussianPositiveRationalLogarithm (logF)
open GaussianRadiusExponentialName (input inputPrecision index)
open GaussianRationalDistanceOrder (distance_congr distance_two_errors)
open GaussianRationalHorner (qmul qzero)
open GaussianRationalMetric (bounded distanceBounded qsub)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalRadiusExponentialLipschitz (scalar_sum_lipschitz)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalRoundedPower (distance_mul_left_one multiplication_difference)
open GaussianRationalSyntheticDivision (qmul_zero_right qsub_congr)
open PrimeRemainderHarmonicEntryReadback (mesh)
open PrimeRemainderHarmonicSlopeLog (clockFloor finiteSlope namedSlope)
open RationalHarmonicInterval (horizon)
open SignedGammaNamedGeometricCenter (slopeData)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def coefficient (i Q : PTm n) : PTm n := qsub qzero (radiusPoint i Q)
def nodeF : PR 2 := multiplyF constantF logF
def nodeData (S a i Q : PTm n) : PTm n :=
  multiplyData constantF logF (coefficient i Q) (slopeData S (pw a (num 3)))

def nodeExpF : PR 2 := GaussianRadiusExponentialName.nameF nodeF
def nodeExpData (S a i Q : PTm n) : PTm n := exponentialInputData nodeF (nodeData S a i Q)
def finiteNodeData (S a i Q l L : PTm n) : PTm n :=
  negData (i*harmonicSlope a S (mesh l) L) (fact L*Q) one

private def baseLogData (S : PTm n) : PTm n := GaussianPositiveRationalLogarithm.data (succ S) S
private def scaledLogCost (S a : PTm n) : PTm n :=
  GaussianNaturalScaleProductName.sampleCost logF (pw a (num 3)) (baseLogData S)

def argumentBudget (S a i Q : PTm n) : PTm n :=
  i*(one+(two+scaledLogCost S a)) +
    (multiplyModulus constantF logF (coefficient i Q) (slopeData S (pw a (num 3)))+one)

private theorem power_log_regular (S a : PTm n) (hS : Γ ⊢[PRAAx] le one S) :
    Γ ⊢[PRAAx] pointCN logF (slopeData S (pw a (num 3))) :=
  GaussianPositiveRationalLogarithm.name_regular _ _
    (.andI (pw_one_le (Common.one_le_succ S) _) (pw_one_le hS _))

theorem node_regular (S a i Q : PTm n) (hS : Γ ⊢[PRAAx] le one S) :
    Γ ⊢[PRAAx] pointCN nodeF (nodeData S a i Q) :=
  multiply_fast constantF logF _ _ (constant_regular _) (power_log_regular S a hS)

private theorem power_log_comparison (S a t v : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (ht : Γ ⊢[PRAAx] le t v) :
    Γ ⊢[PRAAx] distanceBounded (namedSlope a S v) (ap2 logF t (slopeData S (pw a (num 3))))
      (two+scaledLogCost S a) (unit t) := by
  let M := pw a (num 3)
  let T := GaussianHarmonicIntegerExponential.originalExponentF
  let Z := GaussianHarmonicIntegerExponential.originalExponentData M (succ S) S
  let X := baseLogData S
  have hX : Γ ⊢[PRAAx] pointCN logF X := GaussianPositiveRationalLogarithm.name_regular _ _ (.andI (Common.one_le_succ S) hS)
  have support := GaussianHarmonicIntegerExponential.row_source (succ S) S (Common.one_le_succ S) hS
  have logPower := GaussianHarmonicLogarithmPower.original_logarithm_power (succ S) S M support.andE₂.andE₁
  have scaled := GaussianHarmonicIntegerExponential.scaled_to_original_exponent M (succ S) S S (succ S) support
  have he : Γ ⊢[PRAAx] crossEquivalent logF T (slopeData S M) Z := cross_trans _ _ _ _ _ _ logPower scaled
  have htU := unit_positive (Γ := Γ) t
  have wide := distance_two_errors _ _ _ _ _ htU (unit_positive v) htU (le_refl _) (unit_monotone ht)
    (cross_at logF T (slopeData S M) Z t v he)
  have precise' : Γ ⊢[PRAAx] distanceBounded (ap2 T v Z) (namedSlope a S v)
      (scaledLogCost S a) (unit t) := by
    ipra_radius_mono (GaussianNaturalScaleProductName.sample_error logF M X v hX)
      with [htU, unit_positive (Γ := Γ) v, unit_positive (Γ := Γ) t, unit_monotone ht]
      using [scaledLogCost, M, X, baseLogData]
  ipra_metric_chain [precise', wide] with [htU]

private theorem coefficient_bound (i Q : PTm n) (hQ : Γ ⊢[PRAAx] le one Q) :
    Γ ⊢[PRAAx] bounded (coefficient i Q) i one := by
  have hr : Γ ⊢[PRAAx] bounded (radiusPoint i Q) i one := by
    ipra_radius_mono (radius_bounded i Q hQ) with [hQ]
  ipra_bound_arith with [hr] using [coefficient]

private theorem finite_argument_eq (S a i Q l L : PTm n) (hQ : Γ ⊢[PRAAx] le one Q) :
    Γ ⊢[PRAAx] qmul (coefficient i Q) (finiteSlope a S l L) ≐
      qsub qzero (radiusPoint (i*harmonicSlope a S (mesh l) L) (fact L*Q)) := by
  let A := harmonicSlope a S (mesh l) L
  let F := fact L
  have h := (radius_multiply A F i Q (factorial_positive L) hQ).eqTrans
    (radius_congr (mul_comm A i) (.eqRefl (F*Q)))
  exact (qmul_commutative _ _).eqTrans
    ((multiplication_difference (finiteSlope a S l L) qzero (radiusPoint i Q)).eqSymm.eqTrans
      (qsub_congr (qmul_zero_right _) h))

/-- The finite argument and original named argument can be compared at
the exact exponent-query precision using independent harmonic and log clocks. -/
theorem argument_comparison (S a i Q l L t v : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hQ : Γ ⊢[PRAAx] le one Q)
    (hL : Γ ⊢[PRAAx] le (horizon (succ S) S (mesh l)) L)
    (hl : Γ ⊢[PRAAx] le (clockFloor a (unit t)) l)
    (hv : Γ ⊢[PRAAx] le (clockFloor a (unit t)) v)
    (ht : Γ ⊢[PRAAx] le t v) :
    Γ ⊢[PRAAx] distanceBounded
      (qsub qzero (radiusPoint (i*harmonicSlope a S (mesh l) L) (fact L*Q)))
      (ap2 nodeF t (nodeData S a i Q)) (argumentBudget S a i Q) (unit t) := by
  let M := pw a (num 3)
  let C := coefficient i Q
  let X := slopeData S M
  have htU := unit_positive (Γ := Γ) t
  have finite := PrimeRemainderHarmonicSlopeLog.slope_against_named_log_at_denominator
    a S l v L (unit t) hS htU hL hl hv
  have through : Γ ⊢[PRAAx] distanceBounded (finiteSlope a S l L) (ap2 logF t X)
      (one+(two+scaledLogCost S a)) (unit t) := by
    ipra_metric_chain [finite, power_log_comparison S a t v hS ht] with [htU]
  have scaled := distance_mul_left_one htU (coefficient_bound i Q hQ) through
  have prod := multiply_sample_error constantF logF C X t (constant_regular C) (power_log_regular S a hS)
  ipra_metric_chain [finite_argument_eq S a i Q l L hQ, scaled, prod]
    with [htU, constant_at t C] using [argumentBudget]

private def rationalF : PR 2 := negativeF constantF
private def finiteArgumentData (S a i Q l L : PTm n) : PTm n :=
  negativeData (radiusPoint (i*harmonicSlope a S (mesh l) L) (fact L*Q))

/-- The radius for every finite exponent uses only the grid and node index.
The exponential clock is fixed before choosing the harmonic and factorial cutoffs. -/
private theorem finite_argument_input (S a i Q l L : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hQ : Γ ⊢[PRAAx] le one Q)
    (hL : Γ ⊢[PRAAx] le (horizon (succ S) S (mesh l)) L) :
    Γ ⊢[PRAAx] input rationalF (i*pw a (num 3)) (finiteArgumentData S a i Q l L) := by
  let M := pw a (num 3)
  let A := harmonicSlope a S (mesh l) L
  let F := fact L
  let R := i*M
  let X := radiusPoint (i*A) (F*Q)
  have hMesh := GammaEulerConstantName.mesh_positive (Γ := Γ) (GaussianHarmonicLogarithmName.clock l)
  have up := (harmonic_slope_bounds a S (mesh l) L hMesh
    (le_trans (RationalHarmonicInterval.left_horizon (succ S) S (mesh l)) hL)).andE₂
  have hA := le_trans (le_congr (one_mul A) (.eqRefl _) (mul_le_mul_right A hS)) up
  have hFQ := le_congr (Common.mul_one_right F) (.eqRefl _) (mul_le_mul_left F hQ)
  have hBound : Γ ⊢[PRAAx] bounded X R one := by
    ipra_radius_mono (radius_bounded (i*A) (F*Q) (by ipra_pos [factorial_positive (Γ := Γ) L, hQ]))
      with [mul_le_mul_left i hA, mul_le_mul_left R hFQ, factorial_positive (Γ := Γ) L, hQ]
      using [R, X, M, A, F]
  have hInput : Γ ⊢[PRAAx] input constantF R X := by
    refine .andI (constant_regular X) ?_
    ipra_enter with [shifted := hBound]
    exact bound_congr (constant_at (var 0) _).eqSymm (.eqRefl _) (.eqRefl _) shifted
  exact GaussianExponentialInverse.negative_input constantF R X hInput

def commonRadius (S a i Q : PTm n) : PTm n :=
  i*pw a (num 3)+GaussianNameBounds.U nodeF (nodeData S a i Q)

def argumentPrecision (S a i Q p : PTm n) : PTm n := inputPrecision (commonRadius S a i Q) p

def exponentialBudget (S a i Q : PTm n) : PTm n := two+argumentBudget S a i Q+two

def workingPrecision (S a i Q r : PTm n) : PTm n :=
  r+GaussianRootSchedule.binaryLength (exponentialBudget S a i Q)

/-- Both original exponentials may be observed at independently later
clocks. The rational side is the exact negative-exponential program used
by the literal fine-node comparison. -/
theorem exponential_comparison (S a i Q l L p x y v : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hQ : Γ ⊢[PRAAx] le one Q)
    (hL : Γ ⊢[PRAAx] le (horizon (succ S) S (mesh l)) L)
    (hl : Γ ⊢[PRAAx] le (clockFloor a (unit (argumentPrecision S a i Q p))) l)
    (hv : Γ ⊢[PRAAx] le (clockFloor a (unit (argumentPrecision S a i Q p))) v)
    (ht : Γ ⊢[PRAAx] le (argumentPrecision S a i Q p) v)
    (hx : Γ ⊢[PRAAx] le p x) (hy : Γ ⊢[PRAAx] le p y) :
    Γ ⊢[PRAAx] distanceBounded (ap2 negF x (finiteNodeData S a i Q l L))
      (ap2 nodeExpF y (nodeExpData S a i Q)) (exponentialBudget S a i Q) (unit p) := by
  let A := harmonicSlope a S (mesh l) L
  let D := fact L*Q
  let C := radiusPoint (i*A) D
  let U := finiteArgumentData S a i Q l L
  let V := nodeData S a i Q
  let R := GaussianNameBounds.U nodeF V
  let W := commonRadius S a i Q
  let T := argumentPrecision S a i Q p
  let K := index W p
  let B := argumentBudget S a i Q
  have hR := exponential_input nodeF V (node_regular S a i Q hS)
  have hNode : Γ ⊢[PRAAx] input nodeF W V :=
    input_widen nodeF R W V hR (le_add_left _ _)
  have hFinite : Γ ⊢[PRAAx] input rationalF W U :=
    input_widen rationalF _ W U (finite_argument_input S a i Q l L hS hQ hL) (le_add_right _ _)
  have hOriginal : Γ ⊢[PRAAx] input rationalF (i*A+one) U :=
    GaussianExponentialInverse.negative_input constantF _ C
      (actual_positive_input (i*A) D one (by ipra_pos [factorial_positive (Γ := Γ) L, hQ]))
  have pU := unit_positive (Γ := Γ) p
  have tU := unit_positive (Γ := Γ) T
  have combined := argument_comparison S a i Q l L T v hS hQ hL hl hv ht
  have queries := distance_congr (GaussianNamedRealOrderLinear.negative_constant_at C T).eqSymm
    (.eqRefl _) (.eqRefl _) (.eqRefl _) combined
  have lipschitz := scalar_sum_lipschitz _ _ W B (unit T) K tU
    (GaussianRadiusExponentialName.query_bound rationalF W U p hFinite)
    (GaussianRadiusExponentialName.query_bound nodeF W V p hNode) queries
  have factorPay : Γ ⊢[PRAAx] le (GaussianRationalRadiusExponentialLipschitz.factor W K*unit p) (unit T) := by
    ipra_le! with [GaussianRadiusExponentialName.precision_budget (Γ := Γ) W p]
      using [T, K, argumentPrecision]
  have middle : Γ ⊢[PRAAx] distanceBounded (ap2 negF p (GaussianRadiusExponentialName.data W U))
      (ap2 nodeExpF p (GaussianRadiusExponentialName.data W V)) B (unit p) := by
    ipra_metric_chain [GaussianRadiusExponentialName.sample_at rationalF W p U, lipschitz,
      GaussianRadiusExponentialName.sample_at nodeF W p V]
      with [pU, tU, mul_le_mul_left B factorPay]
  have first := distance_two_errors _ _ _ _ _ (unit_positive x) pU pU (unit_monotone hx) (le_refl _)
    (cross_at negF negF (finiteNodeData S a i Q l L) (GaussianRadiusExponentialName.data W U) x p
      (same_input_cross rationalF (i*A+one) W U hOriginal hFinite))
  have last := distance_two_errors _ _ _ _ _ pU (unit_positive y) pU (le_refl _) (unit_monotone hy)
    (cross_at nodeExpF nodeExpF (GaussianRadiusExponentialName.data W V) (nodeExpData S a i Q) p y
      (same_input_cross nodeF W R V hNode hR))
  ipra_metric_chain [first, middle, last] with [pU] using [exponentialBudget]

/-- The prescribed dyadic error is obtained by taking the harmonic,
logarithm, and both exponential observation clocks independently above
the displayed floors. -/
theorem exponential_at_precision (S a i Q l L r x y v : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hQ : Γ ⊢[PRAAx] le one Q)
    (hL : Γ ⊢[PRAAx] le (horizon (succ S) S (mesh l)) L)
    (hl : Γ ⊢[PRAAx] le (clockFloor a (unit (argumentPrecision S a i Q (workingPrecision S a i Q r)))) l)
    (hv : Γ ⊢[PRAAx] le (clockFloor a (unit (argumentPrecision S a i Q (workingPrecision S a i Q r)))) v)
    (ht : Γ ⊢[PRAAx] le (argumentPrecision S a i Q (workingPrecision S a i Q r)) v)
    (hx : Γ ⊢[PRAAx] le (workingPrecision S a i Q r) x)
    (hy : Γ ⊢[PRAAx] le (workingPrecision S a i Q r) y) :
    Γ ⊢[PRAAx] distanceBounded (ap2 negF x (finiteNodeData S a i Q l L))
      (ap2 nodeExpF y (nodeExpData S a i Q)) one (unit r) := by
  let p := workingPrecision S a i Q r
  let E := exponentialBudget S a i Q
  ipra_radius_mono (exponential_comparison S a i Q l L p x y v hS hQ hL hl hv ht hx hy)
    with [unit_positive (Γ := Γ) p, unit_positive (Γ := Γ) r,
      GaussianRootAdequacySchedule.binary_power_budget (Γ := Γ) E r] using [p, E, workingPrecision]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderNamedRateReplacement
