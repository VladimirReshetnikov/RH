import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderNamedMeshClock
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.SignedGammaNamedPhysicalNode
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.SignedGammaRationalNodeExponential

/-!
# Compare the literal geometric base at a physical mesh node

Hold the original coarse center and the actual finite harmonic
observation fixed. Pay the error of the literal multiplier power, the
replacement by the named increment, and the multiplication by the exact
center at a common requested dyadic precision.
-/

set_option autoImplicit false
set_option maxHeartbeats 780000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SignedGammaLiteralNodeComparison

open_ipra
open LeanProofs.IPRA.Analysis
open CenteredGeometricPrimeMoment (harmonicSlope harmonic_slope_bounds)
open GaussianBoundedIntegerExponentialSample (sampleBudget)
open GaussianCoefficientNameBounds (bounded_radius_mono unit unit_positive)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded)
open GaussianGammaCanonicalExponent (constantF constant_at constant_regular)
open GaussianGammaFiniteApproximantName (exponential_input)
open GaussianNameArithmetic (multiplyData multiplyF multiplyModulus)
open GaussianNameEquivalence (cross_diagonal_at)
open GaussianNameRingLaws (multiply_sample_error)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_symmetric distance_triangle_same)
open GaussianRationalHorner (qadd qmul)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalReciprocal (power)
open GaussianRationalRoundedPower (multiply_distance_bound)
open GaussianRationalSyntheticDivision (qmul_congr)
open GammaEulerMesh (factorial_positive)
open PrimeRemainderHarmonicEntryReadback (mesh)
open PrimeRemainderNamedMeshClock (clock exponential_at_mesh_precision)
open PrimeRemainderNamedRateReplacement (node_regular)
open Products (fact)
open RationalHarmonicInterval (horizon left_horizon)
open SignedGammaExponentialRateStep (multiplier)
open SignedGammaNamedExponentialRate (cutoff)
open SignedGammaNamedPhysicalNode (center_times_increment exponentData exponentF sampleData sampleF)
open SignedGammaRationalNodeExponential (multiplier_power_against_rational_node)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def powerCost (A N i : PTm n) : PTm n := sampleBudget N i (A+one) one (num 4)+two
def centerCost (S M Q i : PTm n) : PTm n :=
  multiplyModulus constantF sampleF (radiusPoint S (succ S)) (sampleData S M (radiusPoint i Q))+one+two

private theorem center_unit_bound (S : PTm n) :
    Γ ⊢[PRAAx] bounded (radiusPoint S (succ S)) one one := by
  have hpos := Common.one_le_succ (Γ := Γ) S
  exact bounded_radius_mono _ _ _ _ _ hpos (le_refl one)
    (le_congr (Common.mul_one_right S).eqSymm (one_mul (succ S)).eqSymm (le_succ_self S))
    (radius_bounded S (succ S) hpos)

theorem compare_at_node (S a Q N l L p y v r i : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (ha : Γ ⊢[PRAAx] le one a) (hQ : Γ ⊢[PRAAx] le one Q)
    (hi : Γ ⊢[PRAAx] lt i N)
    (hL : Γ ⊢[PRAAx] le (horizon (succ S) S (mesh l)) L)
    (hsmall : Γ ⊢[PRAAx] le (pw a (num 3)) Q)
    (hl : Γ ⊢[PRAAx] le (clock S a Q N r) l)
    (hv : Γ ⊢[PRAAx] le (clock S a Q N r) v)
    (hp : Γ ⊢[PRAAx] le (clock S a Q N r) p)
    (hy : Γ ⊢[PRAAx] le (clock S a Q N r) y)
    (hpow : Γ ⊢[PRAAx] le (powerCost (harmonicSlope a S (mesh l) L) N i*unit r) (unit p))
    (hcenter : Γ ⊢[PRAAx] le (centerCost S (pw a (num 3)) Q i*unit r) (unit y)) :
    let M := pw a (num 3)
    let A := harmonicSlope a S (mesh l) L
    let u := multiplier A (fact L) Q (cutoff A p)
    let t := qadd (radiusPoint one M) (radiusPoint i Q)
    Γ ⊢[PRAAx] distanceBounded
      (qmul (radiusPoint S (succ S)) (power u i)) (ap2 sampleF y (sampleData S M t)) (num 3) (unit r) := by
  intro M A u t
  let h := radiusPoint i Q
  let X := sampleData S M h
  let z := radiusPoint S (succ S)
  let atNode := ap2 sampleF y (sampleData S M t)
  let inc := ap2 sampleF y X
  let B := multiplyModulus constantF sampleF z X+one
  have hM : Γ ⊢[PRAAx] le one M := pw_one_le ha (num 3)
  have hF := factorial_positive (Γ := Γ) L
  have hMesh := GammaEulerConstantName.mesh_positive (Γ := Γ) (GaussianHarmonicLogarithmName.clock l)
  have hH := le_trans (left_horizon (succ S) S (mesh l)) hL
  have cap : Γ ⊢[PRAAx] le A (M*fact L) :=
    le_trans (le_congr (one_mul A) (.eqRefl _) (mul_le_mul_right A hS))
      (harmonic_slope_bounds a S (mesh l) L hMesh hH).andE₂
  have hN := le_trans (zero_lt_succ i) hi
  have raw := multiplier_power_against_rational_node A (fact L) Q M p N i hF hQ cap hsmall hN (le_of_lt hi)
  have first := distance_radius_mono _ _ _ _ one (unit r) (unit_positive p) (unit_positive r)
    (le_congr (.eqRefl _) (one_mul (unit p)).eqSymm hpow) raw
  have second : Γ ⊢[PRAAx] distanceBounded
      (ap2 GaussianPositiveRationalExponentialDecay.negF p
        (PrimeRemainderNamedRateReplacement.finiteNodeData S a i Q l L))
      inc one (unit r) :=
    exponential_at_mesh_precision S a i Q N l L r p y v hS hQ hi hL hl hv hp hy
  have step : Γ ⊢[PRAAx] distanceBounded (qmul z (power u i)) (qmul z inc) (one+one) (unit r) :=
    multiply_distance_bound z _ _ (one+one) (unit r) (unit_positive r) (center_unit_bound S)
      (distance_triangle_same _ _ _ _ _ _ (unit_positive r) first second)
  have hx := GaussianRadiusExponentialName.name_regular exponentF _ (exponentData S M h)
    (exponential_input exponentF _ (node_regular S a i Q hS))
  have prod := multiply_sample_error constantF sampleF z X y (constant_regular z) hx
  have identity := cross_diagonal_at y (center_times_increment S M h hS hM)
  have add : Γ ⊢[PRAAx] distanceBounded (qmul z inc) atNode (B+two) (unit y) :=
    distance_triangle_same _ _ _ _ _ _ (unit_positive y)
      (distance_congr (qmul_congr (constant_at y z) (.eqRefl _)) (.eqRefl _) (.eqRefl _) (.eqRefl _)
        (distance_symmetric _ _ _ _ (unit_positive y) prod)) identity
  have paid := distance_radius_mono _ _ _ _ one (unit r) (unit_positive y) (unit_positive r)
    (le_congr (.eqRefl _) (one_mul (unit y)).eqSymm hcenter) add
  exact distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (distance_triangle_same _ _ _ _ _ _ (unit_positive r) step paid)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SignedGammaLiteralNodeComparison
