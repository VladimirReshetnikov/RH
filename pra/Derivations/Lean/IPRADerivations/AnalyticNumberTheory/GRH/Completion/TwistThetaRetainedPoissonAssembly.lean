import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaRetainedPhaseFunding
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryPoissonAssembly

/-! The two doubled residue comparisons yield the complex Poisson
estimate for the inducing primitive character. -/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRetainedPoissonAssembly

open_ipra
open LeanProofs.IPRA.Analysis
open CharacterHalfTurnReadback (halfTurnClock)
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open CharacterRootSeparation (separationPrecision)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianEuclideanDistanceName (fraction)
open GaussianRationalConjugation (point)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_triangle_same)
open GaussianRationalHorner (qadd qmul positive_product qmul_canonical)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalReciprocal (bound_congr bounded_product_one_right)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GeneratedExponentTables (count)
open RationalGaussianEmbedding (embed)
open RawExponentTableProgram (totientT)
open RetainedPrimitivePacket (conductor primitiveOrdinal)
open TwistThetaBilateralDualPrefix (bilateralPrefix bilateralBudget bilateral_prefix_theta)
open TwistThetaCharacterAmplitudes (rawCharacterBody)
open TwistThetaCoefficientPhaseTransfer (nativeData)
open TwistThetaGaussUnitEnergy (gaussSum)
open TwistThetaOriginalTruncation (thetaSum)
open TwistThetaOrdinaryPoissonAssembly (of_doubled)
open TwistThetaPoissonGaussWeight (reflectedSample)
open TwistThetaRetainedPrimitiveData (thetaParity)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def modulation (rotation P U V : PTm n) : PTm n :=
  qmul (embed (fraction V (P*U))) rotation

/-- The signed Fourier prefix supplies the actual conjugate reflected
theta at the same cutoffs and Gaussian clocks. -/
theorem compared (Q target d c l N S U V p q z s t A D rotation w : PTm n)
    (hQ : Γ ⊢[PRAAx] Q ≐ succ (pred Q)) (ht : Γ ⊢[PRAAx] lt target (count Q))
    (hd : Γ ⊢[PRAAx] Primes.prime d) (hr : Γ ⊢[PRAAx] rem d (num 8) ≐ num 7)
    (cop : Γ ⊢[PRAAx] gcd (conductor Q target) d ≐ one)
    (hU : Γ ⊢[PRAAx] le one U) (hD : Γ ⊢[PRAAx] le one D)
    (back : Γ ⊢[PRAAx] le V (num 16*((conductor Q target*d)*U)))
    (rot : Γ ⊢[PRAAx] bounded rotation one one)
    (sep : Γ ⊢[PRAAx] le (separationPrecision (totientT (conductor Q target))) s)
    (hc : Γ ⊢[PRAAx] le (phasePrecisionFloor s) c)
    (half : Γ ⊢[PRAAx] le (halfTurnClock (totientT (conductor Q target)) s) c)
    (paidPhase : Γ ⊢[PRAAx] le ((num 16*bilateralBudget (conductor Q target) d S)*unit t) (unit s))
    (paid : Γ ⊢[PRAAx] le ((A+one)*D) (unit t)) :
    let a := conductor Q target
    let b := primitiveOrdinal Q target
    let P := a*d
    let j := thetaParity Q target
    let x := thetaSum rawCharacterBody N d U V j p (nativeData Q target c s) z
    let y := thetaSum rawCharacterBody S d V (P*U) j q (nativeData Q target c s) z
    let B := bilateralPrefix a b d c l S V (P*U) j q z
    let G := qmul rotation (gaussSum a b d c l)
    (Γ ⊢[PRAAx] distanceBounded w (qadd x x) one D) →
    (Γ ⊢[PRAAx] distanceBounded w (qmul (modulation rotation P U V) B) A (unit t)) →
    (Γ ⊢[PRAAx] distanceBounded x (reflectedSample G (point y) P U V) one D) := by
  intro a b P j x y B G spatial modes
  let m := modulation rotation P U V
  let g := gaussSum a b d c l
  let Y := qmul g (point y)
  let targetValue := reflectedSample G (point y) P U V
  have ha := (RetainedPrimitivePacket.selected_induces Q target hQ ht).andE₁
  have hP := positive_product _ _ ha (le_trans Common.one_le_two hd.andE₁)
  have hPU := positive_product _ _ hP hU
  have bcap : Γ ⊢[PRAAx] bounded (embed (fraction V (P*U))) (num 16) one := by
    have primal := GaussianEulerExponentCompactBounds.fraction_bound V (P*U) (num 16) hPU back
    exact bound_congr (GaussianEulerDecayOrder.fraction_embedding V (P*U) hPU).eqSymm (.eqRefl _) (.eqRefl _) primal
  have cap : Γ ⊢[PRAAx] bounded m (num 16) one :=
    bound_congr (.eqRefl _) (Common.mul_one_right _) (.eqRefl _)
      (bounded_product_one_right (le_refl one) bcap rot)
  have phase : Γ ⊢[PRAAx] distanceBounded B (qadd Y Y) (bilateralBudget a d S) (unit s) :=
    bilateral_prefix_theta Q target d c l S V (P*U) q z s hQ ht hd hr cop sep hc half hPU
  have scaled := distance_mul_left_one (unit_positive s) cap phase
  have phasePaid := distance_radius_mono _ _ _ _ _ _ (unit_positive s) (unit_positive t)
    (le_congr (.eqRefl _) (one_mul _).eqSymm paidPhase) scaled
  have aligned : Γ ⊢[PRAAx] qmul m (qadd Y Y) ≐ qadd targetValue targetValue := by
    ipra_gauss_eq using [m, modulation, Y, G, g, targetValue, reflectedSample]
  have expanded := distance_triangle_same w _ _ A one (unit t) (unit_positive t) modes phasePaid
  have folded := distance_congr (.eqRefl _) aligned (.eqRefl _) (.eqRefl _) expanded
  have dual := distance_radius_mono _ _ _ _ _ _ (unit_positive t) hD
    (le_congr (.eqRefl _) (one_mul (unit t)).eqSymm paid) folded
  exact of_doubled x targetValue w D hD (GaussianRationalFiniteSum.sum_canonical _ _ _) (qmul_canonical _ _) spatial dual

#print axioms compared

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRetainedPoissonAssembly
