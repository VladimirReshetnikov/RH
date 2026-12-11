import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaReciprocalOriginalFold
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaReciprocalOriginalPolynomial

/-! The actual compact folded norm bound reaches the exact same slice
of the stored strip polynomial, with one paid Taylor observation unit. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaReciprocalOriginalSliceBound

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (bounded_radius_mono unit unit_positive)
open GaussianEuclideanDistanceName (fraction)
open GaussianEulerIntegrandName (coefficient)
open GaussianRationalDistanceOrder (distance_radius_mono distance_symmetric)
open GaussianRationalHorner (evaluate positive_product)
open GaussianRationalMetric (bounded)
open RationalArgmin (rationalLE)
open RationalArithmetic (add)
open TwistThetaAmplitudes (unitAmplitudes)
open TwistThetaCommonMellinPolynomialSlices (originPolynomialSlice)
open TwistThetaLeftMellinFineCells (thetaRadius powerPrecision)
open TwistThetaLeftMellinPowerNorm (halfReal)
open TwistThetaMellinAffinePower (centered)
open TwistThetaPanelSchedule (mesh precision)
open TwistThetaReciprocalDetectorClock (normClock)
open TwistThetaReciprocalDetectorRange (refinement)
open TwistThetaReciprocalOriginalFold (original_compact_bound_at_phase)
open TwistThetaReciprocalOriginalMajorants (poissonRows)
open TwistThetaReciprocalOriginalPolynomial (sliceLogs original_slice_polynomial_distance)
open TwistThetaRefinedGridQuadrature (refinedGrid)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The original detector cap controls the stored compact low-time
Mellin slice, with 32/H for reciprocal quadrature observations and
1/H for the polynomial transport. -/
theorem original_slice_bound_at_phase (f g : PTm 2) (P V A L N S K T H Hpow prime k p q x y z w R B C D M E r : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hV : Γ ⊢[PRAAx] le one V) (hA : Γ ⊢[PRAAx] le one A)
    (hN : Γ ⊢[PRAAx] le one N) (hS : Γ ⊢[PRAAx] le one S)
    (hK : Γ ⊢[PRAAx] le one K) (hT : Γ ⊢[PRAAx] le one T) (hH : Γ ⊢[PRAAx] le one H)
    (hB : Γ ⊢[PRAAx] le one B) (hD : Γ ⊢[PRAAx] le one D)
    (powerLate : Γ ⊢[PRAAx] le (two*H) Hpow)
    (phase : Γ ⊢[PRAAx] halfReal w B ⋎ GaussianEulerLowerPowerCoefficients.source w R B two)
    (below : Γ ⊢[PRAAx] le ((A+L)*T) V) (conductor : Γ ⊢[PRAAx] le P (T*T))
    (ceiling : Γ ⊢[PRAAx] le V (num 16*(P*A)))
    (hk : Γ ⊢[PRAAx] le k one) (lowCoefficients : Γ ⊢[PRAAx] unitAmplitudes f N x)
    (highCoefficients : Γ ⊢[PRAAx] unitAmplitudes g S y)
    (meshPaid : Γ ⊢[PRAAx] le (mesh S (normClock T H) z*((num 16*num 16)*P)) V)
    (clockQ : Γ ⊢[PRAAx] le (precision S (normClock T H)) q)
    (poisson : Γ ⊢[PRAAx] poissonRows f g P V A L N S prime k p q x y z T H)
    (detector : Γ ⊢[PRAAx] rationalLE
      (add (refinedGrid g S prime K T (refinement P V A L) k q y z H) (fraction (num 32) H)) (fraction C D))
    (disk : Γ ⊢[PRAAx] bounded (coefficient w B) M one) (logs : Γ ⊢[PRAAx] sliceLogs A L V E)
    (late : Γ ⊢[PRAAx] le r (powerPrecision V Hpow)) (Taylor : Γ ⊢[PRAAx] le (num 5*thetaRadius V*H) (unit r)) :
    Γ ⊢[PRAAx] bounded (evaluate (originPolynomialSlice f A L N prime V k p x z M E r) (centered w B))
      (C*H+num 33*D) (H*D) := by
  have original := original_compact_bound_at_phase f g P V A L N S K T H Hpow prime k p q x y z w R B C D
    hP hV hA hN hS hK hT hH hB hD powerLate phase below conductor ceiling hk lowCoefficients highCoefficients
    meshPaid clockQ poisson detector
  have short : Γ ⊢[PRAAx] le L V :=
    le_trans (by ipra_le! with [hT]) below
  have far := original_slice_polynomial_distance f A L N prime V k p x z Hpow w B M E r
    hN hV hB hk lowCoefficients disk logs late short
  have pay := le_congr (.eqRefl _) (one_mul _).eqSymm Taylor
  have near := distance_radius_mono _ _ _ _ _ _ (unit_positive r) hH pay far
  have hHD := positive_product H D hH hD
  have upper := GaussianReconstructionRoots.norm_from_distance _ _ one H (C*H+num 32*D) (H*D) hH hHD
    (distance_symmetric _ _ one H hH near) original
  exact bounded_radius_mono _ _ _ _ _ (positive_product H (H*D) hH hHD) hHD
    (le_congr (by ipra_ring) (.eqRefl _) (le_refl ((C*H+num 33*D)*(H*(H*D))))) upper

/-- The stored compact slice bound on the critical line. -/
theorem original_slice_bound (f g : PTm 2) (P V A L N S K T H Hpow prime k p q x y z w B C D M E r : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hV : Γ ⊢[PRAAx] le one V) (hA : Γ ⊢[PRAAx] le one A)
    (hN : Γ ⊢[PRAAx] le one N) (hS : Γ ⊢[PRAAx] le one S)
    (hK : Γ ⊢[PRAAx] le one K) (hT : Γ ⊢[PRAAx] le one T) (hH : Γ ⊢[PRAAx] le one H)
    (hB : Γ ⊢[PRAAx] le one B) (hD : Γ ⊢[PRAAx] le one D)
    (powerLate : Γ ⊢[PRAAx] le (two*H) Hpow) (half : Γ ⊢[PRAAx] halfReal w B)
    (below : Γ ⊢[PRAAx] le ((A+L)*T) V) (conductor : Γ ⊢[PRAAx] le P (T*T))
    (ceiling : Γ ⊢[PRAAx] le V (num 16*(P*A)))
    (hk : Γ ⊢[PRAAx] le k one) (lowCoefficients : Γ ⊢[PRAAx] unitAmplitudes f N x)
    (highCoefficients : Γ ⊢[PRAAx] unitAmplitudes g S y)
    (meshPaid : Γ ⊢[PRAAx] le (mesh S (normClock T H) z*((num 16*num 16)*P)) V)
    (clockQ : Γ ⊢[PRAAx] le (precision S (normClock T H)) q)
    (poisson : Γ ⊢[PRAAx] poissonRows f g P V A L N S prime k p q x y z T H)
    (detector : Γ ⊢[PRAAx] rationalLE
      (add (refinedGrid g S prime K T (refinement P V A L) k q y z H) (fraction (num 32) H)) (fraction C D))
    (disk : Γ ⊢[PRAAx] bounded (coefficient w B) M one) (logs : Γ ⊢[PRAAx] sliceLogs A L V E)
    (late : Γ ⊢[PRAAx] le r (powerPrecision V Hpow)) (Taylor : Γ ⊢[PRAAx] le (num 5*thetaRadius V*H) (unit r)) :
    Γ ⊢[PRAAx] bounded (evaluate (originPolynomialSlice f A L N prime V k p x z M E r) (centered w B))
      (C*H+num 33*D) (H*D) :=
  original_slice_bound_at_phase f g P V A L N S K T H Hpow prime k p q x y z w zero B C D M E r
    hP hV hA hN hS hK hT hH hB hD powerLate (.orI₁ half) below conductor ceiling hk lowCoefficients
    highCoefficients meshPaid clockQ poisson detector disk logs late Taylor

#print axioms original_slice_bound_at_phase
#print axioms original_slice_bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaReciprocalOriginalSliceBound
