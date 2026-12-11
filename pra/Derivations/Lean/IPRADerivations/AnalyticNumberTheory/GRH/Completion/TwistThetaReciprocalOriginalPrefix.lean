import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaReciprocalHighTailFold
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaReciprocalOriginalFold
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaReciprocalOriginalSplit

/-! A uniform bound for the original stored low-time Mellin prefix.
The reflected high-time head and compact detector portion use the
same coefficient rows and one paid polynomial transport. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaReciprocalOriginalPrefix

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (bounded_radius_mono unit unit_positive)
open GaussianEuclideanDistanceName (fraction)
open GaussianEulerIntegrandName (coefficient)
open GaussianRationalDistanceOrder (distance_radius_mono distance_symmetric)
open GaussianRationalFiniteSum (sum)
open GaussianRationalHorner (evaluate positive_product)
open GaussianRationalMetric (bounded)
open GaussianRationalReciprocal (bound_congr bounded_sum)
open RationalArgmin (rationalLE)
open RationalArithmetic (add)
open TwistThetaAmplitudes (unitAmplitudes)
open TwistThetaCommonMellinPolynomialGrid (originPolynomial)
open TwistThetaLeftMellinFineCells (powerPrecision thetaRadius)
open TwistThetaMellinAffinePower (centered)
open TwistThetaPanelSchedule (mesh precision)
open TwistThetaReciprocalDetectorClock (normClock)
open TwistThetaReciprocalDetectorRange (refinement)
open TwistThetaReciprocalHighTailFold (high_tail_fold_bound)
open TwistThetaReciprocalOriginalFold (original_compact_bound_at_phase)
open TwistThetaReciprocalOriginalMajorants (poissonRows)
open TwistThetaReciprocalOriginalPolynomial (original_slice_polynomial_distance sliceLogs)
open TwistThetaReciprocalOriginalRows (originalBody originalData)
open TwistThetaReciprocalOriginalSplit (original_split zero_slice_evaluation)
open TwistThetaRefinedGridQuadrature (refinedGrid)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem prefix_transport (f : PTm 2) (L N prime V k p x z Hpow w B M E r H C D : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hV : Γ ⊢[PRAAx] le one V) (hB : Γ ⊢[PRAAx] le one B)
    (hH : Γ ⊢[PRAAx] le one H) (hD : Γ ⊢[PRAAx] le one D) (hk : Γ ⊢[PRAAx] le k one)
    (coef : Γ ⊢[PRAAx] unitAmplitudes f N x) (disk : Γ ⊢[PRAAx] bounded (coefficient w B) M one)
    (logs : Γ ⊢[PRAAx] sliceLogs zero L V E) (short : Γ ⊢[PRAAx] le L V)
    (late : Γ ⊢[PRAAx] le r (powerPrecision V Hpow)) (Taylor : Γ ⊢[PRAAx] le (num 5*thetaRadius V*H) (unit r))
    (native : Γ ⊢[PRAAx] bounded (sum (originalBody f) L (originalData N prime zero V k p x z Hpow V w B)) C D) :
    Γ ⊢[PRAAx] bounded (evaluate (originPolynomial f L N prime V k p x z M E r) (centered w B)) (D+C*H) (H*D) := by
  have far := original_slice_polynomial_distance f zero L N prime V k p x z Hpow w B M E r
    hN hV hB hk coef disk logs late short
  have pay := le_congr (.eqRefl _) (one_mul _).eqSymm Taylor
  have close := distance_radius_mono _ _ _ _ _ _ (unit_positive r) hH pay far
  have lift := GaussianReconstructionRoots.norm_from_distance _ _ one H C D hH hD
    (distance_symmetric _ _ one H hH close) native
  exact bound_congr (zero_slice_evaluation f L N prime V k p x z M E r (centered w B))
    (congrAdd (one_mul D) (.eqRefl _)) (.eqRefl _) lift

/-- At an exact reciprocal-time seam, the full low-time stored prefix
is bounded by the original compact detector cap, the high-time head
allowance, and the observation error of the same polynomial. -/
theorem original_prefix_bound (f g : PTm 2) (P V A L N S K T H Hpow prime k p q x y z w R B C D M E r : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hV : Γ ⊢[PRAAx] le one V) (hA : Γ ⊢[PRAAx] le one A)
    (hN : Γ ⊢[PRAAx] le one N) (hS : Γ ⊢[PRAAx] le one S)
    (hK : Γ ⊢[PRAAx] le one K) (hT : Γ ⊢[PRAAx] le one T) (hH : Γ ⊢[PRAAx] le one H)
    (hB : Γ ⊢[PRAAx] le one B) (hD : Γ ⊢[PRAAx] le one D)
    (powerLate : Γ ⊢[PRAAx] le (two*H) Hpow)
    (phase : Γ ⊢[PRAAx] GaussianEulerLowerPowerCoefficients.source w R B two)
    (below : Γ ⊢[PRAAx] le ((A+L)*T) V) (conductor : Γ ⊢[PRAAx] le P (T*T))
    (seam : Γ ⊢[PRAAx] num 16*(P*A) ≐ V)
    (hk : Γ ⊢[PRAAx] le k one) (lowCoefficients : Γ ⊢[PRAAx] unitAmplitudes f N x)
    (highCoefficients : Γ ⊢[PRAAx] unitAmplitudes g S y)
    (meshPaid : Γ ⊢[PRAAx] le (mesh S (normClock T H) z*((num 16*num 16)*P)) V)
    (clockQ : Γ ⊢[PRAAx] le (precision S (normClock T H)) q)
    (headPoisson : Γ ⊢[PRAAx] poissonRows f g P V zero A N S prime k p q x y z V two)
    (compactPoisson : Γ ⊢[PRAAx] poissonRows f g P V A L N S prime k p q x y z T H)
    (detector : Γ ⊢[PRAAx] rationalLE
      (add (refinedGrid g S prime K T (refinement P V A L) k q y z H) (fraction (num 32) H)) (fraction C D))
    (disk : Γ ⊢[PRAAx] bounded (coefficient w B) M one) (logs : Γ ⊢[PRAAx] sliceLogs zero (A+L) V E)
    (late : Γ ⊢[PRAAx] le r (powerPrecision V Hpow)) (Taylor : Γ ⊢[PRAAx] le (num 5*thetaRadius V*H) (unit r)) :
    Γ ⊢[PRAAx] bounded (evaluate (originPolynomial f (A+L) N prime V k p x z M E r) (centered w B))
      ((C*H+num 33*D)*num 16+H*D) (num 16*(H*D)) := by
  have first := le_congr (.eqRefl _) seam (le_refl (num 16*(P*A)))
  have second := le_congr seam (.eqRefl _) (le_refl (num 16*(P*A)))
  have clock : Γ ⊢[PRAAx] le two Hpow := le_trans (by ipra_le! with [hH]) powerLate
  have headBound := high_tail_fold_bound f g P V A N S prime k p q x y z Hpow w R B hP hV hN hS
    first clock phase hk lowCoefficients highCoefficients headPoisson
  have compact := original_compact_bound_at_phase f g P V A L N S K T H Hpow prime k p q x y z w R B C D
    hP hV hA hN hS hK hT hH hB hD powerLate (.orI₂ phase) below conductor second hk lowCoefficients highCoefficients
    meshPaid clockQ compactPoisson detector
  have hHD := positive_product H D hH hD
  have h16 : Γ ⊢[PRAAx] le one (num 16) := by ipra_pos
  have together := bounded_sum _ _ one (num 16) (C*H+num 32*D) (H*D) h16 hHD headBound compact
  have native := bound_congr (original_split f A L N prime V k p x z Hpow V w B).eqSymm (.eqRefl _) (.eqRefl _) together
  have short : Γ ⊢[PRAAx] le (A+L) V := le_trans (by ipra_le! with [hT]) below
  have hF := positive_product (num 16) (H*D) h16 hHD
  have observed := prefix_transport f (A+L) N prime V k p x z Hpow w B M E r H _ (num 16*(H*D))
    hN hV hB hH hF hk lowCoefficients disk logs short late Taylor native
  refine bounded_radius_mono _ _ _ _ _ (positive_product _ _ hH hF) hF ?_ observed
  exact le_congr (by ipra_ring) (.eqRefl _) (le_refl (((C*H+num 33*D)*num 16+H*D)*(H*(num 16*(H*D)))))

/-- When the entire original prefix reflects past time sixteen, only
the high-time allowance and one polynomial observation unit are due. -/
theorem all_high_prefix_bound (f g : PTm 2) (P V A N S prime k p q x y z Hpow w R B H M E r : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hV : Γ ⊢[PRAAx] le one V)
    (hN : Γ ⊢[PRAAx] le one N) (hS : Γ ⊢[PRAAx] le one S)
    (hB : Γ ⊢[PRAAx] le one B) (hH : Γ ⊢[PRAAx] le one H)
    (head : Γ ⊢[PRAAx] le (num 16*(P*A)) V) (short : Γ ⊢[PRAAx] le A V)
    (clock : Γ ⊢[PRAAx] le two Hpow)
    (phase : Γ ⊢[PRAAx] GaussianEulerLowerPowerCoefficients.source w R B two)
    (hk : Γ ⊢[PRAAx] le k one) (lowCoefficients : Γ ⊢[PRAAx] unitAmplitudes f N x)
    (highCoefficients : Γ ⊢[PRAAx] unitAmplitudes g S y)
    (poisson : Γ ⊢[PRAAx] poissonRows f g P V zero A N S prime k p q x y z V two)
    (disk : Γ ⊢[PRAAx] bounded (coefficient w B) M one) (logs : Γ ⊢[PRAAx] sliceLogs zero A V E)
    (late : Γ ⊢[PRAAx] le r (powerPrecision V Hpow)) (Taylor : Γ ⊢[PRAAx] le (num 5*thetaRadius V*H) (unit r)) :
    Γ ⊢[PRAAx] bounded (evaluate (originPolynomial f A N prime V k p x z M E r) (centered w B))
      (num 16+H) (H*num 16) := by
  have native := high_tail_fold_bound f g P V A N S prime k p q x y z Hpow w R B hP hV hN hS head clock
    phase hk lowCoefficients highCoefficients poisson
  exact bound_congr (.eqRefl _) (congrAdd (.eqRefl _) (one_mul H)) (.eqRefl _)
    (prefix_transport f A N prime V k p x z Hpow w B M E r H one (num 16) hN hV hB hH (by ipra_pos)
      hk lowCoefficients disk logs short late Taylor native)

#print axioms original_prefix_bound
#print axioms all_high_prefix_bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaReciprocalOriginalPrefix
