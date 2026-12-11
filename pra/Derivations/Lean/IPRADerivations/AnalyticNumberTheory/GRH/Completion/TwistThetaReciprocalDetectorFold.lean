import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaReciprocalDetectorAgreement
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaReciprocalDetectorRange
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaDetectorNormSegmentBound
import IPRADerivations.Analysis.Integration.Quadrature.ReciprocalSubstitution.GaussianRationalReciprocalFoldMajorant

/-! An entire compact reflected slice is covered by the original
detector fine fold on the computed reciprocal refinement. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaReciprocalDetectorFold

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (bounded_radius_mono)
open GaussianEuclideanDistanceName (fraction)
open GaussianPositiveRationalLogarithm renaming fraction → timeFraction
open GaussianRationalAxisMajorant (rows)
open GaussianRationalFiniteSum (sum)
open GaussianRationalFiniteSumReversal (reverseBody)
open GaussianRationalHorner (positive_product)
open GaussianRationalMetric (bounded)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalReciprocalFoldMajorant (scaledWeightedBody scaledWeightedData original_fold_bound)
open GaussianRationalReciprocalLattice (cut data)
open GaussianRationalReciprocalScaledPartition (scaledMesh)
open GaussianRationalSyntheticDivision (qmul_congr)
open RationalArgmin (rationalLE)
open RationalArithmetic (add)
open RationalGaussianRealPart (embedBody)
open TwistThetaAmplitudes (unitAmplitudes)
open TwistThetaDetectorGrid (panelCount)
open TwistThetaDetectorNormSegment (body packet)
open TwistThetaDetectorNormSegmentBound (bounded_segment)
open TwistThetaPanelSchedule (mesh precision)
open TwistThetaReciprocalDetectorAgreement (block_agreement)
open TwistThetaReciprocalDetectorClock (normClock)
open TwistThetaReciprocalDetectorRange (refinement offset detector_segment)
open TwistThetaReciprocalDetectorRows (tagBody tagData)
open TwistThetaRefinedGridQuadrature (refinedGrid)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Given row domination from the reflected theta comparison, the
original compact low-time fold inherits the scalar detector cap
and one additional 32/H observation allowance. -/
theorem compact_fold_bound (f original : PTm 2) (P V A N K T S H prime k p q x z y C D : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hV : Γ ⊢[PRAAx] le one V) (hA : Γ ⊢[PRAAx] le one A)
    (hK : Γ ⊢[PRAAx] le one K) (hT : Γ ⊢[PRAAx] le one T) (hS : Γ ⊢[PRAAx] le one S)
    (hH : Γ ⊢[PRAAx] le one H) (hD : Γ ⊢[PRAAx] le one D)
    (floor : Γ ⊢[PRAAx] le (P*(A+N)) (T*V)) (ceiling : Γ ⊢[PRAAx] le V (num 16*(P*A)))
    (hk : Γ ⊢[PRAAx] le k one) (coef : Γ ⊢[PRAAx] unitAmplitudes f S x)
    (meshPaid : Γ ⊢[PRAAx] le (mesh S (normClock T H) z*((num 16*num 16)*P)) V)
    (clockP : Γ ⊢[PRAAx] le (precision S (normClock T H)) p)
    (clockQ : Γ ⊢[PRAAx] le (precision S (normClock T H)) q)
    (paid : Γ ⊢[PRAAx] rationalLE
      (add (refinedGrid f S prime K T (refinement P V A N) k p x z H) (fraction (num 32) H)) (fraction C D))
    (major : Γ ⊢[PRAAx] rows (reverseBody original) (scaledWeightedBody (tagBody f)) N
      (GaussianRationalFiniteSumReversal.data N y) (scaledWeightedData P V A N (tagData P V A N S prime k q x z H))) :
    Γ ⊢[PRAAx] bounded (sum original N y) (C*H+num 32*D) (H*D) := by
  let J := T*K
  let R := refinement P V A N
  let M := scaledMesh P V A N J
  let L := ap2 cut N (data V A N J)
  let a := offset P V A N K T
  let Y := tagData P V A N S prime k q x z H
  let X := packet S prime K T R k p x z H a
  ipra_rcases (detector_segment P V A N K T hP hA hK hT floor ceiling) as ⟨hR, meshRead, startRead, interval⟩
  have hJ : Γ ⊢[PRAAx] le one J := positive_product T K hT hK
  have hM : Γ ⊢[PRAAx] le one M :=
    le_congr (.eqRefl one) meshRead.eqSymm (positive_product J R hJ hR)
  have block := block_agreement f P V A N K T R a S H prime k p q x z hP hV hA hK hS hT hH floor ceiling
    hk coef meshRead startRead meshPaid clockP clockQ
  have fine := bounded_segment f S prime K T R k p x z H a L C D hK hT hR hH hD interval paid
  have normalizer := GaussianCompactRiemannName.fraction_congr one one (J*R) M (.eqRefl one) meshRead.eqSymm
  have fineRead := bound_congr (qmul_congr normalizer (.eqRefl _)) (.eqRefl _) (.eqRefl _) fine
  have sumBound := original_fold_bound original (embedBody (body f)) (tagBody f) P V A N J y X Y two H C D
    hP hA hJ hH hD major block fineRead
  have count := mul_le_mul_left R (mul_le_mul_right K (Common.monus_le_self (Γ := Γ) (num 16*T) one))
  have observed : Γ ⊢[PRAAx] le L (num 16*M) :=
    le_trans (le_trans (by ipra_le!) interval)
      (le_congr (.eqRefl _) ((by dsimp only [J]; ipra_ring : Γ ⊢[PRAAx] R*(num 16*T*K) ≐ num 16*(J*R)).eqTrans
        (congrMul (.eqRefl _) meshRead.eqSymm)) count)
  have clear : Γ ⊢[PRAAx] le (((L*two)*D+C*(M*H))*(H*D)) ((C*H+num 32*D)*((M*H)*D)) := by
    have h := mul_le_mul_right (two*D*(H*D)) observed
    exact le_congr (by ipra_ring) (by ipra_ring) (add_le_add_right (C*(M*H)*(H*D)) h)
  exact bounded_radius_mono _ _ _ _ _ (by ipra_pos with [hM, hH, hD]) (positive_product H D hH hD) clear sumBound

#print axioms compact_fold_bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaReciprocalDetectorFold
