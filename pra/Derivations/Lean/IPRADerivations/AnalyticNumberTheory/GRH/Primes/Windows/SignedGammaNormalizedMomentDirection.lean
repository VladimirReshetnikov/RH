import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.CenteredGeometricPrimeNormalizedMoment
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.SignedGammaMomentDirection

/-! Recover the original moment directions from a normalized chart.
The divided physical step has size 1/S, so cancel its S-scaled power
before clearing the shared normalization of the two moment columns. -/

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SignedGammaNormalizedMomentDirection

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open CenteredGeometricPrimeModelGuard (scaledDenominator scaledNormalizer scaled_denominator_positive)
open CenteredGeometricPrimeMoment (Data positiveMoment negativeMoment)
open CenteredGeometricPrimeNormalizedMoment (original_moment_against_normalized_chart_total_weight)
open CenteredGeometricPrimeSource (sourcePos sourceNeg)
open ComplexLogarithmRemainder (normSq normSq_mul)
open GaussianBarnesCanonicalFactorApartness (power_lower)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded radius_congr radius_multiply radius_numerator_norm
  radiusNumerator radius_power radius_represents)
open GaussianEulerIncompleteFactorialDenominator (radius_rescale)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric)
open GaussianRationalHorner (positive_product qmul qmul_represents)
open GaussianRationalL1 (rawDen rawGaussian raw_den_positive raw_represents)
open GaussianRationalLowerBounds (cancel_bounded_product lower lower_congr lower_from_representation lower_to_cleared)
open GaussianRationalMetric (bounded distanceBounded qsub qsub_canonical)
open GaussianRationalNaturalScale (natScale)
open GaussianRationalPowerAlgebra (qmul_commutative power_product)
open GaussianRationalQuotientPerturbation (quotient)
open GaussianRationalReciprocal (bound_congr power qone)
open GaussianRationalRoundedPower (distance_mul_left_one multiplication_difference)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianReciprocalHorner (qmul_associative)
open PrimeRemainderHarmonicEntryReadback (mesh)
open PrimeRemainderZerothPoleComparison (radius_reciprocal)
open SignedGammaComputedMesh (harmonicClock meshPairAt namedNodes precision)
open SignedGammaGeometricTotalAmplitude (totalAmplitude)
open SignedGammaLiteralBaseRows (meshRate physicalBody)
open SignedGammaMomentDirection (integer_direction)
open SignedGammaNormalizedErrorPayment (kernelCost)
open SignedGammaNormalizedPhysicalRows (normalizedChartRows)
open SignedGammaSharpPhysicalStep (fineFloor independent_step)
open SignedGammaWindowSelection.Grid (scalarAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem stretch_lower (v R C : PTm n) (hR : Γ ⊢[PRAAx] le one R) (hC : Γ ⊢[PRAAx] le one C)
    (hv : Γ ⊢[PRAAx] lower v one (C*R)) :
    Γ ⊢[PRAAx] lower (qmul (radiusPoint R one) v) one C := by
  let a := rawGaussian v
  let B := rawDen v
  let r := radiusNumerator R
  have hB : Γ ⊢[PRAAx] le one B := raw_den_positive v
  have q := qmul_represents (radiusPoint R one) v r a one B (le_refl one) hB
    (radius_represents R one (le_refl one)) (raw_represents v)
  have raw := lower_to_cleared v a B one (C*R) hB (positive_product _ _ hC hR) (raw_represents v) hv
  have norm : Γ ⊢[PRAAx] normSq (ComplexLogarithmRemainder.mul r a) ≐ (R*R)*normSq a :=
    (normSq_mul r a).eqTrans (congrMul (radius_numerator_norm R) (.eqRefl _))
  exact lower_from_representation _ _ _ _ _ (positive_product _ _ (le_refl one) hB) hC q
    (le_congr (by ipra_ring) ((congrMul (.eqRefl _) norm).eqTrans (by ipra_ring)).eqSymm raw)

/-- The actual divided step has a coarse-scaled lower bound of 1/4,
independent of either mesh denominator. -/
theorem coarse_divided_step_lower (u S Q : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hQ : Γ ⊢[PRAAx] le one Q)
    (hgap : Γ ⊢[PRAAx] lower (qsub u qone) one ((two*two)*(S*Q))) :
    Γ ⊢[PRAAx] lower (qmul (radiusPoint S one) (quotient (qsub u qone) (radiusPoint one Q))) one (two*two) := by
  let t := qsub u qone
  let B := S*Q
  let q := radiusPoint Q one
  let s := radiusPoint S one
  have h2 : Γ ⊢[PRAAx] le one (two : PTm n) := Common.one_le_succ one
  have h4 := positive_product _ _ h2 h2
  have factor : Γ ⊢[PRAAx] qmul s (quotient t (radiusPoint one Q)) ≐ qmul (radiusPoint B one) t := by
    have recover : Γ ⊢[PRAAx] quotient t (radiusPoint one Q) ≐ qmul t q :=
      qmul_congr (.eqRefl _) (radius_reciprocal one Q (le_refl one) hQ)
    have prod : Γ ⊢[PRAAx] qmul s q ≐ radiusPoint B one :=
      (radius_multiply S one Q one (le_refl one) (le_refl one)).eqTrans (radius_congr (.eqRefl _) (one_mul one))
    exact (qmul_congr (.eqRefl s) (recover.eqTrans (qmul_commutative t q))).eqTrans
      ((qmul_associative s q t).eqSymm.eqTrans (qmul_congr prod (.eqRefl t)))
  exact lower_congr factor.eqSymm (.eqRefl _) (.eqRefl _)
    (stretch_lower t B (two*two) (positive_product _ _ hS hQ) h4 hgap)

/-- Move the coarse power from the actual divided step into the shared
normalization of the original moment columns. -/
theorem normalized_difference_readback (p m U V S K r : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hV : Γ ⊢[PRAAx] le one V) :
    let D := V*pw S K
    Γ ⊢[PRAAx] qmul (qmul (radiusPoint U V) (power r K))
      (qsub (radiusPoint p one) (radiusPoint m one)) ≐
      qmul (power (qmul (radiusPoint S one) r) K)
        (qsub (radiusPoint (U*p) D) (radiusPoint (U*m) D)) := by
  intro D
  let W := pw S K
  let s := radiusPoint W one
  let v := radiusPoint U D
  let w := power r K
  let d := qsub (radiusPoint p one) (radiusPoint m one)
  have hW : Γ ⊢[PRAAx] le one W := pw_one_le hS K
  have hD : Γ ⊢[PRAAx] le one D := positive_product _ _ hV hW
  have pow : Γ ⊢[PRAAx] power (qmul (radiusPoint S one) r) K ≐ qmul s w :=
    (power_product (radiusPoint S one) r K).eqTrans (qmul_congr
      ((radius_power S one K (le_refl one)).eqTrans (radius_congr (.eqRefl _) (pw_base_one K))) (.eqRefl _))
  have mass : Γ ⊢[PRAAx] qmul s v ≐ radiusPoint U V :=
    (radius_multiply W one U D (le_refl one) hD).eqTrans
      ((radius_congr (mul_comm W U) (one_mul D)).eqTrans (radius_rescale U V W hV hW))
  have col (c : PTm n) : Γ ⊢[PRAAx] qmul v (radiusPoint c one) ≐ radiusPoint (U*c) D :=
    (radius_multiply U D c one hD (le_refl one)).eqTrans
      (radius_congr (.eqRefl _) (Common.mul_one_right D))
  have diff : Γ ⊢[PRAAx] qsub (radiusPoint (U*p) D) (radiusPoint (U*m) D) ≐ qmul v d :=
    (GaussianRationalSyntheticDivision.qsub_congr (col p).eqSymm (col m).eqSymm).eqTrans
      (multiplication_difference v (radiusPoint p one) (radiusPoint m one))
  have gathered : Γ ⊢[PRAAx] qmul (qmul s w) (qmul v d) ≐ qmul (qmul (radiusPoint U V) w) d :=
    (GaussianRationalPowerAlgebra.qmul_shuffle s w v d).eqTrans
      ((qmul_congr mass (.eqRefl _)).eqTrans (qmul_associative (radiusPoint U V) w d).eqSymm)
  exact ((qmul_congr pow diff).eqTrans gathered).eqSymm

private theorem integer_direction_at_scale (p m D E Q : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (hQ : Γ ⊢[PRAAx] le one Q)
    (h : Γ ⊢[PRAAx] distanceBounded (radiusPoint p D) (radiusPoint m D) E Q) :
    Γ ⊢[PRAAx] le (Q*p) (Q*m+D*E) := by
  have scaled := distance_mul_left_one hQ (radius_bounded D one (le_refl one)) h
  have col (c : PTm n) : Γ ⊢[PRAAx] qmul (radiusPoint D one) (radiusPoint c D) ≐ radiusPoint c one :=
    (radius_multiply D one c D (le_refl one) hD).eqTrans
      ((radius_congr (mul_comm D c) (.eqRefl _)).eqTrans (radius_rescale c one D (le_refl one) hD))
  exact integer_direction p m (D*E) Q hQ
    (distance_congr (col p) (col m) (.eqRefl _) (.eqRefl _) scaled)

/-- Both original natural moment inequalities follow after paying the
error and the coefficient norm against the exact common normalization. -/
theorem moment_directions_of_coarse_step (p m U V S K u Q c E C H B : PTm n)
    (hU : Γ ⊢[PRAAx] le one U) (hV : Γ ⊢[PRAAx] le one V)
    (hS : Γ ⊢[PRAAx] le one S) (hQ : Γ ⊢[PRAAx] le one Q) (hH : Γ ⊢[PRAAx] le one H)
    (hgap : Γ ⊢[PRAAx] lower (qsub u qone) one ((two*two)*(S*Q))) :
    let r := quotient (qsub u qone) (radiusPoint one Q)
    let R := pw (two*two) K
    let D := V*pw S K
    (Γ ⊢[PRAAx] distanceBounded
      (qmul (qmul (radiusPoint U V) (power r K)) (qsub (radiusPoint p one) (radiusPoint m one))) c E Q) →
    (Γ ⊢[PRAAx] bounded c C H) →
    (Γ ⊢[PRAAx] le (D*((E*H+C*Q)*R)) ((Q*H)*(U*B))) →
    (Γ ⊢[PRAAx] le p (m+B) ⋏ le m (p+B)) := by
  intro r R D near hValue paid
  let w := power (qmul (radiusPoint S one) r) K
  let pos := radiusPoint (U*p) D
  let neg := radiusPoint (U*m) D
  let A := (E*H+C*Q)*R
  let J := Q*H
  have hD : Γ ⊢[PRAAx] le one D := positive_product _ _ hV (pw_one_le hS K)
  have hJ : Γ ⊢[PRAAx] le one J := positive_product _ _ hQ hH
  have h2 : Γ ⊢[PRAAx] le one (two : PTm n) := Common.one_le_succ one
  have h4 := positive_product _ _ h2 h2
  have floor : Γ ⊢[PRAAx] lower w one R := power_lower _ (two*two) K h4
    (coarse_divided_step_lower u S Q hS hQ hgap)
  have close : Γ ⊢[PRAAx] distanceBounded (qmul w (qsub pos neg)) c E Q :=
    distance_congr (normalized_difference_readback p m U V S K r hS hV) (.eqRefl _) (.eqRefl _) (.eqRefl _) near
  have norm := GaussianReconstructionRoots.norm_from_distance _ _ E Q C H hQ hH close hValue
  have cancelled : Γ ⊢[PRAAx] distanceBounded pos neg A J :=
    cancel_bounded_product _ w (E*H+C*Q) J R (qsub_canonical _ _) hJ (pw_one_le h4 K) floor
      (bound_congr (qmul_commutative w (qsub pos neg)) (.eqRefl _) (.eqRefl _) norm)
  have dir (a b : PTm n)
      (h : Γ ⊢[PRAAx] distanceBounded (radiusPoint (U*a) D) (radiusPoint (U*b) D) A J) :
      Γ ⊢[PRAAx] le a (b+B) := by
    have raw := integer_direction_at_scale (U*a) (U*b) D A J hD hJ h
    have budget : Γ ⊢[PRAAx] le (D*A) (J*(U*B)) := paid
    have combined := le_trans raw (add_le_add_left (J*(U*b)) budget)
    exact Common.mul_cancel_le (positive_product _ _ hJ hU)
      (le_congr (by ipra_ring) (by ipra_ring) combined)
  exact .andI (dir p m cancelled) (dir m p (distance_symmetric pos neg A J hJ cancelled))

/-- Recover the exact original natural moment inequalities using the
normalized chart, an independent physical denominator, and a common
allowance for the chart error and the factorial-scaled coefficient. -/
theorem original_directions_of_normalized_chart (data : Data) (x Q l C T E M F H B : PTm n)
    (hS : Γ ⊢[PRAAx] le one (scalarAt data.grid.denominator x))
    (ha : Γ ⊢[PRAAx] le one (scalarAt data.grid.scale x))
    (hq : Γ ⊢[PRAAx] le one (scalarAt data.arithmetic.modulus x))
    (hK : Γ ⊢[PRAAx] le (num 3) (scalarAt data.grid.order x))
    (hQ : Γ ⊢[PRAAx] le one Q) (hH : Γ ⊢[PRAAx] le one H)
    (hCut : Γ ⊢[PRAAx] le (scalarAt data.horizon x) (scalarAt data.grid.denominator x*T))
    (hFine : Γ ⊢[PRAAx] le (fineFloor (scalarAt data.grid.scale x) T) Q)
    (hl : Γ ⊢[PRAAx] le (harmonicClock data.grid data.horizon (sourcePos data) (sourceNeg data) x Q) l)
    (hC : Γ ⊢[PRAAx] length C ≐ succ (scalarAt data.grid.order x)) :
    let S := scalarAt data.grid.denominator x
    let U := pw (scalarAt data.grid.scale x) (num 3)
    let V := scaledDenominator data x
    let A := two*U
    let K := scalarAt data.grid.order x
    let J := pw Q (succ K)
    let p := meshPairAt data.grid data.horizon (sourcePos data) (sourceNeg data) x Q l
    let y := namedNodes data.grid data.horizon (sourcePos data) (sourceNeg data) x Q
    let W := totalAmplitude data.grid data.horizon (sourcePos data) x+
      totalAmplitude data.grid data.horizon (sourceNeg data) x
    let error := M*pw A K*kernelCost T A K+pw two K*(one+E)
    (Γ ⊢[PRAAx] le (U*W) (M*V)) →
    (Γ ⊢[PRAAx] normalizedChartRows data.grid data.horizon (sourcePos data) (sourceNeg data)
      physicalBody p y (scaledNormalizer data x) C Q E J) →
    (Γ ⊢[PRAAx] bounded (natScale (fact K) (entry C zero)) F H) →
    (Γ ⊢[PRAAx] le ((V*pw S K)*((error*H+F*Q)*pw (two*two) K)) ((Q*H)*(U*B))) →
    (Γ ⊢[PRAAx] le (positiveMoment data x) (negativeMoment data x+B) ⋏
      le (negativeMoment data x) (positiveMoment data x+B)) := by
  intro S U V A K J p y W error mass chart value payment
  let a := scalarAt data.grid.scale x
  let N := scalarAt data.horizon x
  let lmax := RationalHarmonicInterval.horizon (succ S) S (mesh l)
  let j := precision data.grid data.horizon (sourcePos data) (sourceNeg data) x Q
  let u := meshRate S a Q (succ K) l lmax j
  have step := independent_step S a Q (succ K) l lmax j N T hS ha hQ (le_refl _) hCut hFine
  have readU : Γ ⊢[PRAAx] u ≐ sndT p := (snd_pair x u).eqSymm
  have gap : Γ ⊢[PRAAx] lower (qsub (sndT p) qone) one ((two*two)*(S*Q)) :=
    lower_congr (GaussianRationalSyntheticDivision.qsub_congr readU (.eqRefl qone))
      (.eqRefl _) (.eqRefl _) step.andE₂.andE₂.andE₁
  have near := original_moment_against_normalized_chart_total_weight data x Q l C T E M
    hS ha hq hK hQ hCut hFine hl hC mass chart
  exact moment_directions_of_coarse_step (positiveMoment data x) (negativeMoment data x)
    U V S K (sndT p) Q (natScale (fact K) (entry C zero)) error F H B
    (pw_one_le ha (num 3)) (scaled_denominator_positive data x ha hS hq) hS hQ hH gap near value payment

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SignedGammaNormalizedMomentDirection
