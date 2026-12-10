import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.CenteredGeometricPrimeNormalizedMoment
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.SignedGammaMomentDirection
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianFieldTactics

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
open ComplexLogarithmRemainder (normSq_mul)
open GaussianBarnesCanonicalFactorApartness (power_lower)
open GaussianDominantPairAlgebra (radiusNumerator radiusPoint radius_bounded radius_numerator_norm
  radius_power radius_represents)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric)
open GaussianRationalHorner (qmul qmul_represents)
open GaussianRationalL1 (rawDen rawGaussian raw_den_positive raw_represents)
open GaussianRationalLowerBounds (cancel_bounded_product lower lower_congr lower_from_representation lower_to_cleared)
open GaussianRationalMetric (bounded distanceBounded qsub qsub_canonical)
open GaussianRationalNaturalScale (natScale)
open GaussianRationalPowerAlgebra (qmul_commutative power_product)
open GaussianRationalQuotientPerturbation (quotient)
open GaussianRationalReciprocal (bound_congr power qone)
open GaussianRationalRoundedPower (distance_mul_left_one)
open PrimeRemainderHarmonicEntryReadback (mesh)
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
    Γ ⊢[PRAAx] lower (qmul (radiusPoint R one) v) one C :=
  have hB : Γ ⊢[PRAAx] le one (rawDen v) := raw_den_positive v
  lower_from_representation _ _ _ _ _ (by ipra_pos) hC
    (qmul_represents (radiusPoint R one) v (radiusNumerator R) (rawGaussian v) one (rawDen v)
      (le_refl one) hB (radius_represents R one (le_refl one)) (raw_represents v))
    (le_congr (by ipra_ring) ((congrMul (.eqRefl _)
      ((normSq_mul (radiusNumerator R) (rawGaussian v)).eqTrans
        (congrMul (radius_numerator_norm R) (.eqRefl _)))).eqTrans (by ipra_ring)).eqSymm
      (lower_to_cleared v (rawGaussian v) (rawDen v) one (C*R) hB (by ipra_pos) (raw_represents v) hv))

/-- The actual divided step has a coarse-scaled lower bound of 1/4,
independent of either mesh denominator. -/
theorem coarse_divided_step_lower (u S Q : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hQ : Γ ⊢[PRAAx] le one Q)
    (hgap : Γ ⊢[PRAAx] lower (qsub u qone) one ((two*two)*(S*Q))) :
    Γ ⊢[PRAAx] lower (qmul (radiusPoint S one) (quotient (qsub u qone) (radiusPoint one Q))) one (two*two) :=
  lower_congr (by ipra_gauss_eq : Γ ⊢[PRAAx] qmul (radiusPoint (S*Q) one) (qsub u qone) ≐
      qmul (radiusPoint S one) (quotient (qsub u qone) (radiusPoint one Q))) (.eqRefl _) (.eqRefl _)
    (stretch_lower (qsub u qone) (S*Q) (two*two) (by ipra_pos) (by ipra_metric_pos) hgap)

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
  have pow : Γ ⊢[PRAAx] power (qmul (radiusPoint S one) r) K ≐ qmul (radiusPoint (pw S K) one) (power r K) :=
    (power_product (radiusPoint S one) r K).eqTrans (GaussianRationalSyntheticDivision.qmul_congr
      ((radius_power S one K (le_refl one)).eqTrans (GaussianDominantPairAlgebra.radius_congr (.eqRefl _) (pw_base_one K))) (.eqRefl _))
  ipra_gauss_eq with [pow, pw_one_le hS K]

private theorem integer_direction_at_scale (p m D E Q : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (hQ : Γ ⊢[PRAAx] le one Q)
    (h : Γ ⊢[PRAAx] distanceBounded (radiusPoint p D) (radiusPoint m D) E Q) :
    Γ ⊢[PRAAx] le (Q*p) (Q*m+D*E) :=
  integer_direction p m (D*E) Q hQ (distance_congr
    (by ipra_gauss_eq) (by ipra_gauss_eq) (.eqRefl _) (.eqRefl _)
    (distance_mul_left_one hQ (radius_bounded D one (le_refl one)) h))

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
  let pos := radiusPoint (U*p) D; let neg := radiusPoint (U*m) D
  let A := (E*H+C*Q)*R; let J := Q*H
  have hD : Γ ⊢[PRAAx] le one D := by ipra_pos [hV, hS]
  have hJ : Γ ⊢[PRAAx] le one J := by ipra_pos
  have cancelled : Γ ⊢[PRAAx] distanceBounded pos neg A J :=
    cancel_bounded_product _ w (E*H+C*Q) J R (qsub_canonical _ _) hJ (by ipra_pos)
      (power_lower _ (two*two) K (by ipra_pos) (coarse_divided_step_lower u S Q hS hQ hgap))
      (bound_congr (qmul_commutative w (qsub pos neg)) (.eqRefl _) (.eqRefl _)
        (GaussianReconstructionRoots.norm_from_distance _ _ E Q C H hQ hH
          (distance_congr (normalized_difference_readback p m U V S K r hS hV) (.eqRefl _) (.eqRefl _) (.eqRefl _) near)
          hValue))
  have dir (a b : PTm n)
      (h : Γ ⊢[PRAAx] distanceBounded (radiusPoint (U*a) D) (radiusPoint (U*b) D) A J) :
      Γ ⊢[PRAAx] le a (b+B) :=
    Common.mul_cancel_le (by ipra_pos : Γ ⊢[PRAAx] le one (J*U))
      (le_congr (by ipra_ring) (by dsimp only [J]; ipra_ring)
        (le_trans (integer_direction_at_scale (U*a) (U*b) D A J hD hJ h) (add_le_add_left (J*(U*b)) paid)))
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
  let lmax := RationalHarmonicInterval.horizon (succ S) S (mesh l)
  let u := meshRate S a Q (succ K) l lmax (precision data.grid data.horizon (sourcePos data) (sourceNeg data) x Q)
  have step := independent_step S a Q (succ K) l lmax
    (precision data.grid data.horizon (sourcePos data) (sourceNeg data) x Q)
    (scalarAt data.horizon x) T hS ha hQ (le_refl _) hCut hFine
  exact moment_directions_of_coarse_step (positiveMoment data x) (negativeMoment data x)
    U V S K (sndT p) Q (natScale (fact K) (entry C zero)) error F H B
    (by ipra_pos) (scaled_denominator_positive data x ha hS hq) hS hQ hH
    (lower_congr (GaussianRationalSyntheticDivision.qsub_congr (snd_pair x u).eqSymm (.eqRefl qone))
      (.eqRefl _) (.eqRefl _) step.andE₂.andE₂.andE₁)
    (original_moment_against_normalized_chart_total_weight data x Q l C T E M
      hS ha hq hK hQ hCut hFine hl hC mass chart)
    value payment

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SignedGammaNormalizedMomentDirection
