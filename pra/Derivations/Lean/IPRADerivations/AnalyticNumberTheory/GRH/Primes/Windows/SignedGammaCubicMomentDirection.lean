import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.CenteredGeometricPrimeNormalizedMoment
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.SignedGammaMomentDirection

/-! Retain the cubic factor in the normalized divided step. The
inverse allowance is fixed after scaling the rate by S/a³, and
the original moment normalization retains a^(3K). -/

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SignedGammaCubicMomentDirection

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open CenteredGeometricPrimeModelGuard (scaledDenominator scaledNormalizer scaled_denominator_positive)
open CenteredGeometricPrimeMoment (Data harmonicSlope harmonic_slope_bounds positiveMoment negativeMoment)
open CenteredGeometricPrimeNormalizedMoment (original_moment_against_normalized_chart_total_weight)
open CenteredGeometricPrimeSource (sourcePos sourceNeg)
open GammaEulerMesh (factorial_positive)
open GaussianBarnesCanonicalFactorApartness (power_lower)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded radius_congr radius_multiply radius_numerator_norm
  radiusNumerator radius_power radius_represents)
open GaussianEulerIncompleteFactorialDenominator (radius_rescale)
open GaussianInverseBinomialRows (negative_product)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_symmetric)
open GaussianRationalHorner (positive_product qmul)
open GaussianRationalLowerBounds (lower lower_congr lower_from_representation product_lower)
open GaussianRationalMetric (bounded distanceBounded qnegative qsub)
open GaussianRationalNaturalScale (natScale)
open GaussianRationalPowerAlgebra (power_product qmul_commutative swap_last)
open GaussianRationalQuotientPerturbation (quotient)
open GaussianRationalReciprocal (power qone)
open GaussianRationalRelativeTwoTerm (norm_negative)
open GaussianRationalRoundedPower (distance_mul_left)
open GaussianRationalSyntheticDivision (qmul_congr qsub_congr)
open GaussianReciprocalHorner (qmul_associative)
open PrimeRemainderHarmonicEntryReadback (mesh)
open PrimeRemainderNamedMeshClock (clock)
open PrimeRemainderRationalRateGap (scaled_multiplier)
open PrimeRemainderZerothPoleComparison (radius_reciprocal)
open RightGridVertexMargin (lower_of_distance)
open SignedGammaComputedMesh (harmonicClock meshPairAt namedNodes precision)
open SignedGammaExponentialRateStep (multiplier multiplier_step)
open SignedGammaGeometricTotalAmplitude (totalAmplitude)
open SignedGammaLiteralBaseRows (meshRate physicalBody)
open SignedGammaLiteralNodeClock (powerClock)
open SignedGammaMomentDirection (moment_directions_of_scaled_comparison)
open SignedGammaNamedExponentialRate (cutoff cutoff_positive)
open SignedGammaNormalizedErrorPayment (kernelCost)
open SignedGammaNormalizedPhysicalRows (normalizedChartRows)
open SignedGammaSharpPhysicalStep (fineFloor)
open SignedGammaWindowSelection.Grid (scalarAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem scaled_step_value (u S Q A : PTm n) (hQ : Γ ⊢[PRAAx] le one Q)
    (hA : Γ ⊢[PRAAx] le one A) :
    Γ ⊢[PRAAx] qmul (radiusPoint S A) (quotient (qsub u qone) (radiusPoint one Q)) ≐
      qmul (radiusPoint (S*Q) A) (qsub u qone) := by
  let d := qsub u qone
  let p := radiusPoint S A
  let r := radiusPoint Q one
  have step : Γ ⊢[PRAAx] quotient d (radiusPoint one Q) ≐ qmul r d :=
    (qmul_congr (.eqRefl d) (radius_reciprocal one Q (le_refl one) hQ)).eqTrans (qmul_commutative d r)
  have product : Γ ⊢[PRAAx] qmul p r ≐ radiusPoint (S*Q) A :=
    (radius_multiply S A Q one hA (le_refl one)).eqTrans (radius_congr (.eqRefl _) (Common.mul_one_right A))
  exact (qmul_congr (.eqRefl p) step).eqTrans
    ((qmul_associative p r d).eqSymm.eqTrans (qmul_congr product (.eqRefl d)))

private theorem scaled_negative_slope_lower (Z D : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] le D (two*Z)) :
    Γ ⊢[PRAAx] lower (qnegative (radiusPoint Z D)) two (two*two) := by
  have h2 : Γ ⊢[PRAAx] le one (two : PTm n) := Common.one_le_succ one
  have h4 := positive_product _ _ h2 h2
  have z := mul_le_mul_left two h
  have square := Common.mul_le_mul z z
  have left : Γ ⊢[PRAAx] (two*D)*(two*D) ≐ two*two*(D*D) := by ipra_ring
  have right : Γ ⊢[PRAAx] (two*(two*Z))*(two*(two*Z)) ≐
      (two*two)*(two*two)*ComplexLogarithmRemainder.normSq (radiusNumerator Z) :=
    (by ipra_ring : Γ ⊢[PRAAx] (two*(two*Z))*(two*(two*Z)) ≐ ((two*two)*(two*two))*(Z*Z)).eqTrans
      (congrMul (.eqRefl _) (radius_numerator_norm Z).eqSymm)
  have norm := lower_from_representation _ _ _ _ _ hD h4 (radius_represents Z D hD)
    (le_congr left right square)
  exact RationalArgmin.rationalLE_congr (.eqRefl _) (norm_negative (radiusPoint Z D)).eqSymm norm

/-- The literal step multiplied by S/a³ has magnitude at least 1/4
at the already required independent fine floor. -/
theorem cubic_divided_step_lower (S a Q N l L j T : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (ha : Γ ⊢[PRAAx] le one a) (hQ : Γ ⊢[PRAAx] le one Q)
    (hL : Γ ⊢[PRAAx] le (RationalHarmonicInterval.horizon (succ S) S (mesh l)) L)
    (hf : Γ ⊢[PRAAx] le (fineFloor a T) Q) :
    let u := meshRate S a Q N l L j
    Γ ⊢[PRAAx] lower (qmul (radiusPoint S (pw a (num 3))) (quotient (qsub u qone) (radiusPoint one Q)))
      one (two*two) := by
  intro u
  let A := pw a (num 3)
  let E := num 3*A*A
  let Z := harmonicSlope a S (mesh l) L
  let F := fact L
  let B := S*Q
  let K := cutoff Z (clock S a Q N j+powerClock Z N j)
  let v := multiplier (S*Z) F B K
  let r := radiusPoint one A
  let t := quotient (qsub v qone) (radiusPoint one B)
  let w := qnegative (radiusPoint (S*Z) F)
  let ref := qnegative (radiusPoint (S*Z) (A*F))
  have hA : Γ ⊢[PRAAx] le one A := pw_one_le ha (num 3)
  have hF : Γ ⊢[PRAAx] le one F := factorial_positive L
  have hB : Γ ⊢[PRAAx] le one B := positive_product _ _ hS hQ
  have hAF := positive_product _ _ hA hF
  have h2 : Γ ⊢[PRAAx] le one (two : PTm n) := Common.one_le_succ one
  have h4 := positive_product _ _ h2 h2
  have meshPos := GammaEulerConstantName.mesh_positive (Γ := Γ) (GaussianHarmonicLogarithmName.clock l)
  have block := le_trans (mul_le_mul_left (mesh l) (le_add_right (succ S) S)) hL
  have slopes := harmonic_slope_bounds a S (mesh l) L meshPos block
  have hS2 : Γ ⊢[PRAAx] le (succ S) (S*two) :=
    le_congr (succ_eq_add_one S).eqSymm (by ipra_ring) (add_le_add_left S hS)
  have lowerSlope : Γ ⊢[PRAAx] le (A*F) (two*(S*Z)) :=
    le_trans slopes.andE₁ (le_congr (.eqRefl _) (by ipra_ring) (mul_le_mul_right Z hS2))
  have hQB : Γ ⊢[PRAAx] le Q B := le_congr (one_mul Q) (.eqRefl _) (mul_le_mul_right Q hS)
  have hFloor : Γ ⊢[PRAAx] le (E*(two*two)) Q := le_trans (le_add_right _ _) hf
  have h3 : Γ ⊢[PRAAx] le one (num 3 : PTm n) := Common.one_le_succ two
  have hBig := positive_product _ _ (positive_product _ _ h3 hA) h4
  have hSmall : Γ ⊢[PRAAx] le A B := le_trans
    (le_congr (Common.mul_one_right A) (by unfold E; ipra_ring) (mul_le_mul_left A hBig))
    (le_trans hFloor hQB)
  have rate : Γ ⊢[PRAAx] distanceBounded t w E B :=
    (multiplier_step (S*Z) F B A K hF hB slopes.andE₂ hSmall (cutoff_positive Z _)).andE₂.andE₂
  have readRef : Γ ⊢[PRAAx] qmul r w ≐ ref := by
    let y := radiusPoint (S*Z) F
    have bare : Γ ⊢[PRAAx] qmul y r ≐ radiusPoint (S*Z) (A*F) :=
      (radius_multiply (S*Z) F one A hF hA).eqTrans
        (radius_congr (Common.mul_one_right _) (mul_comm F A))
    have negative : Γ ⊢[PRAAx] qnegative (qmul y r) ≐ ref := by
      ipra_congr (qnegative (var 0) : PTm 1) with [bare] using [GaussianRationalMetric.subst_qnegative]
    exact (qmul_commutative r w).eqTrans ((negative_product y r).eqSymm.eqTrans negative)
  have close := distance_mul_left hA hB (radius_bounded one A hA) rate
  have pay : Γ ⊢[PRAAx] le ((one*E)*(two*two)) (one*(A*B)) :=
    le_congr (by ipra_ring) (by ipra_ring)
      (le_trans (le_trans hFloor hQB)
        (le_congr (one_mul B) (.eqRefl _) (mul_le_mul_right B hA)))
  have near : Γ ⊢[PRAAx] distanceBounded (qmul r t) ref one (two*two) :=
    distance_congr (.eqRefl _) readRef (.eqRefl _) (.eqRefl _)
      (distance_radius_mono _ _ _ _ _ _ (positive_product _ _ hA hB) h4 pay close)
  have low := lower_of_distance ref (qmul r t) (two*two) h4
    (scaled_negative_slope_lower (S*Z) (A*F) hAF lowerSlope)
    (distance_symmetric _ _ _ _ h4 near)
  have vRead : Γ ⊢[PRAAx] v ≐ u := scaled_multiplier Z F S Q K hF hS hQ
  have combine : Γ ⊢[PRAAx] qmul r (radiusPoint B one) ≐ radiusPoint B A :=
    (radius_multiply one A B one hA (le_refl one)).eqTrans
      (radius_congr (one_mul B) (Common.mul_one_right A))
  have rateRead : Γ ⊢[PRAAx] qmul r t ≐
      qmul (radiusPoint S A) (quotient (qsub u qone) (radiusPoint one Q)) :=
    (qmul_congr (.eqRefl r) ((qmul_congr (.eqRefl _) (radius_reciprocal one B (le_refl one) hB)).eqTrans
      (qmul_commutative _ _))).eqTrans
      ((qmul_associative r (radiusPoint B one) (qsub v qone)).eqSymm.eqTrans
        ((qmul_congr combine (qsub_congr vRead (.eqRefl qone))).eqTrans (scaled_step_value u S Q A hQ hA).eqSymm))
  exact lower_congr rateRead (.eqRefl _) (.eqRefl _) low

private theorem reciprocal_radius_lower (D : PTm n) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] lower (radiusPoint one D) one D := by
  apply lower_from_representation _ _ _ _ _ hD hD (radius_represents one D hD)
  exact le_congr (.eqRefl _) (congrMul (.eqRefl _) (radius_numerator_norm one).eqSymm)
    (le_congr (.eqRefl _) (by ipra_ring) (le_refl _))

/-- Clearing the coarse rate at S/a³ puts its cubic power on both
exact natural moment columns. -/
theorem cubic_weight_readback (p m U V S A K r : PTm n)
    (hV : Γ ⊢[PRAAx] le one V) (hS : Γ ⊢[PRAAx] le one S) (hA : Γ ⊢[PRAAx] le one A) :
    let D := V*pw S K
    let X := U*pw A K
    let w := qmul (power (qmul (radiusPoint S A) r) K) (radiusPoint one D)
    Γ ⊢[PRAAx] qmul (qmul (radiusPoint U V) (power r K))
      (qsub (radiusPoint p one) (radiusPoint m one)) ≐
      qmul w (qsub (radiusPoint (X*p) one) (radiusPoint (X*m) one)) := by
  intro D X w
  let t := power (qmul (radiusPoint S A) r) K
  let b := radiusPoint one D
  let f := radiusPoint X one
  let d := qsub (radiusPoint p one) (radiusPoint m one)
  let g := radiusPoint X D
  let s := radiusPoint (pw S K) (pw A K)
  let v := power r K
  have hSK := pw_one_le hS K
  have hAK := pw_one_le hA K
  have hD := positive_product _ _ hV hSK
  have column (i : PTm n) : Γ ⊢[PRAAx] qmul f (radiusPoint i one) ≐ radiusPoint (X*i) one :=
    (radius_multiply X one i one (le_refl one) (le_refl one)).eqTrans
      (radius_congr (.eqRefl _) (one_mul one))
  have diff : Γ ⊢[PRAAx] qsub (radiusPoint (X*p) one) (radiusPoint (X*m) one) ≐ qmul f d :=
    (qsub_congr (column p).eqSymm (column m).eqSymm).eqTrans
      (GaussianRationalRoundedPower.multiplication_difference f (radiusPoint p one) (radiusPoint m one))
  have coeff : Γ ⊢[PRAAx] qmul b f ≐ g :=
    (radius_multiply one D X one hD (le_refl one)).eqTrans
      (radius_congr (one_mul X) (Common.mul_one_right D))
  have split : Γ ⊢[PRAAx] t ≐ qmul s v :=
    (power_product (radiusPoint S A) r K).eqTrans (qmul_congr (radius_power S A K hA) (.eqRefl _))
  let P := pw S K*pw A K
  have mass : Γ ⊢[PRAAx] qmul s g ≐ radiusPoint U V :=
    (radius_multiply (pw S K) (pw A K) X D hAK hD).eqTrans
      ((radius_congr (by dsimp [P,X]; ipra_ring) (by dsimp [P,D]; ipra_ring)).eqTrans
        (radius_rescale U V P hV (positive_product _ _ hSK hAK)))
  have arrange : Γ ⊢[PRAAx] qmul w (qmul f d) ≐ qmul (qmul (radiusPoint U V) v) d := by
    have insert : Γ ⊢[PRAAx] qmul w (qmul f d) ≐ qmul (qmul t g) d :=
      (qmul_associative (qmul t b) f d).eqSymm.eqTrans
        (qmul_congr ((qmul_associative t b f).eqTrans (qmul_congr (.eqRefl t) coeff)) (.eqRefl d))
    have swap : Γ ⊢[PRAAx] qmul (qmul s v) g ≐ qmul (qmul s g) v :=
      swap_last s v g
    exact insert.eqTrans (qmul_congr ((qmul_congr split (.eqRefl g)).eqTrans
      (swap.eqTrans (qmul_congr mass (.eqRefl v)))) (.eqRefl d))
  exact ((qmul_congr (.eqRefl w) diff).eqTrans arrange).eqSymm

/-- Pay the original natural inequalities with the cubic power
retained in the numerator of the common normalization. -/
theorem moment_directions_of_cubic_step (p m U V S A K u Q c E C H B : PTm n)
    (hU : Γ ⊢[PRAAx] le one U) (hV : Γ ⊢[PRAAx] le one V) (hA : Γ ⊢[PRAAx] le one A)
    (hS : Γ ⊢[PRAAx] le one S) (hQ : Γ ⊢[PRAAx] le one Q) (hH : Γ ⊢[PRAAx] le one H) :
    let r := quotient (qsub u qone) (radiusPoint one Q)
    let R := pw (two*two) K
    let D := V*pw S K
    let X := U*pw A K
    (Γ ⊢[PRAAx] lower (qmul (radiusPoint S A) r) one (two*two)) →
    (Γ ⊢[PRAAx] distanceBounded
      (qmul (qmul (radiusPoint U V) (power r K)) (qsub (radiusPoint p one) (radiusPoint m one))) c E Q) →
    (Γ ⊢[PRAAx] bounded c C H) →
    (Γ ⊢[PRAAx] le (D*((E*H+C*Q)*R)) ((Q*H)*(X*B))) →
    (Γ ⊢[PRAAx] le p (m+B) ⋏ le m (p+B)) := by
  intro r R D X low near value payment
  let t := power (qmul (radiusPoint S A) r) K
  let w := qmul t (radiusPoint one D)
  have hD : Γ ⊢[PRAAx] le one D := positive_product _ _ hV (pw_one_le hS K)
  have hX : Γ ⊢[PRAAx] le one X := positive_product _ _ hU (pw_one_le hA K)
  have h2 : Γ ⊢[PRAAx] le one (two : PTm n) := Common.one_le_succ one
  have h4 := positive_product _ _ h2 h2
  have hR : Γ ⊢[PRAAx] le one R := pw_one_le h4 K
  have floor : Γ ⊢[PRAAx] lower t one R := power_lower _ (two*two) K h4 low
  have scaledFloor : Γ ⊢[PRAAx] lower w one (R*D) :=
    lower_congr (.eqRefl _) (one_mul one) (.eqRefl _)
      (product_lower t (radiusPoint one D) one R one D hR hD floor (reciprocal_radius_lower D hD))
  have close := distance_congr (cubic_weight_readback p m U V S A K r hV hS hA)
    (.eqRefl _) (.eqRefl _) (.eqRefl _) near
  have both := moment_directions_of_scaled_comparison (X*p) (X*m) w c E Q C H (R*D) (X*B)
    hQ hH (positive_product _ _ hR hD) scaledFloor close value
    (le_congr (by ipra_ring) (.eqRefl _) payment)
  exact .andI (Common.mul_cancel_le hX (le_congr (.eqRefl _) (mul_add X m B).eqSymm both.andE₁))
    (Common.mul_cancel_le hX (le_congr (.eqRefl _) (mul_add X p B).eqSymm both.andE₂))

/-- Recover the original moment inequalities at the cubic-strength
payment, with the original analytic chart and independent fine floor. -/
theorem original_directions_of_cubic_chart (data : Data) (x Q l C T E M F H B : PTm n)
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
    (Γ ⊢[PRAAx] le ((V*pw S K)*((error*H+F*Q)*pw (two*two) K)) ((Q*H)*((U*pw U K)*B))) →
    (Γ ⊢[PRAAx] le (positiveMoment data x) (negativeMoment data x+B) ⋏
      le (negativeMoment data x) (positiveMoment data x+B)) := by
  intro S U V A K J p y W error mass chart value payment
  let a := scalarAt data.grid.scale x
  let lmax := RationalHarmonicInterval.horizon (succ S) S (mesh l)
  let j := precision data.grid data.horizon (sourcePos data) (sourceNeg data) x Q
  let u := meshRate S a Q (succ K) l lmax j
  have step := cubic_divided_step_lower S a Q (succ K) l lmax j T hS ha hQ (le_refl _) hFine
  have readU : Γ ⊢[PRAAx] u ≐ sndT p := (snd_pair x u).eqSymm
  have stepRead : Γ ⊢[PRAAx] quotient (qsub u qone) (radiusPoint one Q) ≐
      quotient (qsub (sndT p) qone) (radiusPoint one Q) := qmul_congr (qsub_congr readU (.eqRefl _)) (.eqRefl _)
  have gap := lower_congr (qmul_congr (.eqRefl (radiusPoint S U)) stepRead) (.eqRefl _) (.eqRefl _) step
  have hU : Γ ⊢[PRAAx] le one U := pw_one_le ha (num 3)
  have near := original_moment_against_normalized_chart_total_weight data x Q l C T E M
    hS ha hq hK hQ hCut hFine hl hC mass chart
  exact moment_directions_of_cubic_step (positiveMoment data x) (negativeMoment data x)
    U V S U K (sndT p) Q (natScale (fact K) (entry C zero)) error F H B
    hU (scaled_denominator_positive data x ha hS hq) hU hS hQ hH gap near value payment

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SignedGammaCubicMomentDirection
