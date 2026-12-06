import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderWindowIntegerSmoothing

/-! Compare the original geometric rows with the ordinary finite
smoothed prime remainder at their literal integer cutoffs. -/

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderWindowRemainderDistance

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.Products (fact)
open CenteredGeometricPrimeMass (largePower)
open LeanProofs.IPRA.AnalyticNumberTheory.Harmonic (hB)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi totBody)
open CenteredGeometricPrimeModel (sourceDenominator)
open CenteredGeometricPrimeModelGuard (common_positive totient_positive)
open CenteredGeometricPrimeMoment (Data common hData harmonicSlope)
open CenteredGeometricPrimeSource (sourceNeg sourcePos source_neg_at source_pos_at)
open GammaEulerMesh (factorial_positive)
open GaussianCoefficientNameBounds (bounded_radius_mono)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded radius_congr radius_multiply)
open GaussianEulerIncompleteFactorialDenominator (radius_add_same radius_rescale)
open GaussianFastValueCut (distance_difference)
open GaussianNameArithmetic (sum_distance)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono)
open GaussianRationalHorner (ofGaussian_canonical positive_product qadd qmul)
open GaussianRationalMetric (distanceBounded qsub)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalPowerDifference (distance_refl_zero)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalSyntheticDivision (qadd_congr qadd_sub_cancel qsub_congr)
open GeometricPrimeCoefficientMass (coefficient_prefix_mass_bound)
open PrimeRemainderGeometricHinge (arithmeticCoefficient lastCutoff)
open PrimeRemainderHarmonicBound (logNum remainderDen remainderNeg remainderPos)
open PrimeRemainderWindowFloorLog (original_slope_against_integer_cutoff)
open PrimeRemainderWindowIntegerSmoothing
  (atCutoff at_cutoff_field at_cutoff_value integerSmoothed integer_smoothing_sum_bounds)
open PrimeRemainderWindowPointwiseGrowth (harmonic_log_at_row_power)
open PrimeRemainderWindowRowCutoff (rowCutoff rowExponent row_cutoff_bounds row_cutoff_power_budget)
open RationalHarmonicInterval (horizon)
open SignedGammaWindowSelection.Grid (scalarAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem radius_sub_of_le (A B D : PTm n)
    (hle : Γ ⊢[PRAAx] le B A) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] qsub (radiusPoint A D) (radiusPoint B D) ≐ radiusPoint (monus A B) D :=
  (qsub_congr (radius_congr (eq_add_of_le hle) (.eqRefl D)) (.eqRefl _)).eqTrans
    ((qsub_congr (radius_add_same B (monus A B) D hD).eqSymm (.eqRefl _)).eqTrans
      (qadd_sub_cancel _ _ (ofGaussian_canonical _ _ hD)))

/-- The rational prime observation has an explicit floor error on
the ordinary harmonic factorial, with all larger factors canceled. -/
theorem prime_floor_distance (data : Data) (i x : PTm n)
    (hS : Γ ⊢[PRAAx] le one (scalarAt data.grid.denominator x))
    (hi : Γ ⊢[PRAAx] le i (scalarAt data.horizon x))
    (hM : Γ ⊢[PRAAx] le one (scalarAt data.arithmetic.mesh x))
    (hL : Γ ⊢[PRAAx] le (scalarAt data.arithmetic.mesh x*rowCutoff data.grid i x)
      (scalarAt data.arithmetic.horizon x))
    (hCheb : Γ ⊢[PRAAx] le (scalarAt data.arithmetic.mesh x*
      pw two (two*(two*scalarAt (lastCutoff data.grid data.horizon) x))) (scalarAt data.arithmetic.horizon x)) :
    let N := rowCutoff data.grid i x
    let M := scalarAt data.arithmetic.mesh x
    let F := fact (scalarAt data.arithmetic.horizon x)
    Γ ⊢[PRAAx] distanceBounded
      (radiusPoint (inst2 (CenteredGeometricPrimeSource.primeBody data) i x) (common data x*F))
      (radiusPoint (integerSmoothed data i x) ((N*fact N)*F))
      (two*(logNum M F N+num 4*F)) (N*F) := by
  intro N M F
  let P := inst2 (CenteredGeometricPrimeSource.primeBody data) i x
  let S := integerSmoothed data i x
  let X := scalarAt (lastCutoff data.grid data.horizon) x
  let W := largePower data x
  let Q := ap2 (sumF (arithmeticCoefficient (hData data))) (succ N) x
  let L := common data x
  let R := N*fact N
  let H := two*(logNum M F N+num 4*F)
  let D := (L*F)*R
  let A := R*P
  let B := L*S
  let g := monus A B
  have hn := row_cutoff_bounds data.grid data.horizon i x hS hi
  have hCheb' : Γ ⊢[PRAAx] le (M*pw two (two*(two*N))) (scalarAt data.arithmetic.horizon x) :=
    le_trans (mul_le_mul_left M (pw_le_pw_exp (Common.one_le_succ one)
      (mul_le_mul_left two (mul_le_mul_left two hn.andE₂)))) hCheb
  have naturalMass : Γ ⊢[PRAAx] le Q (two*fact X*(logNum M F N+num 4*F)) :=
    coefficient_prefix_mass_bound (hData data) x N hn.andE₁ hn.andE₂ hM hL hCheb'
  have mass : Γ ⊢[PRAAx] le Q (fact X*H) :=
    le_congr (.eqRefl Q) (by unfold H; ipra_ring) naturalMass
  have bounds := integer_smoothing_sum_bounds data i x hS hi
  have hBA : Γ ⊢[PRAAx] le B A := bounds.andE₁
  have gap : Γ ⊢[PRAAx] le g (fact N*W*Q) := Order.monus_le_of_le_add bounds.andE₂
  have cleared : Γ ⊢[PRAAx] fact N*W*(fact X*H)*(N*F) ≐ H*D := by
    change Γ ⊢[PRAAx] fact N*W*(fact X*H)*(N*F) ≐ H*((fact X*W*F)*(N*fact N))
    ipra_ring
  have pay : Γ ⊢[PRAAx] le (g*(N*F)) (H*D) :=
    le_congr (.eqRefl _) cleared
      (mul_le_mul_right (N*F) (le_trans gap (mul_le_mul_left (fact N*W) mass)))
  have hL0 := common_positive (Γ := Γ) data x
  have hR := positive_product N (fact N) hn.andE₁ (factorial_positive _)
  have hF : Γ ⊢[PRAAx] le one F := factorial_positive _
  have hD : Γ ⊢[PRAAx] le one D := positive_product (L*F) R (positive_product L F hL0 hF) hR
  have raw : Γ ⊢[PRAAx] radiusPoint P (L*F) ≐ radiusPoint A D :=
    (radius_rescale P (L*F) R (positive_product L F hL0 hF) hR).eqSymm.eqTrans
      (radius_congr (mul_comm P R) (.eqRefl D))
  have ordinary : Γ ⊢[PRAAx] radiusPoint S (R*F) ≐ radiusPoint B D :=
    (radius_rescale S (R*F) L (positive_product R F hR hF) hL0).eqSymm.eqTrans
      (radius_congr (mul_comm S L) (by unfold D; ipra_ring))
  have value := (qsub_congr raw ordinary).eqTrans (radius_sub_of_le A B D hBA hD)
  exact bound_congr value.eqSymm (.eqRefl H) (.eqRefl _) (bounded_radius_mono _ g D H (N*F)
    hD (positive_product N F hn.andE₁ hF) pay (radius_bounded g D hD))

private theorem centered_components (P V R T F cp cn : PTm n)
    (hR : Γ ⊢[PRAAx] le one R) (hT : Γ ⊢[PRAAx] le one T) (hF : Γ ⊢[PRAAx] le one F) :
    let D := R*T*F
    Γ ⊢[PRAAx] qsub (radiusPoint (T*(P+R*cn)) D) (radiusPoint (R*(V+T*cp)) D) ≐
      qsub (qadd (radiusPoint P (R*F)) (radiusPoint cn F))
        (qadd (radiusPoint V (T*F)) (radiusPoint cp F)) := by
  intro D
  have hD : Γ ⊢[PRAAx] le one D := positive_product _ _ (positive_product R T hR hT) hF
  have prime : Γ ⊢[PRAAx] radiusPoint (T*P) D ≐ radiusPoint P (R*F) :=
    (radius_congr (mul_comm T P) (by unfold D; ipra_ring)).eqTrans
      (radius_rescale P (R*F) T (positive_product R F hR hF) hT)
  have charge : Γ ⊢[PRAAx] radiusPoint (R*V) D ≐ radiusPoint V (T*F) :=
    (radius_congr (mul_comm R V) (by unfold D; ipra_ring)).eqTrans
      (radius_rescale V (T*F) R (positive_product T F hT hF) hR)
  have center (c : PTm n) : Γ ⊢[PRAAx] radiusPoint (R*T*c) D ≐ radiusPoint c F :=
    (radius_congr (mul_comm (R*T) c) (mul_comm (R*T) F)).eqTrans
      (radius_rescale c F (R*T) hF (positive_product R T hR hT))
  have pos :=
    (radius_congr (by ipra_ring : Γ ⊢[PRAAx] T*(P+R*cn) ≐ T*P+R*T*cn) (.eqRefl D)).eqTrans
      ((radius_add_same (T*P) (R*T*cn) D hD).eqSymm.eqTrans (qadd_congr prime (center cn)))
  have neg :=
    (radius_congr (by ipra_ring : Γ ⊢[PRAAx] R*(V+T*cp) ≐ R*V+R*T*cp) (.eqRefl D)).eqTrans
      ((radius_add_same (R*V) (R*T*cp) D hD).eqSymm.eqTrans (qadd_congr charge (center cp)))
  exact qsub_congr pos neg

/-- The original signed geometric row on its full source denominator. -/
def geometricRemainder (data : Data) (i x : PTm n) : PTm n :=
  let D := sourceDenominator data x
  qsub (radiusPoint (inst2 (sourcePos data) i x) D) (radiusPoint (inst2 (sourceNeg data) i x) D)

/-- The ordinary signed remainder program evaluated at the matching
integer cutoff, with the original stored center and harmonic factorial. -/
def integerRemainder (data : Data) (i x : PTm n) : PTm n :=
  let d := atCutoff data.arithmetic
  let y := pairT (rowCutoff data.grid i x) x
  let D := remainderDen d y
  qsub (radiusPoint (remainderPos d y (scalarAt data.centerNeg x)) D)
    (radiusPoint (remainderNeg d y (scalarAt data.centerPos x)) D)

private theorem geometric_components (data : Data) (i x : PTm n)
    (hT : Γ ⊢[PRAAx] le one (phi (scalarAt data.arithmetic.modulus x))) :
    let F := fact (scalarAt data.arithmetic.horizon x)
    let T := phi (scalarAt data.arithmetic.modulus x)
    Γ ⊢[PRAAx] geometricRemainder data i x ≐
      qsub (qadd (radiusPoint (inst2 (CenteredGeometricPrimeSource.primeBody data) i x) (common data x*F))
        (radiusPoint (scalarAt data.centerNeg x) F))
        (qadd (radiusPoint (scalarAt data.logSlope x*i) (T*F)) (radiusPoint (scalarAt data.centerPos x) F)) := by
  intro F T
  let P := inst2 (CenteredGeometricPrimeSource.primeBody data) i x
  let R := common data x
  let V := scalarAt data.logSlope x*i
  let cp := scalarAt data.centerPos x
  let cn := scalarAt data.centerNeg x
  let D := sourceDenominator data x
  have p : Γ ⊢[PRAAx] inst2 (sourcePos data) i x ≐ T*(P+R*cn) :=
    (source_pos_at data i x).eqTrans (by change Γ ⊢[PRAAx] T*P+R*T*cn ≐ T*(P+R*cn); ipra_ring)
  have m : Γ ⊢[PRAAx] inst2 (sourceNeg data) i x ≐ R*(V+T*cp) := source_neg_at data i x
  exact (qsub_congr (radius_congr p (.eqRefl D)) (radius_congr m (.eqRefl D))).eqTrans
    (centered_components P V R T F cp cn (common_positive data x) hT (factorial_positive _))

private theorem integer_components (data : Data) (i x : PTm n)
    (hN : Γ ⊢[PRAAx] le one (rowCutoff data.grid i x))
    (hT : Γ ⊢[PRAAx] le one (phi (scalarAt data.arithmetic.modulus x))) :
    let N := rowCutoff data.grid i x
    let M := scalarAt data.arithmetic.mesh x
    let F := fact (scalarAt data.arithmetic.horizon x)
    let T := phi (scalarAt data.arithmetic.modulus x)
    Γ ⊢[PRAAx] integerRemainder data i x ≐
      qsub (qadd (radiusPoint (integerSmoothed data i x) ((N*fact N)*F)) (radiusPoint (scalarAt data.centerNeg x) F))
        (qadd (radiusPoint (logNum M F N) (T*F)) (radiusPoint (scalarAt data.centerPos x) F)) := by
  intro N M F T
  let d := atCutoff data.arithmetic
  let y := pairT N x
  let P := integerSmoothed data i x
  let V := logNum M F N
  let R := N*fact N
  let cp := scalarAt data.centerPos x
  let cn := scalarAt data.centerNeg x
  let D := R*T*F
  have Nread : Γ ⊢[PRAAx] scalarAt d.cutoff y ≐ N := at_cutoff_value data.arithmetic N x
  have Mread : Γ ⊢[PRAAx] scalarAt d.mesh y ≐ M := at_cutoff_field data.arithmetic.mesh N x
  have Fread : Γ ⊢[PRAAx] fact (scalarAt d.horizon y) ≐ F :=
    congrAp2 factF (at_cutoff_field data.arithmetic.horizon N x) (.eqRefl zero)
  have Rread := congrMul Nread (congrAp2 factF Nread (.eqRefl zero))
  have qread := at_cutoff_field (Γ := Γ) data.arithmetic.modulus N x
  have Tread : Γ ⊢[PRAAx] phi (scalarAt d.modulus y) ≐ T := congrAp2 (sumF totBody) qread qread
  have Vread : Γ ⊢[PRAAx] logNum (scalarAt d.mesh y) (fact (scalarAt d.horizon y)) (scalarAt d.cutoff y) ≐ V :=
    congrMonus (congrAp2 (sumF hB) (congrMul Mread Nread) Fread) (congrAp2 (sumF hB) Mread Fread)
  have dp : Γ ⊢[PRAAx] remainderDen d y ≐ D :=
    (congrMul (congrMul (congrMul Tread Nread) (congrAp2 factF Nread (.eqRefl zero))) Fread).eqTrans
      (by unfold D R; ipra_ring)
  have pos : Γ ⊢[PRAAx] remainderPos d y cn ≐ T*(P+R*cn) :=
    congrMul Tread (congrAdd (.eqRefl P) (congrMul Rread (.eqRefl cn)))
  have neg : Γ ⊢[PRAAx] remainderNeg d y cp ≐ R*(V+T*cp) :=
    congrMul Rread (congrAdd Vread (congrMul Tread (.eqRefl cp)))
  exact (qsub_congr (radius_congr pos dp) (radius_congr neg dp)).eqTrans
    (centered_components P V R T F cp cn (positive_product N (fact N) hN (factorial_positive _)) hT
      (factorial_positive _))

/-- At the literal integer cutoff the ordinary signed remainder agrees
with the original geometric row up to explicit floor and mesh errors. -/
theorem remainder_floor_distance (data : Data) (i x : PTm n)
    (hS : Γ ⊢[PRAAx] le one (scalarAt data.grid.denominator x))
    (hi : Γ ⊢[PRAAx] le i (scalarAt data.horizon x))
    (hq : Γ ⊢[PRAAx] le one (scalarAt data.arithmetic.modulus x))
    (hM : Γ ⊢[PRAAx] le one (scalarAt data.arithmetic.mesh x))
    (hSlope : Γ ⊢[PRAAx] le
      (horizon (succ (scalarAt data.grid.denominator x)) (scalarAt data.grid.denominator x)
        (scalarAt data.arithmetic.mesh x)) (scalarAt data.arithmetic.horizon x))
    (hLog : Γ ⊢[PRAAx] le (horizon (rowCutoff data.grid i x) one (scalarAt data.arithmetic.mesh x))
      (scalarAt data.arithmetic.horizon x))
    (hCheb : Γ ⊢[PRAAx] le (scalarAt data.arithmetic.mesh x*
      pw two (two*(two*scalarAt (lastCutoff data.grid data.horizon) x))) (scalarAt data.arithmetic.horizon x))
    (slope : Γ ⊢[PRAAx] scalarAt data.logSlope x ≐ harmonicSlope (scalarAt data.grid.scale x)
      (scalarAt data.grid.denominator x) (scalarAt data.arithmetic.mesh x) (scalarAt data.arithmetic.horizon x)) :
    let N := rowCutoff data.grid i x
    let M := scalarAt data.arithmetic.mesh x
    let r := rowExponent data.grid i x
    let e := pw (scalarAt data.grid.scale x) (num 3)*i
    Γ ⊢[PRAAx] distanceBounded (geometricRemainder data i x) (integerRemainder data i x)
      ((num 8*(r+one)+one)*M+(num 6+two*e)*N) (N*M) := by
  intro N M r e
  let J := scalarAt data.arithmetic.horizon x
  let F := fact J
  let T := phi (scalarAt data.arithmetic.modulus x)
  let D := N*M
  let C := num 8*(r+one)
  let E := M+(num 6+two*e)*N
  let H := two*(logNum M F N+num 4*F)
  let K := scalarAt data.logSlope x*i
  let V := logNum M F N
  let P := radiusPoint (inst2 (CenteredGeometricPrimeSource.primeBody data) i x) (common data x*F)
  let U := radiusPoint (integerSmoothed data i x) ((N*fact N)*F)
  let cp := radiusPoint (scalarAt data.centerPos x) F
  let cn := radiusPoint (scalarAt data.centerNeg x) F
  have hN := (row_cutoff_bounds data.grid data.horizon i x hS hi).andE₁
  have hR := (row_cutoff_power_budget data.grid i x hS).andE₁
  have hF : Γ ⊢[PRAAx] le one F := factorial_positive _
  have hD : Γ ⊢[PRAAx] le one D := positive_product _ _ hN hM
  have hT : Γ ⊢[PRAAx] le one T := totient_positive _ hq
  have hL : Γ ⊢[PRAAx] le (M*N) J := le_trans (mul_le_mul_left M (le_add_right N one)) hLog
  have capH : Γ ⊢[PRAAx] le H (C*F) :=
    le_congr (.eqRefl H) (by unfold C; ipra_ring)
      (mul_le_mul_left two (add_le_add_right (num 4*F) (harmonic_log_at_row_power M F N r hN hR)))
  have prime : Γ ⊢[PRAAx] distanceBounded P U C N :=
    distance_radius_mono P U H (N*F) C N (positive_product _ _ hN hF) hN
      (le_congr (.eqRefl _) (by ipra_ring) (mul_le_mul_right N capH))
      (prime_floor_distance data i x hS hi hM hL hCheb)
  let inv := radiusPoint one T
  have boundInv : Γ ⊢[PRAAx] GaussianRationalMetric.bounded inv one one :=
    bounded_radius_mono inv one T one one hT (le_refl one)
      (le_congr (Common.mul_one_right one).eqSymm (one_mul T).eqSymm hT) (radius_bounded one T hT)
  have scale (b : PTm n) : Γ ⊢[PRAAx] qmul inv (radiusPoint b F) ≐ radiusPoint b (T*F) :=
    (radius_multiply one T b F hT hF).eqTrans (radius_congr (one_mul b) (.eqRefl _))
  have log := original_slope_against_integer_cutoff data.grid data.horizon i x M J hS hi hM hSlope hLog
  have lread : Γ ⊢[PRAAx] i*harmonicSlope (scalarAt data.grid.scale x) (scalarAt data.grid.denominator x) M J ≐ K :=
    (mul_comm i _).eqTrans (congrMul slope.eqSymm (.eqRefl i))
  have charge : Γ ⊢[PRAAx] distanceBounded (radiusPoint K (T*F)) (radiusPoint V (T*F)) E D :=
    distance_congr ((scale _).eqTrans (radius_congr lread (.eqRefl _))) (scale V)
      (one_mul E) (.eqRefl D) (distance_mul_left_one hD boundInv log)
  have plus : Γ ⊢[PRAAx] distanceBounded (qadd P cn) (qadd U cn) C N :=
    distance_congr (.eqRefl _) (.eqRefl _) (add_zero C) (.eqRefl N)
      (sum_distance P U cn cn C zero N hN prime (distance_refl_zero cn N hN))
  have minus : Γ ⊢[PRAAx] distanceBounded (qadd (radiusPoint K (T*F)) cp)
      (qadd (radiusPoint V (T*F)) cp) E D :=
    distance_congr (.eqRefl _) (.eqRefl _) (add_zero E) (.eqRefl D)
      (sum_distance _ _ cp cp E zero D hD charge (distance_refl_zero cp D hD))
  have combined := distance_difference _ _ _ _ C N E D hN hD plus minus
  have cleared : Γ ⊢[PRAAx] ((C*D+E*N)*D) ≐ ((C+one)*M+(num 6+two*e)*N)*(N*D) := by
    unfold D E
    ipra_ring
  have paid := distance_radius_mono _ _ _ _ _ _ (positive_product _ _ hN hD) hD
    (le_congr (.eqRefl _) cleared (le_refl _)) combined
  exact distance_congr (geometric_components data i x hT).eqSymm (integer_components data i x hN hT).eqSymm
    (.eqRefl _) (.eqRefl _) paid

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderWindowRemainderDistance
