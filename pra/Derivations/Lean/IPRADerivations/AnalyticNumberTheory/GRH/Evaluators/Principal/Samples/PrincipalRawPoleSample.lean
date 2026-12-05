import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Principal.CountedDiskPrincipalRawReport
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.CharacterSamples.RawCharacterIntegralAnchor

/-! A positive lower bound at the physical point one for the actual
pole-corrected principal evaluator, including its rounded root weight. -/

set_option autoImplicit false
set_option maxHeartbeats 300000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRawPoleSample

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Order (phi_pos)
open ComplexLogarithmRemainder (normSq scale oneCode)
open ComplexQuarticVariation (weight weightedPhase)
open CountedDiskPrincipalMeshComparator (rawSample precision)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDominantPairAlgebra (radiusPoint radius_represents radius_numerator_norm)
open GaussianExponentialReference (unit_monotone)
open GaussianRationalHorner (qzero qadd qmul ofGaussian_represents ofGaussian_canonical
  positive_product qmul_canonical qadd_canonical canonical_unique represents_congr zero_represents)
open GaussianRationalLowerBounds (lower lower_congr lower_from_representation product_lower)
open GaussianRationalMetric (squaredTolerance comparison_of_cleared squared_tolerance_represents)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalSyntheticDivision (qone qzero_canonical qone_canonical qadd_congr qmul_congr
  qsub_congr qadd_sub_cancel qmul_zero_left)
open GaussianReciprocalHorner (qadd_commutative qadd_zero_right)
open GaussianRootSchedule (binaryLength binary_length_correct)
open PrincipalMeanFreePrefix (regularizingFactor)
open PrincipalTaylorCommonRowError (rawHead)
open PrincipalTaylorOuterRows (samplingClock)
open PrincipalTaylorPoleCorrection (mean boundaryValue)
open PrincipalTaylorPrescribedAgreement (workingPrecision)
open PrincipalTaylorPrescribedBudget (prescribedStage activeShell)
open PrincipalTaylorSharedObservation (rawCorrected)
open QuarticTaylorCoefficientProgram (anchor)
open RawCharacterIntegralAnchor (integral_root_weight weighted_phase_at_anchor)
open RawCharacterPrunedSampling (inputPrecision shortCutoff)
open RawCharacterWeightedPhaseAgreement (coordinate ordinate)
open RawExponentTableProgram (totientT)
open RetainedLocalEvaluatorAgreement (centeredQuery)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (IPRA.Q.mk Γ t)

/-- Weaken a certified squared-norm bound by a cleared rational comparison. -/
theorem lower_weaken (z a b c d : PTm n) (hb : Γ ⊢[PRAAx] le one b) (hd : Γ ⊢[PRAAx] le one d)
    (fit : Γ ⊢[PRAAx] le (a*d) (c*b)) (h : Γ ⊢[PRAAx] lower z c d) :
    Γ ⊢[PRAAx] lower z a b := by
  apply RationalArgmin.transitive (b := squaredTolerance c d) _ h
  exact comparison_of_cleared _ _ _ _ (b*b) (d*d) (positive_product _ _ hb hb)
    (positive_product _ _ hd hd) (squared_tolerance_represents a b hb) (squared_tolerance_represents c d hd)
    (le_congr (by ipra_ring) (by ipra_ring) (PhiLower.le_mul_mono fit fit))

private theorem lower_radius (a d : PTm n) (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] lower (radiusPoint a d) a d :=
  lower_from_representation _ _ _ _ _ hd hd (radius_represents a d hd)
    (le_congr (.eqRefl _)
      ((congrMul (.eqRefl _) (radius_numerator_norm a)).eqTrans (by ipra_ring)).eqSymm (le_refl (a*a*(d*d))))

private theorem coordinate_one : Γ ⊢[PRAAx] coordinate one one zero zero (one : PTm n) ≐ qone := by
  have imag : Γ ⊢[PRAAx] ordinate zero zero (one : PTm n) ≐ qzero := by
    have eq : Γ ⊢[PRAAx] GaussianRootAlgebra.equal (ComplexPhase.numerator zero zero) ComplexLogarithmRemainder.zeroCode := by
      apply GaussianRootAlgebra.equal_of_values
      · unfold ComplexPhase.numerator
        rw [ComplexLogarithmRemainder.eval_re_code,GaussianRootAlgebra.re_zero,ZT.toZ_ofNat]
        ipra_simps
      · unfold ComplexPhase.numerator
        rw [ComplexLogarithmRemainder.eval_im_code,GaussianRootAlgebra.im_zero]
        simp only [ZT.toZ]
        ring
    exact canonical_unique _ _ _ one (ofGaussian_canonical _ _ (le_refl _)) qzero_canonical (le_refl _)
      (represents_congr (.eqRefl _) eq (.eqRefl _) (ofGaussian_represents _ _ (le_refl _))) (zero_represents one)
  exact (qadd_congr GaussianDominantPairAlgebra.radius_one imag).eqTrans (qadd_zero_right _ qone_canonical)

theorem factor_zero (J : PTm n) :
    Γ ⊢[PRAAx] regularizingFactor (anchor J) (centeredQuery J one one zero zero one) ≐ qzero := by
  let f := regularizingFactor (anchor J) (centeredQuery J one one zero zero one)
  have e : Γ ⊢[PRAAx] qadd f qone ≐ qone :=
    (PrincipalRawWeightDefect.chart_coordinate (anchor J) one one zero zero one _
      (QuarticTaylorBudgets.anchor_positive J) (.eqRefl _)).eqTrans coordinate_one
  exact (qadd_sub_cancel qone f (qadd_canonical _ _)).eqSymm.eqTrans
    ((qsub_congr ((qadd_commutative qone f).eqTrans e) (.eqRefl qone)).eqTrans
      (GaussianCoefficientNormOrder.qsub_self qone))

theorem pole_value (N q K p J : PTm n) :
    Γ ⊢[PRAAx] rawCorrected N q K p one one zero zero one (anchor J) (centeredQuery J one one zero zero one) ≐
      boundaryValue q N (weight K one one N) := by
  let A := anchor J
  let z := centeredQuery J one one zero zero one
  let m := radiusPoint (monus A one) one
  let W := rawHead N q K p one one zero zero one
  let V := boundaryValue q N (weight K one one N)
  have cancel : Γ ⊢[PRAAx] qadd (qmul m W) (qmul z W) ≐ qzero := by
    have distr : Γ ⊢[PRAAx] qmul (qadd m z) W ≐ qadd (qmul m W) (qmul z W) :=
      (qmul_commutative _ _).eqTrans ((GaussianRationalCoefficientScaling.qmul_add _ _ _).eqTrans
        (qadd_congr (qmul_commutative _ _) (qmul_commutative _ _)))
    exact distr.eqSymm.eqTrans ((qmul_congr (factor_zero J) (.eqRefl W)).eqTrans (qmul_zero_left W))
  have edge : Γ ⊢[PRAAx] boundaryValue q N (weightedPhase K p one one zero zero one N) ≐ V :=
    qmul_congr (.eqRefl _) (qmul_congr (.eqRefl _) (weighted_phase_at_anchor K p one N))
  exact (qadd_congr cancel edge).eqTrans ((qadd_commutative qzero V).eqTrans
    (qadd_zero_right _ (qmul_canonical _ _)))

/-- At the pole the principal raw prefix cancels exactly. At most
half of the residue can be lost to dyadic rounding of 1/N. -/
theorem pole_lower (N q K p J : PTm n) (hq : Γ ⊢[PRAAx] le one q) (hN : Γ ⊢[PRAAx] le one N)
    (hK : Γ ⊢[PRAAx] le (two*N) (unit K)) :
    Γ ⊢[PRAAx] lower (rawCorrected N q K p one one zero zero one (anchor J)
      (centeredQuery J one one zero zero one)) one (two*q) := by
  let W := rootWeight K one one N
  let D := unit K
  let m := totientT q
  have hD : Γ ⊢[PRAAx] le one D := unit_positive K
  have hm : Γ ⊢[PRAAx] le one m :=
    le_congr (.eqRefl _) (phi_pos (Common.pos_of_one_le hq)).eqSymm (Common.one_le_succ _)
  have w : Γ ⊢[PRAAx] W ≐ quo D N := by
    exact (integral_root_weight K one N hN).eqTrans (congrAp2 quoF (.eqRefl D) (pw_one N))
  have div := div_mod_at (x := D) (Common.pos_of_one_le hN)
  have eq := natEq (div.andE₁.eqTrans (congrAdd (congrMul (.eqRefl N) w.eqSymm) (.eqRefl _)))
  have rem : Γ ⊢[PRAAx] le (two*IPRA.rem D N) D := le_trans (mul_le_mul_left two (le_of_lt div.andE₂)) hK
  have retained : Γ ⊢[PRAAx] le D (two*(N*W)) := by
    ipra_le sl rem using linear_combination -2*eq
  have norm : Γ ⊢[PRAAx] normSq (scale W oneCode) ≐ W*W :=
    (ComplexLogarithmRemainder.normSq_scale W oneCode).eqTrans
      ((congrMul (.eqRefl _) ComplexLogarithmRemainder.normSq_one).eqTrans (Common.mul_one_right _))
  have hw : Γ ⊢[PRAAx] lower (weight K one one N) W D :=
    lower_from_representation _ _ _ _ _ hD hD (ofGaussian_represents _ _ hD)
      (le_congr (.eqRefl _) ((congrMul (.eqRefl _) norm).eqTrans (by ipra_ring)).eqSymm (le_refl (W*W*(D*D))))
  have inner := product_lower _ _ _ _ _ _ (le_refl one) hD (lower_radius N one (le_refl one)) hw
  have outer := product_lower _ _ _ _ _ _ hq (positive_product _ _ (le_refl one) hD)
    (lower_radius m q hq) inner
  have fit : Γ ⊢[PRAAx] le (one*(q*(one*D))) ((m*(N*W))*(two*q)) := by
    have mpaid := le_congr (one_mul (two*(N*W))) (.eqRefl _)
      (mul_le_mul_right (two*(N*W)) hm)
    exact le_congr (by ipra_ring) (by ipra_ring) (mul_le_mul_right q (le_trans retained mpaid))
  exact lower_congr (pole_value N q K p J).eqSymm (.eqRefl _) (.eqRefl _)
    (lower_weaken _ _ _ _ _ (positive_product _ _ Common.one_le_two hq)
      (positive_product _ _ hq (positive_product _ _ (le_refl one) hD)) fit outer)

/-- The comparator's prescribed clock always pays the rounding
condition for its own finite prefix. -/
theorem scheduled_pole_lower (q J L : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] lower (rawSample q J L one one zero zero one) one (two*q) := by
  let k := prescribedStage q J L
  let s := workingPrecision q J (precision q J L)
  let t := activeShell q J s k
  let N := shortCutoff q t
  let B := binaryLength q+two*t
  let P := inputPrecision s N
  let O := RawCharacterCommonTaylorRow.observationClockAtRadius P B (anchor J) (QuarticTaylorBudgets.termCountFor q J k)
  let K := samplingClock q J k B P one
  have hN : Γ ⊢[PRAAx] le one N := positive_product _ _ hq (unit_positive _)
  have hP : Γ ⊢[PRAAx] le (binaryLength N) P := le_add_left _ _
  have hO : Γ ⊢[PRAAx] le P O := le_trans (le_add_right _ _) (le_add_right _ _)
  have hK : Γ ⊢[PRAAx] le (succ O) K :=
    le_congr (congrSucc (Common.mul_one_right O)) (.eqRefl _) (le_add_right _ _)
  have time := le_trans (Order.succ_le_succ (le_trans hP hO)) hK
  have fit : Γ ⊢[PRAAx] le (two*N) (unit K) :=
    le_trans (mul_le_mul_left two (binary_length_correct N).andE₁)
      (le_congr ((pw_succ two (binaryLength N)).eqTrans (mul_comm _ _)) (.eqRefl _) (unit_monotone time))
  exact pole_lower N q K P J hq hN fit

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRawPoleSample
