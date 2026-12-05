import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.CharacterSamples.RawCharacterDyadicRate
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Samples.PrincipalRealAxisMargin
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Samples.PrincipalRawRightStripMargin

/-! On Re(s) ≥ 1+1/R the physical factor s−1 has norm at least 1/R,
at all heights. At cutoff N ≥ 2^(Rt) the original finite pole correction
costs at most 2/2^t. This transfers a bound on the uncorrected Dirichlet
head directly to the regularized raw evaluator. -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalDyadicPoleCorrection

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianDominantPairAlgebra (radiusPoint radiusNumerator radius_congr radius_represents radius_one radius_bounded)
open GaussianEulerIncompleteFactorialDenominator (radius_add_same radius_rescale)
open GaussianRationalHorner (qadd qmul positive_product ofGaussian_represents qadd_represents qmul_canonical qadd_canonical)
open GaussianRationalSyntheticDivision (qone qadd_congr qmul_congr qsub_congr qadd_sub_cancel)
open GaussianReciprocalHorner (qadd_commutative)
open GaussianRationalSumAlgebra (qadd_associative)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalCoefficientScaling (qmul_add)
open GaussianRationalLowerBounds (lower lower_congr product_lower lower_from_representation)
open GaussianRationalReciprocal (bound_congr bounded_product_one_left)
open GaussianRationalLowerWithError (lower_after_error)
open GaussianRationalMetric (bounded distanceBounded qsub)
open GaussianRationalDistanceOrder (distance_symmetric)
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono)
open PrincipalMeanFreePrefix (regularizingFactor)
open PrincipalTaylorPoleCorrection (mean_bounded boundaryValue)
open PrincipalTaylorCommonRowError (rawHead)
open PrincipalTaylorSharedObservation (rawCorrected)
open RawCharacterWeightedPhaseAgreement (coordinate ordinate)
open RetainedLocalEvaluatorAgreement (centeredQuery)
open QuarticTaylorCoefficientProgram (anchor)
open ComplexQuarticVariation (weightedPhase)
open PrincipalRawPoleSample (lower_weaken)
open RawCharacterDyadicRate (gap weight)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (IPRA.Q.mk Γ t)

/-- In the report coordinate with common denominator b, the shift from the
pole includes its entire horizontal displacement, independently of height. -/
theorem pole_lower (J a b tp tn : PTm n) (hb : Γ ⊢[PRAAx] le one b) (ha : Γ ⊢[PRAAx] le b a) :
    Γ ⊢[PRAAx] lower (regularizingFactor (anchor J) (centeredQuery J a b tp tn b)) (monus a b) b := by
  let x := monus a b
  let F := regularizingFactor (anchor J) (centeredQuery J a b tp tn b)
  let r := radiusPoint x b
  let w := ordinate tp tn b
  have oneAt : Γ ⊢[PRAAx] qone ≐ radiusPoint b b :=
    (radius_one (Γ := Γ)).eqSymm.eqTrans ((radius_rescale one one b (le_refl one) hb).eqSymm.eqTrans
      (radius_congr (one_mul b) (one_mul b)))
  have add := (qadd_congr oneAt (.eqRefl r)).eqTrans
    ((radius_add_same b x b hb).eqTrans (radius_congr (eq_add_of_le ha).eqSymm (.eqRefl b)))
  have coord : Γ ⊢[PRAAx] qadd qone (qadd r w) ≐ coordinate a b tp tn b :=
    (qadd_associative _ _ _).eqSymm.eqTrans (qadd_congr add (.eqRefl w))
  have read := PrincipalRawWeightDefect.chart_coordinate (anchor J) a b tp tn b _
    (QuarticTaylorBudgets.anchor_positive (Γ := Γ) J) (.eqRefl (centeredQuery J a b tp tn b))
  have point : Γ ⊢[PRAAx] F ≐ qadd r w :=
    (qadd_sub_cancel qone F (qadd_canonical _ _)).eqSymm.eqTrans
      ((qsub_congr ((qadd_commutative qone F).eqTrans (read.eqTrans coord.eqSymm)) (.eqRefl qone)).eqTrans
        (qadd_sub_cancel qone _ (qadd_canonical _ _)))
  let U := ComplexPhase.numerator tp tn
  let V := ComplexLogarithmRemainder.add (radiusNumerator x) U
  have norm : 𝔞 (ComplexLogarithmRemainder.normSq V) = 𝔞 x ^ 2 + 𝔞 (ComplexLogarithmRemainder.normSq U) := by
    rw [ComplexLogarithmRemainder.normSq_eval (Γ := Γ) V,ComplexLogarithmRemainder.normSq_eval (Γ := Γ) U]
    dsimp only [V]
    rw [GaussianRootAlgebra.re_add,GaussianRootAlgebra.im_add]
    dsimp only [U,radiusNumerator,ComplexPhase.numerator]
    simp only [ComplexLogarithmRemainder.eval_re_code,ComplexLogarithmRemainder.eval_im_code,ZT.toZ_ofNat]
    simp only [ZT.toZ]
    try ipra_simps
    ring
  have sq : Γ ⊢[PRAAx] le (x*x) (ComplexLogarithmRemainder.normSq V) := by
    ipra_le sl (zero_le (ComplexLogarithmRemainder.normSq U)) with norm
  have rep := qadd_represents r w _ _ b hb (radius_represents x b hb) (ofGaussian_represents U b hb)
  exact lower_congr point.eqSymm (.eqRefl _) (.eqRefl _)
    (lower_from_representation _ V b x b hb hb rep
      (le_congr (mul_comm (b*b) (x*x)) (.eqRefl _) (mul_le_mul_left (b*b) sq)))

/-- The last summand after multiplication by the cutoff decays with the
same dyadic margin as the head, for every modulus and ordinate. -/
theorem boundary_small (N q K p a b tp tn den rate t : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hp : Γ ⊢[PRAAx] le (num 7) p)
    (hb : Γ ⊢[PRAAx] le one b) (hd : Γ ⊢[PRAAx] le one den)
    (hg : Γ ⊢[PRAAx] gap rate a b) (hN : Γ ⊢[PRAAx] le (unit (t*rate)) N) :
    Γ ⊢[PRAAx] bounded (boundaryValue q N (weightedPhase K p a b tp tn den N)) two (unit t) := by
  let D := N*unit t
  have hn := le_trans (unit_positive (t*rate)) hN
  have hD := positive_product _ _ hn (unit_positive t)
  have h64 : Γ ⊢[PRAAx] le one (num 64) := Common.one_le_succ _
  have denp := positive_product _ _ hD h64
  have wd := RawCharacterRightStripTail.weighted_phase_of_weight D K p N a b tp tn den
    hp hn hD (weight t rate K a b N hb hg hN) hd
  have scaled := bounded_product_one_left denp (radius_bounded N one (le_refl one)) wd
  have z := bounded_product_one_left denp (mean_bounded q hq) scaled
  have budget : Γ ⊢[PRAAx] le ((one*(N*num 65))*unit t) (two*(D*num 64)) := by
    have k : Γ ⊢[PRAAx] le (num 65) (two*num 64) := le_of_eq_add (d := num 63) (by ipra_ring)
    exact le_congr (by ipra_ring) (by unfold D; ipra_ring) (mul_le_mul_left (N*unit t) k)
  exact bounded_radius_mono _ _ _ two (unit t) denp (unit_positive t) budget z

/-- A raw head floor 1/D pays a corrected floor 1/(2RD) once 2^t≥4RD. -/
theorem corrected_of_head (N q J K p a b tp tn rate t D : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hp : Γ ⊢[PRAAx] le (num 7) p) (hb : Γ ⊢[PRAAx] le one b)
    (hr : Γ ⊢[PRAAx] le one rate) (hg : Γ ⊢[PRAAx] gap rate a b)
    (hN : Γ ⊢[PRAAx] le (unit (t*rate)) N) (hD : Γ ⊢[PRAAx] le one D)
    (pay : Γ ⊢[PRAAx] le (num 4*(rate*D)) (unit t))
    (head : Γ ⊢[PRAAx] lower (rawHead N q K p a b tp tn b) one D) :
    let z := centeredQuery J a b tp tn b
    Γ ⊢[PRAAx] lower (rawCorrected N q K p a b tp tn b (anchor J) z) one (two*(rate*D)) := by
  let z := centeredQuery J a b tp tn b
  let W := rawHead N q K p a b tp tn b
  let u := radiusPoint (monus (anchor J) one) one
  let F := qadd u z
  let P := qmul F W
  let T := rawCorrected N q K p a b tp tn b (anchor J) z
  let R := rate*D
  let E := two*R
  have hR := positive_product _ _ hr hD
  have hE := positive_product _ _ Common.one_le_two hR
  have gb := eq_add_of_le hg.andE₁
  have left : Γ ⊢[PRAAx] succ rate*b ≐ b+rate*b := by ipra_ring
  have right : Γ ⊢[PRAAx] rate*a ≐ rate*monus a b+rate*b :=
    (congrMul (.eqRefl rate) gb).eqTrans (by ipra_ring)
  have inside := le_of_add_le_add_right (le_congr left right hg.andE₂)
  have f : Γ ⊢[PRAAx] lower F one rate := lower_weaken _ one rate (monus a b) b hr hb
    (le_congr (one_mul b).eqSymm (mul_comm _ _) inside) (pole_lower J a b tp tn hb hg.andE₁)
  have pr := product_lower F W one rate one D hr hD f head
  have high : Γ ⊢[PRAAx] lower P (one+one) E :=
    lower_weaken _ _ _ _ _ hE hR (le_of_eq_add (d := zero) (by unfold E R; ipra_ring)) pr
  have add : Γ ⊢[PRAAx] P ≐ qadd (qmul u W) (qmul z W) :=
    (qmul_commutative _ _).eqTrans ((qmul_add _ _ _).eqTrans
       (qadd_congr (qmul_commutative _ _) (qmul_commutative _ _)))
  have rd : Γ ⊢[PRAAx] qsub T P ≐ boundaryValue q N (weightedPhase K p a b tp tn b N) :=
    (qsub_congr (.eqRefl _) add).eqTrans (qadd_sub_cancel _ _ (qmul_canonical _ _))
  have near : Γ ⊢[PRAAx] distanceBounded T P one E :=
    bounded_radius_mono _ _ _ one E (unit_positive t) hE
      (le_congr (by unfold E R; ipra_ring) (one_mul _).eqSymm pay)
      (bound_congr rd.eqSymm (.eqRefl _) (.eqRefl _) (boundary_small N q K p a b tp tn b rate t hq hp hb hb hg hN))
  exact lower_after_error _ _ one one E (le_refl one) hE high (distance_symmetric _ _ _ _ hE near)

open CountedDiskPrincipalMeshBudget (meshExponent)
open CountedDiskPrincipalMeshComparator (rawSample floorDenominator precision)
open PrincipalTaylorPrescribedBudget (prescribedStage activeShell suffixPrecision majorantBits majorant_caps)
open PrincipalTaylorPrescribedAgreement (workingPrecision)
open RawCharacterPrunedSampling (inputPrecision shortCutoff)
open GaussianRootSchedule (binaryLength)
open PrincipalTaylorOuterRows (samplingClock)

def scheduledHead (q J L a b tp tn : PTm n) : PTm n :=
  let k := prescribedStage q J L
  let s := workingPrecision q J (precision q J L)
  let t := activeShell q J s k
  let N := shortCutoff q t
  let P := inputPrecision s N
  rawHead N q (samplingClock q J k (binaryLength q+two*t) P b) P a b tp tn b

/-- On the whole closed half strip Re(s)≥3/2, it suffices to bound the
uncorrected head on its literal report clocks. The original cutoff and
precision pay the pole correction automatically. -/
theorem scheduled_floor (q J L a b tp tn D : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hb : Γ ⊢[PRAAx] le one b) (hgap : Γ ⊢[PRAAx] le (num 3*b) (two*a))
    (hD : Γ ⊢[PRAAx] le one D) (pay : Γ ⊢[PRAAx] le (num 8*D) (unit (meshExponent q J L)))
    (head : Γ ⊢[PRAAx] lower (scheduledHead q J L a b tp tn) one D) :
    Γ ⊢[PRAAx] lower (rawSample q J L a b tp tn b) one (floorDenominator q J L) := by
  let E := meshExponent q J L
  let k := prescribedStage q J L
  let s := workingPrecision q J (precision q J L)
  let t := activeShell q J s k
  let N := shortCutoff q t
  let P := inputPrecision s N
  let K := samplingClock q J k (binaryLength q+two*t) P b
  let v := num 13+num 11*(binaryLength (num 128*L)+num 5)
  have hv : Γ ⊢[PRAAx] le one v := le_trans (Common.one_le_succ (num 12)) (le_add_right _ _)
  have reserve : Γ ⊢[PRAAx] le (num 18) E := le_trans (majorant_caps q J hq).andE₁
    (le_congr (Common.mul_one_right _) (.eqRefl _) (mul_le_mul_left (majorantBits q J) hv))
  have pre : Γ ⊢[PRAAx] le E (precision q J L) := le_trans (le_succ_self E) (le_add_right _ _)
  have stage : Γ ⊢[PRAAx] le E s := le_trans pre (le_add_right _ _)
  have hp : Γ ⊢[PRAAx] le (num 7) P :=
    le_trans (le_of_eq_add (d := num 11) (by ipra_ring)) (le_trans reserve (le_trans stage (le_add_right _ _)))
  have covered : Γ ⊢[PRAAx] le E (suffixPrecision q J s k) := le_trans stage (le_add_right _ _)
  have shell : Γ ⊢[PRAAx] le (E*two) t := by
    change Γ ⊢[PRAAx] le (E*two) (num 5*suffixPrecision q J s k)
    ipra_le 2*sl covered+3*sl (zero_le (suffixPrecision q J s k))
  have shell' : Γ ⊢[PRAAx] le (E*two) (two*t) := le_trans shell (by ipra_le sl (zero_le t))
  have cut : Γ ⊢[PRAAx] le (unit (E*two)) N := le_trans (GaussianExponentialReference.unit_monotone shell')
    (le_congr (one_mul (unit (two*t))) (.eqRefl _) (mul_le_mul_right (unit (two*t)) hq))
  have left : Γ ⊢[PRAAx] le (two*b) (num 3*b) := by ipra_le sl (zero_le b)
  have ge : Γ ⊢[PRAAx] le b a := mul_le_cancel (le_trans left hgap)
  have hg : Γ ⊢[PRAAx] gap two a b := .andI ge hgap
  have low := corrected_of_head N q J K P a b tp tn two E D hq hp hb Common.one_le_two hg cut hD
    (le_congr (by ipra_ring) (.eqRefl _) pay) head
  have four : Γ ⊢[PRAAx] le (two*(two*D)) (unit E) := le_trans (by ipra_le 4*sl (zero_le D)) pay
  have dom := le_trans four (GaussianExponentialReference.unit_monotone (le_succ_self E))
  exact lower_weaken _ one (floorDenominator q J L) one (two*(two*D)) (unit_positive _)
    (positive_product _ _ Common.one_le_two (positive_product _ _ Common.one_le_two hD))
    (le_congr (one_mul _).eqSymm (one_mul _).eqSymm dom) low

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalDyadicPoleCorrection
