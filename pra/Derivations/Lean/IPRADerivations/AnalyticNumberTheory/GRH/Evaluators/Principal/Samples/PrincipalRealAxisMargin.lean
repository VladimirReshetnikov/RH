import IPRADerivations.Analysis.RationalArithmetic.Embeddings.GaussianNaturalFraction
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Samples.PrincipalRealAxisHead
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Samples.PrincipalRawPoleSample

/-! On the real axis to the right of the pole, the raw regularized
principal value has magnitude at least `σ-1`. The pole correction is
nonnegative and retains its literal character mean. -/

set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRealAxisMargin

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianDominantPairAlgebra (radiusPoint radius_congr radius_represents radius_numerator_norm radius_multiply)
open GaussianNaturalFraction (radius_add_same radius_rescale)
open GaussianRationalHorner (qadd qmul qzero positive_product ofGaussian_canonical ofGaussian_represents
  qadd_canonical canonical_unique represents_congr zero_represents)
open GaussianRationalSyntheticDivision (qone qadd_congr qmul_congr qzero_canonical qsub_congr qadd_sub_cancel)
open GaussianReciprocalHorner (qadd_commutative qadd_zero_right)
open GaussianRationalLowerBounds (lower lower_congr lower_from_representation)
open GaussianCoefficientNameBounds (unit unit_positive)
open PrincipalMeanFreePrefix (regularizingFactor)
open PrincipalTaylorPoleCorrection (mean boundaryValue)
open ComplexQuarticVariation (weightedPhase)
open PrincipalTaylorCommonRowError (rawHead)
open PrincipalTaylorSharedObservation (rawCorrected)
open RawCharacterWeightedPhaseAgreement (coordinate ordinate)
open RetainedLocalEvaluatorAgreement (centeredQuery)
open QuarticTaylorCoefficientProgram (anchor)
open RawExponentTableProgram (totientT)
open CountedDiskPrincipalMeshComparator (rawSample floorDenominator)
open PrincipalRawPoleSample (lower_weaken)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem real_coordinate (a b tp tn den : PTm n) (hb : Γ ⊢[PRAAx] le one b)
    (hd : Γ ⊢[PRAAx] le one den) (h : Γ ⊢[PRAAx] tp ≐ tn) :
    Γ ⊢[PRAAx] coordinate a b tp tn den ≐ radiusPoint a b := by
  have val : Γ ⊢[PRAAx] GaussianRootAlgebra.equal (ComplexPhase.numerator tp tn) ComplexLogarithmRemainder.zeroCode := by
    apply GaussianRootAlgebra.equal_of_values
    · simp only [ComplexPhase.numerator,ComplexLogarithmRemainder.eval_re_code,GaussianRootAlgebra.re_zero,ZT.toZ_ofNat]
      ipra_simps
    · rw [GaussianRootAlgebra.im_zero]
      unfold ComplexPhase.numerator
      rw [ComplexLogarithmRemainder.eval_im_code]
      simp only [ZT.toZ]
      linear_combination natEq h
  have e : Γ ⊢[PRAAx] ordinate tp tn den ≐ qzero := canonical_unique _ _ _ den
    (ofGaussian_canonical _ _ hd) qzero_canonical hd
    (represents_congr (.eqRefl _) val (.eqRefl _) (ofGaussian_represents _ _ hd)) (zero_represents den)
  exact (qadd_congr (.eqRefl _) e).eqTrans (qadd_zero_right _ (ofGaussian_canonical _ _ hb))

theorem real_factor (J a b tp tn den : PTm n) (hb : Γ ⊢[PRAAx] le one b)
    (hd : Γ ⊢[PRAAx] le one den) (h : Γ ⊢[PRAAx] tp ≐ tn) (ha : Γ ⊢[PRAAx] le b a) :
    Γ ⊢[PRAAx] regularizingFactor (anchor J) (centeredQuery J a b tp tn den) ≐ radiusPoint (monus a b) b := by
  let F := regularizingFactor (anchor J) (centeredQuery J a b tp tn den)
  let r := radiusPoint (monus a b) b
  have oneAt : Γ ⊢[PRAAx] qone ≐ radiusPoint b b :=
    (GaussianNaturalFraction.diagonal_point b hb).eqSymm
  have sum := (qadd_congr oneAt (.eqRefl r)).eqTrans
    ((radius_add_same b (monus a b) b hb).eqTrans (radius_congr (eq_add_of_le ha).eqSymm (.eqRefl b)))
  have read := (PrincipalRawWeightDefect.chart_coordinate (anchor J) a b tp tn den _
    (QuarticTaylorBudgets.anchor_positive (Γ := Γ) J) (.eqRefl _)).eqTrans (real_coordinate a b tp tn den hb hd h)
  exact (qadd_sub_cancel qone F (qadd_canonical _ _)).eqSymm.eqTrans
    ((qsub_congr ((qadd_commutative qone F).eqTrans (read.eqTrans sum.eqSymm)) (.eqRefl qone)).eqTrans
      (qadd_sub_cancel qone r (ofGaussian_canonical _ _ hb)))

private theorem positive_sum_lower (A B C D : PTm n) (hb : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] lower (qadd (radiusPoint A B) (radiusPoint C D)) A B := by
  let n := A*D+C*B
  let b := B*D
  have h := positive_product B D hb hd
  have r := ((radius_rescale C D B hd hb).eqSymm.eqTrans (radius_congr (.eqRefl _) (mul_comm D B)))
  have e := (qadd_congr (radius_rescale A B D hb hd).eqSymm r).eqTrans (radius_add_same _ _ b h)
  have big : Γ ⊢[PRAAx] lower (radiusPoint n b) n b :=
    lower_from_representation _ _ _ _ _ h h (radius_represents n b h)
      (le_congr (.eqRefl _) ((congrMul (.eqRefl _) (radius_numerator_norm n)).eqTrans (by ipra_ring)).eqSymm
        (le_refl (n*n*(b*b))))
  have bound : Γ ⊢[PRAAx] le (A*b) (n*B) :=
    le_of_eq_add (d := C*B*B) (by dsimp [n,b]; ipra_ring)
  exact lower_congr e.eqSymm (.eqRefl _) (.eqRefl _) (lower_weaken _ A B n b hb h bound big)

/-- At a real query, the boundary contribution is the density times
the cutoff and the corresponding dyadic root weight. -/
theorem real_boundary (q H K p a b tp tn den C : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hd : Γ ⊢[PRAAx] le one den) (real : Γ ⊢[PRAAx] tp ≐ tn)
    (density : Γ ⊢[PRAAx] mean q ≐ radiusPoint C q) :
    Γ ⊢[PRAAx] boundaryValue q H (weightedPhase K p a b tp tn den H) ≐
      radiusPoint (C*(H*rootWeight K a b H)) (q*unit K) := by
  have hp := unit_positive (Γ := Γ) K
  have weight := PrincipalRealAxisHead.real_weight K p a b tp tn den H hd real
  have inner := (qmul_congr (.eqRefl (radiusPoint H one)) weight).eqTrans
    (GaussianNaturalFraction.radius_scale_left H (rootWeight K a b H) (unit K) hp)
  exact (qmul_congr density inner).eqTrans (radius_multiply C q _ _ hq hp)

/-- The pole-corrected raw value is bounded below at the original stored
sample clocks, with no approximation or exponent comparison. -/
theorem raw_lower (q J H K p a b tp tn den : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hH : Γ ⊢[PRAAx] le one H)
    (hb : Γ ⊢[PRAAx] le one b) (hd : Γ ⊢[PRAAx] le one den)
    (h : Γ ⊢[PRAAx] tp ≐ tn) (ha : Γ ⊢[PRAAx] le b a) :
    Γ ⊢[PRAAx] lower (rawCorrected H q K p a b tp tn den (anchor J) (centeredQuery J a b tp tn den))
      (monus a b) b := by
  let x := monus a b
  let z := centeredQuery J a b tp tn den
  let P := radiusPoint (monus (anchor J) one) one
  let W := rawHead H q K p a b tp tn den
  let M := PrincipalRealAxisHead.mass q K a b H
  let V := rootWeight K a b H
  let D := unit K
  have d := unit_positive (Γ := Γ) K
  have head := PrincipalRealAxisHead.raw_head q K p a b tp tn den H hq hd h
  have factor := real_factor J a b tp tn den hb hd h ha
  have l := (qmul_congr factor head).eqTrans (radius_multiply x b M D hb d)
  have distrib : Γ ⊢[PRAAx] qmul (qadd P z) W ≐ qadd (qmul P W) (qmul z W) :=
    GaussianRationalDistributivity.qadd_mul P z W
  have left := distrib.eqSymm.eqTrans l
  have right := real_boundary q H K p a b tp tn den (totientT q) hq hd h (.eqRefl (mean q))
  have raw := qadd_congr left right
  have bD := positive_product b D hb d
  have fit : Γ ⊢[PRAAx] le (x*(b*D)) ((x*M)*b) :=
    le_congr (by ipra_ring) (by ipra_ring) (mul_le_mul_left (x*b) (PrincipalRealAxisHead.one_le_head q K a b H hH))
  have val := positive_sum_lower (x*M) (b*D) (totientT q*(H*V)) (q*D) bD (positive_product q D hq d)
  exact lower_congr raw.eqSymm (.eqRefl _) (.eqRefl _) (lower_weaken _ x b (x*M) (b*D) hb bD fit val)

/-- The same lower bound holds at the report's prescribed stage and raw clocks. -/
theorem scheduled_lower (q J L a b tp tn : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hb : Γ ⊢[PRAAx] le one b) (h : Γ ⊢[PRAAx] tp ≐ tn)
    (ha : Γ ⊢[PRAAx] le b a) :
    Γ ⊢[PRAAx] lower (rawSample q J L a b tp tn b) (monus a b) b := by
  unfold rawSample
  exact raw_lower q J _ _ _ a b tp tn b hq (positive_product _ _ hq (unit_positive _)) hb hb h ha

/-- The report's exact raw dyadic threshold is paid on the real axis whenever
the distance to the pole pays that same threshold. -/
theorem scheduled_floor (q J L a b tp tn : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hb : Γ ⊢[PRAAx] le one b) (h : Γ ⊢[PRAAx] tp ≐ tn)
    (ha : Γ ⊢[PRAAx] le b a) (clearance : Γ ⊢[PRAAx] le b (monus a b * floorDenominator q J L)) :
    Γ ⊢[PRAAx] lower (rawSample q J L a b tp tn b) one (floorDenominator q J L) :=
  lower_weaken _ one _ (monus a b) b (unit_positive _) hb
    (le_congr (one_mul b).eqSymm (.eqRefl _) clearance) (scheduled_lower q J L a b tp tn hq hb h ha)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRealAxisMargin
