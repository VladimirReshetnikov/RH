import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Samples.PrincipalRealLeftPrefix
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Samples.PrincipalRealAxisMargin
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Totient.EulerProduct

/-! Positivity of the actual pole-corrected modulus-one Dirichlet
prefix at real abscissas in [1/16,1]. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRealLeftMargin

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexLogarithmRemainder (normSq normSq_eval re im eval_re_code eval_im_code)
open GaussianRootAlgebra (re_sub im_sub re_add im_add re_mul im_mul)
open GaussianDominantPairAlgebra (radiusPoint radiusNumerator radius_one radius_congr radius_multiply radius_represents)
open GaussianEulerIncompleteFactorialDenominator (radius_rescale)
open GaussianRationalHorner (qadd qmul qadd_canonical qadd_represents qmul_represents positive_product)
open GaussianRationalMetric (qsub qsub_represents)
open GaussianRationalSyntheticDivision (qone qadd_congr qmul_congr qsub_congr qadd_sub_cancel)
open GaussianRationalLowerBounds (lower lower_congr lower_from_representation)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianReciprocalHorner (qadd_commutative)
open GaussianCoefficientNameBounds (unit unit_positive)
open PrincipalMeanFreePrefix (regularizingFactor)
open PrincipalTaylorPoleCorrection (mean boundaryValue)
open PrincipalTaylorCommonRowError (rawHead)
open PrincipalTaylorSharedObservation (rawCorrected)
open PrincipalRealAxisHead (mass)
open RetainedLocalEvaluatorAgreement (centeredQuery)
open QuarticTaylorCoefficientProgram (anchor)
open ComplexQuarticVariation (weightedPhase)
variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" x:max => Groth.ι (IPRA.Q.mk Γ x)

private theorem real_factor (J a b tp tn den : PTm n) (hb : Γ ⊢[PRAAx] le one b)
    (hd : Γ ⊢[PRAAx] le one den) (real : Γ ⊢[PRAAx] tp ≐ tn) :
    Γ ⊢[PRAAx] regularizingFactor (anchor J) (centeredQuery J a b tp tn den) ≐ qsub (radiusPoint a b) (radiusPoint b b) := by
  let F := regularizingFactor (anchor J) (centeredQuery J a b tp tn den)
  have read := (PrincipalRawWeightDefect.chart_coordinate (anchor J) a b tp tn den _
    (QuarticTaylorBudgets.anchor_positive (Γ := Γ) J) (.eqRefl _)).eqTrans
      (PrincipalRealAxisMargin.real_coordinate a b tp tn den hb hd real)
  have oneAt : Γ ⊢[PRAAx] qone ≐ radiusPoint b b :=
    (radius_one (Γ := Γ)).eqSymm.eqTrans ((radius_rescale one one b (le_refl one) hb).eqSymm.eqTrans
      (radius_congr (one_mul b) (one_mul b)))
  exact (qadd_sub_cancel qone F (qadd_canonical _ _)).eqSymm.eqTrans
    (qsub_congr ((qadd_commutative qone F).eqTrans read) oneAt)

/-- Convert a signed natural-numerator margin at the common real dyadic
denominator into the actual Gaussian lower bound for any positive modulus. -/
theorem of_numerator (J H q K p a b tp tn den C R : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hb : Γ ⊢[PRAAx] le one b) (hd : Γ ⊢[PRAAx] le one den)
    (hR : Γ ⊢[PRAAx] le one R) (real : Γ ⊢[PRAAx] tp ≐ tn) (left : Γ ⊢[PRAAx] le a b)
    (area : Γ ⊢[PRAAx] le (R*(monus b a*mass q K a b H)+b*unit K) (R*C))
    (edge : Γ ⊢[PRAAx] boundaryValue q H (weightedPhase K p a b tp tn den H) ≐ radiusPoint C (b*unit K)) :
    Γ ⊢[PRAAx] lower (rawCorrected H q K p a b tp tn den (anchor J) (centeredQuery J a b tp tn den)) one R := by
  let D := unit K
  let c := monus b a
  let M := mass q K a b H
  let T := monus (C) (c*M)
  let z := centeredQuery J a b tp tn den
  let P := radiusPoint (monus (anchor J) one) one
  let W := rawHead H q K p a b tp tn den
  let A := radiusNumerator a
  let B := radiusNumerator b
  let F := qsub (radiusPoint a b) (radiusPoint b b)
  let X := GaussianRootAlgebra.sub A B
  let G := radiusNumerator M
  let Z := ComplexLogarithmRemainder.mul X G
  let Y := radiusNumerator (C)
  let U := ComplexLogarithmRemainder.add Z Y
  let r := radiusPoint (C) (b*D)
  have hp := unit_positive (Γ := Γ) K
  have hbd := positive_product b D hb hp
  have cut := mul_le_cancel_at (Common.pos_of_one_le hR)
    (le_trans (le_add_right _ _) area)
  have eqT : Γ ⊢[PRAAx] C ≐ c*M+T := eq_add_of_le cut
  have margin : Γ ⊢[PRAAx] le (b*D) (R*T) := by
    have en := natEq eqT
    ipra_le sl area using linear_combination -(𝔞 R)*en
  have head := PrincipalRealAxisHead.raw_head q K p a b tp tn den H hq hd real
  have factor := real_factor J a b tp tn den hb hd real
  have distrib : Γ ⊢[PRAAx] qmul (qadd P z) W ≐ qadd (qmul P W) (qmul z W) :=
    (qmul_commutative _ _).eqTrans ((GaussianRationalCoefficientScaling.qmul_add _ _ _).eqTrans
      (qadd_congr (qmul_commutative _ _) (qmul_commutative _ _)))
  have prod := distrib.eqSymm.eqTrans (qmul_congr factor head)
  have read := qadd_congr prod edge
  have fr := qsub_represents _ _ A B b hb (radius_represents a b hb) (radius_represents b b hb)
  have zr := qmul_represents F (radiusPoint M D) X G b D hb hp fr (radius_represents M D hp)
  have ur := qadd_represents _ r Z Y (b*D) hbd zr (radius_represents (C) (b*D) hbd)
  have norm : Γ ⊢[PRAAx] normSq U ≐ T*T := by
    have en := natEq eqT
    have eb := natEq (eq_add_of_le left)
    apply deriveNat
    rw [normSq_eval (Γ := Γ) U,re_add,im_add,re_mul,im_mul,re_sub,im_sub]
    simp only [A,B,G,Y,radiusNumerator,eval_re_code,eval_im_code,ZT.toZ_ofNat]
    ipra_simps
    have val : (𝔞 a-𝔞 b)*𝔞 M+𝔞 C = 𝔞 T := by
      dsimp only [c] at en
      linear_combination en - 𝔞 M*eb
    linear_combination ((𝔞 a-𝔞 b)*𝔞 M+𝔞 C+𝔞 T)*val
  have sq := Common.mul_le_mul margin margin
  exact lower_congr read.eqSymm (.eqRefl _) (.eqRefl _) (lower_from_representation _ U (b*D) one R hbd
    hR ur (le_congr (by ipra_ring)
      ((by ipra_ring : Γ ⊢[PRAAx] (R*T)*(R*T) ≐ (R*R)*(T*T)).eqTrans
        (congrMul (.eqRefl _) norm.eqSymm)) sq))

/-- At any finite positive cutoff with rounding budget 32 H² ≤ 2ᴷ,
the original corrected Gaussian observation has magnitude at least
1/32 throughout the real interval [1/16,1]. -/
theorem raw_lower (J H K p a b tp tn den : PTm n)
    (hH : Γ ⊢[PRAAx] le one H) (ha : Γ ⊢[PRAAx] le one a) (hb : Γ ⊢[PRAAx] le one b)
    (hd : Γ ⊢[PRAAx] le one den) (real : Γ ⊢[PRAAx] tp ≐ tn)
    (left : Γ ⊢[PRAAx] le a b) (right : Γ ⊢[PRAAx] le b (num 16*a))
    (clock : Γ ⊢[PRAAx] le (num 32*(H*H)) (unit K)) :
    Γ ⊢[PRAAx] lower (rawCorrected H one K p a b tp tn den (anchor J) (centeredQuery J a b tp tn den)) one (num 32) := by
  let D := unit K
  let c := monus b a
  let M := mass one K a b H
  let V := rootWeight K a b H
  let r := radiusPoint (b*H*V) (b*D)
  have hp := unit_positive (Γ := Γ) K
  have pref := PrincipalRealLeftPrefix.boundary_mass K a b H ha left hH
  have area : Γ ⊢[PRAAx] le (num 32*(c*M)+b*D) (num 32*(b*H*V)) := by
    dsimp only [c,M,D,V]
    ipra_le 32*sl pref + 2*𝔞 (unit K)*sl right + 𝔞 b*sl clock
  have wei := PrincipalRealAxisHead.real_weight K p a b tp tn den H hd real
  have inner := (qmul_congr (.eqRefl (radiusPoint H one)) wei).eqTrans
    ((radius_multiply H one V D (le_refl one) hp).eqTrans (radius_congr (.eqRefl _) (one_mul D)))
  have dens : Γ ⊢[PRAAx] mean one ≐ radiusPoint one one := radius_congr EulerProduct.phi_one (.eqRefl _)
  have edge : Γ ⊢[PRAAx] boundaryValue one H (weightedPhase K p a b tp tn den H) ≐ r :=
    (qmul_congr dens inner).eqTrans ((radius_multiply one one (H*V) D (le_refl one) hp).eqTrans
      ((radius_congr (one_mul _) (one_mul _)).eqTrans ((radius_rescale (H*V) D b hp hb).eqSymm.eqTrans
        (radius_congr (by ipra_ring) (mul_comm D b)))))
  exact of_numerator J H one K p a b tp tn den _ (num 32) (le_refl one) hb hd (Common.one_le_succ _) real left area edge

/-- Strict left-of-one abscissas admit b≥2. The original raw clock
already has room for every rounding correction over the full cutoff. -/
theorem scheduled_lower (J L a b tp tn : PTm n) (ha : Γ ⊢[PRAAx] le one a)
    (left : Γ ⊢[PRAAx] lt a b) (right : Γ ⊢[PRAAx] le b (num 16*a))
    (real : Γ ⊢[PRAAx] tp ≐ tn) :
    Γ ⊢[PRAAx] lower (CountedDiskPrincipalMeshComparator.rawSample one J L a b tp tn b) one (num 32) := by
  let k := PrincipalTaylorPrescribedBudget.prescribedStage one J L
  let m := CountedDiskPrincipalMeshBudget.meshExponent one J L
  let s := PrincipalTaylorPrescribedAgreement.workingPrecision one J (CountedDiskPrincipalMeshComparator.precision one J L)
  let t := PrincipalTaylorPrescribedBudget.activeShell one J s k
  let N := RawCharacterPrunedSampling.shortCutoff one t
  let B := GaussianRootSchedule.binaryLength one+two*t
  let x := GaussianRootSchedule.binaryLength N
  let P := RawCharacterPrunedSampling.inputPrecision s N
  let T := RawCharacterCommonTaylorRow.observationClockAtRadius P B (anchor J) (QuarticTaylorBudgets.termCountFor one J k)
  let K := PrincipalTaylorOuterRows.samplingClock one J k B P b
  have b2 : Γ ⊢[PRAAx] le two b := le_trans (Common.succ_le_succ ha) left
  have hb := le_trans Common.one_le_two b2
  have npos : Γ ⊢[PRAAx] le one N := positive_product _ _ (le_refl one) (unit_positive _)
  have spos : Γ ⊢[PRAAx] le (num 3) s := by
    let F := GaussianRootSchedule.binaryLength (PrincipalTaylorOuterAgreement.comparisonCost one (anchor J))
    change Γ ⊢[PRAAx] le (num 3) (succ m+two+F)
    ipra_le sl (zero_le m)+sl (zero_le F)
  have tp : Γ ⊢[PRAAx] le P T := le_trans (le_add_right _ _) (le_add_right _ _)
  have bclock : Γ ⊢[PRAAx] le (two*P) (T*b) := le_trans (mul_le_mul_left two tp)
    (le_congr (mul_comm T two) (.eqRefl _) (mul_le_mul_left T b2))
  have pre : Γ ⊢[PRAAx] le (num 5+two*x) (two*P) := by
    change Γ ⊢[PRAAx] le (num 5+two*x) (two*(s+x))
    ipra_le 2*sl spos+1
  have clockTerm : Γ ⊢[PRAAx] le (T*b) K := le_trans (le_succ_self _) (le_add_right _ _)
  have n := (GaussianRootSchedule.binary_length_correct (Γ := Γ) N).andE₁
  have e : Γ ⊢[PRAAx] num 32*(unit x*unit x) ≐ unit (num 5+two*x) :=
    ((congrMul (pw_numeral 2 5).eqSymm (pw_add two x x).eqSymm).eqTrans (pw_add two _ _).eqSymm).eqTrans
      (congrAp2 powF (by ipra_ring) (.eqRefl _))
  have clock := le_trans (le_congr (.eqRefl _) e (mul_le_mul_left (num 32) (Common.mul_le_mul n n)))
    (GaussianExponentialReference.unit_monotone (le_trans pre (le_trans bclock clockTerm)))
  exact raw_lower J N K P a b _ _ b npos ha hb hb real (le_of_lt left) right clock

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRealLeftMargin
