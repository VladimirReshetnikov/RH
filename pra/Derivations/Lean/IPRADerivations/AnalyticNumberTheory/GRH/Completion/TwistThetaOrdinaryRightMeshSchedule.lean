import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryRightDetectorCut
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryScheduledRight
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaCommonChartSchedule

/-! Choose the ordinary right-edge parameters on the same finite mesh as
the literal detector. The frozen Pi clock precedes the mesh, and the
character and row clocks follow it. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryRightMeshSchedule

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open GaussianCoefficientNameBounds (unit)
open GaussianGammaIntegralCutoffs (top)
open GaussianRationalHorner (qmul)
open GaussianRationalLowerBounds (lower)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRootSchedule (binaryLength binary_length_correct)
open GeneratedExponentTables (count)
open RetainedCharacterDyadicRadius (phaseClock)
open TwistChoiceCount (gammaExponent)
open TwistThetaCharacterAmplitudes (rawCharacterBody rawMobiusCharacterBody)
open TwistThetaCoefficientPhaseTransfer (nativeData rowError)
open TwistThetaCommonChartMesh (rightMesh detectorRefinement detector_refinement_positive common_denominator)
open TwistThetaCommonChartSchedule (columns reciprocal_columns_paid)
open TwistThetaDetectorGrid (meshFactor mesh_factor_positive)
open TwistThetaGammaFrozenCompact (timeDenominator)
open TwistThetaGammaStripChart (radius factorHeight)
open TwistThetaNativeReciprocalSchedule (tailScale)
open TwistThetaOrdinaryRightDetectorCut (detector_cut)
open TwistThetaOrdinaryRightGammaChart (phaseShift)
open TwistThetaOrdinaryRightGammaFactor (compactIndex eulerLipschitz eulerMesh factorObservation frozenPiClock)
open TwistThetaOrdinaryScheduledRight (ordinary_scheduled_right)
open TwistThetaRetainedPrimitiveData (thetaParity)
open TwistThetaRightCommonInterval (fineStart)
open TwistThetaRightCutoffPayment (gridDemand)
open TwistThetaRightGridSchedule (meshDemand commonClock)
open TwistThetaRightMollifierCut (mollifierGrid)
open TwistThetaRightOriginGrid (originGrid)
open TwistThetaRightPhase (gridPhase gridData)
open TwistThetaRightProductAssembly (productError)
open TwistThetaTruncationGrid (coefficientCutoff)

variable {n : ℕ} {Γ : List (Fm PTm n)}

structure Schedule (n : ℕ) where
  accuracyDenominator : PTm n
  gammaPrecision : PTm n
  columns : PTm n
  lowerTimeDenominator : PTm n
  upperTime : PTm n
  frozenPiClock : PTm n
  eulerPanels : PTm n
  meshDemand : PTm n
  detectorRefinement : PTm n
  timeDenominator : PTm n
  rowClock : PTm n
  characterPrecision : PTm n
  characterClock : PTm n

def schedule (Q o t z h D rowFloor phaseFloor : PTm n) (B : ZT n) : Schedule n :=
  let P := succ (productError (num 8) (num 3)*t)
  let a := binaryLength P
  let C := columns t P
  let K := meshFactor t (coefficientCutoff t)
  let R := radius h
  let j := thetaParity Q o
  let b := compactIndex a h D j B
  let cutDemand := num 4*gridDemand C P
  let E := two+cutDemand+timeDenominator b (num 4) R
  let T := num 16+cutDemand+top b (num 4) R
  let k := frozenPiClock a h D j E T z B
  let N := eulerMesh a h E T k
  let A := meshDemand C P R E T z+(T*eulerLipschitz h E T k)*unit (TwistThetaFineGammaFactor.referencePrecision a)
  let W := rightMesh t K A N
  let V := E*fineStart C W
  let r := commonClock C P R E T V+TwistThetaOrdinaryRightGammaFactor.phaseClock a h E T+rowFloor
  let s := binaryLength (two*V*rowError+num 7)
  let c := phaseClock (succ s)+phaseClock r+phaseFloor
  ⟨P, a, C, E, T, k, N, A, detectorRefinement C E A N, V, r, s, c⟩

/-- The original ordinary right product uses the detector's exact refinement
and retains its first sample. Both floors allow independent later clients. -/
theorem scheduled_detector_comparison (Q o d t z h D rowFloor phaseFloor : PTm n) (B : ZT n)
    (hQ : Γ ⊢[PRAAx] Q ≐ succ (pred Q)) (ho : Γ ⊢[PRAAx] lt o (count Q))
    (hd : Γ ⊢[PRAAx] Primes.prime d) (odd : Γ ⊢[PRAAx] par d ≐ one)
    (ht : Γ ⊢[PRAAx] le one t) (hD : Γ ⊢[PRAAx] le one D)
    (hB : Γ ⊢[PRAAx] le (zabs B) (h*D)) :
    let J := schedule Q o t z h D rowFloor phaseFloor B
    let K := meshFactor t (coefficientCutoff t)
    let R := J.detectorRefinement
    let V := J.timeDenominator
    let S := pred (K*R)
    let H := J.upperTime*V
    let r := J.rowClock
    let j := thetaParity Q o
    let x := nativeData Q o J.characterClock J.characterPrecision
    let y := gridData r (phaseShift D B) D V
    let L := originGrid rawCharacterBody gridPhase (S+H) J.columns d V j r x z y
    let M := mollifierGrid rawMobiusCharacterBody gridPhase S H J.columns d V j r x z y
    let G := factorObservation J.gammaPrecision h D j B
    Γ ⊢[PRAAx] (V ≐ t*(K*R)) ⋏ le one R ⋏ le (num 16*V) (S+H) ⋏
      le rowFloor r ⋏ le phaseFloor J.characterClock ⋏
      distanceBounded (qmul L M) (qmul G G) (num 25) t ⋏
      lower G one (pw two (gammaExponent (factorHeight h))) := by
  intro J K R V S H r j x y L M G
  let P := J.accuracyDenominator
  let a := J.gammaPrecision
  let C := J.columns
  let E := J.lowerTimeDenominator
  let T := J.upperTime
  let k := J.frozenPiClock
  let N := J.eulerPanels
  let A := J.meshDemand
  let s := J.characterPrecision
  let c := J.characterClock
  let b := compactIndex a h D j B
  let cutDemand := num 4*gridDemand C P
  let F := (T*eulerLipschitz h E T k)*unit (TwistThetaFineGammaFactor.referencePrecision a)
  let productCost := productError (num 8) (num 3)*t
  have hK : Γ ⊢[PRAAx] le one K := mesh_factor_positive t (coefficientCutoff t) ht
  have demandPositive : Γ ⊢[PRAAx] le one productCost := by
    ipra_pos with [ht] using [productCost, productError]
  have hP : Γ ⊢[PRAAx] le two P := Common.succ_le_succ demandPositive
  have productPay : Γ ⊢[PRAAx] le productCost (num 9*P) := by
    have step : Γ ⊢[PRAAx] le productCost P := le_succ_self productCost
    exact le_trans step (by ipra_le!)
  have gammaAccuracy : Γ ⊢[PRAAx] le P (unit a) := (binary_length_correct P).andE₁
  have hColumns : Γ ⊢[PRAAx] le (tailScale P*tailScale P) C := reciprocal_columns_paid t P
  have hC : Γ ⊢[PRAAx] le one C :=
    le_trans (by ipra_pos using [tailScale]) hColumns
  have hE : Γ ⊢[PRAAx] le two E := le_trans (le_add_right two cutDemand) (le_add_right _ _)
  have hE₁ := le_trans (le_succ_self (Γ := Γ) one) hE
  have hT : Γ ⊢[PRAAx] le (num 16) T :=
    le_trans (le_add_right (num 16) cutDemand) (le_add_right _ _)
  have hT₁ := le_trans (by ipra_pos : Γ ⊢[PRAAx] le one (num 16)) hT
  have head : Γ ⊢[PRAAx] le cutDemand E :=
    le_trans (le_add_left cutDemand two) (le_add_right _ _)
  have tail : Γ ⊢[PRAAx] le cutDemand T :=
    le_trans (le_add_left cutDemand (num 16)) (le_add_right _ _)
  have gammaE : Γ ⊢[PRAAx] le (timeDenominator b (num 4) (radius h)) E := le_add_left _ _
  have gammaT : Γ ⊢[PRAAx] le (top b (num 4) (radius h)) T := le_add_left _ _
  have gammaPi : Γ ⊢[PRAAx] le (frozenPiClock a h D j E T z B) k := le_refl k
  have hN : Γ ⊢[PRAAx] le one N := GaussianCompactRiemannName.mesh_positive _ _ _
  have hR : Γ ⊢[PRAAx] le one R := detector_refinement_positive C E A N hE₁ hN
  have read : Γ ⊢[PRAAx] V ≐ t*(K*R) :=
    (common_denominator C E t K A N).eqTrans (mul_assoc t K R)
  have meshPaid : Γ ⊢[PRAAx] le (meshDemand C P (radius h) E T z) A := le_add_right _ F
  have gammaPaid : Γ ⊢[PRAAx] le F A := le_add_left F _
  let gridClock := commonClock C P (radius h) E T V
  let gammaClock := TwistThetaOrdinaryRightGammaFactor.phaseClock a h E T
  have clock : Γ ⊢[PRAAx] le gridClock r :=
    le_trans (le_add_right gridClock gammaClock) (le_add_right _ rowFloor)
  have gammaPhase : Γ ⊢[PRAAx] le gammaClock r :=
    le_trans (le_add_left gammaClock gridClock) (le_add_right _ rowFloor)
  have late : Γ ⊢[PRAAx] le (phaseClock (succ s)) c :=
    le_trans (le_add_right (phaseClock (succ s)) (phaseClock r)) (le_add_right _ phaseFloor)
  have phase : Γ ⊢[PRAAx] le (phaseClock r) c :=
    le_trans (le_add_left (phaseClock r) (phaseClock (succ s))) (le_add_right _ phaseFloor)
  let originCost := two*V*rowError
  have funding : Γ ⊢[PRAAx] le (originCost+num 7) (unit s) := (binary_length_correct _).andE₁
  have originPaid := le_trans (le_add_right originCost (num 7)) funding
  have amplitude := le_trans (le_trans (le_add_left (num 7) originCost) funding)
    (GaussianExponentialReference.unit_monotone (le_succ_self s))
  have hH : Γ ⊢[PRAAx] le (T*V) (S+H) := le_add_left _ _
  have room := le_trans (mul_le_mul_right V hT) hH
  have complete := ordinary_scheduled_right Q o c s (S+H) C E T t K A d z r a h D k P t B
    hQ ho hd odd late phase amplitude hD hB hE hT₁ ht hK hP ht hColumns head tail gammaE gammaT
    gammaPi gammaPhase gammaAccuracy meshPaid gammaPaid productPay hH clock
  ipra_rcases complete as ⟨product, norm, floor⟩
  ipra_split!
  · exact read
  · exact hR
  · exact room
  · exact le_add_left rowFloor _
  · exact le_add_left phaseFloor _
  · exact detector_cut Q o c s H C d t K R V r z D G B hQ ho late hC ht hK hR hD read originPaid norm product
  · exact floor

#print axioms scheduled_detector_comparison

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryRightMeshSchedule
