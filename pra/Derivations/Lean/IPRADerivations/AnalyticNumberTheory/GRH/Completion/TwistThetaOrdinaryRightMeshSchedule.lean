import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryRightDetectorCut
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryScheduledRight
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaCommonChartSchedule
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryLiteralRightGrid
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryLiteralRightProduct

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
open GaussianRationalDistanceOrder (distance_radius_mono_den)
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
open TwistThetaOrdinaryRightDetectorCut (literal_detector_cut)
open TwistThetaOrdinaryAmplitudes (plainBody mobiusBody)
open TwistThetaOrdinaryLiteralRightGrid (literal_grid_caps)
open TwistThetaOrdinaryLiteralRightProduct (literal_scheduled_product)
open TwistThetaOrdinaryRightGammaChart (phaseShift phase_shift_real phase_source)
open TwistThetaOrdinaryRightGammaFactor (compactIndex eulerLipschitz eulerMesh factorObservation frozenPiClock
  ordinary_compact_factor)
open TwistThetaOrdinaryScheduledRight (ordinary_scheduled_right)
open TwistThetaRetainedPrimitiveData (thetaParity)
open TwistThetaRightCommonInterval (fineStart)
open TwistThetaRightCutoffPayment (gridDemand)
open TwistThetaRightGridSchedule (meshDemand commonClock)
open TwistThetaRightMollifierCut (mollifierGrid)
open TwistThetaRightOriginGrid (originGrid)
open TwistThetaRightPhase (gridPhase gridData)
open TwistThetaRightProductAssembly (productError)
open TwistThetaRightScheduledGammaCap (scheduled_gamma_cap)
open TwistThetaCommonChartMesh (right_mesh_paid right_mesh_euler_multiple)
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

def accuracyDenominator (t : PTm n) : PTm n := succ (productError (num 8) (num 3)*t)

def cutoffDemand (t : PTm n) : PTm n :=
  let P := accuracyDenominator t
  num 4*gridDemand (columns t P) P

/-- The detector mesh and observation clocks depend on the supplied
compact window and frozen Pi clock. They do not use the vertex. -/
def scheduleOnWindow (t z h E T k rowFloor phaseFloor : PTm n) : Schedule n :=
  let P := accuracyDenominator t
  let a := binaryLength P
  let C := columns t P
  let K := meshFactor t (coefficientCutoff t)
  let R := radius h
  let N := eulerMesh a h E T k
  let A := meshDemand C P R E T z+(T*eulerLipschitz h E T k)*unit (TwistThetaFineGammaFactor.referencePrecision a)
  let W := rightMesh t K A N
  let V := E*fineStart C W
  let r := commonClock C P R E T V+TwistThetaOrdinaryRightGammaFactor.phaseClock a h E T+rowFloor
  let s := binaryLength (two*V*rowError+num 7)
  let c := phaseClock (succ s)+phaseClock r+phaseFloor
  ⟨P, a, C, E, T, k, N, A, detectorRefinement C E A N, V, r, s, c⟩

def scheduleForParity (j t z h D rowFloor phaseFloor : PTm n) (B : ZT n) : Schedule n :=
  let a := binaryLength (accuracyDenominator t)
  let R := radius h
  let b := compactIndex a h D j B
  let E := two+cutoffDemand t+timeDenominator b (num 4) R
  let T := num 16+cutoffDemand t+top b (num 4) R
  let k := frozenPiClock a h D j E T z B
  scheduleOnWindow t z h E T k rowFloor phaseFloor

def schedule (Q o t z h D rowFloor phaseFloor : PTm n) (B : ZT n) : Schedule n :=
  scheduleForParity (thetaParity Q o) t z h D rowFloor phaseFloor B

private theorem reciprocal_payments (t : PTm n) (ht : Γ ⊢[PRAAx] le one t) :
    let P := accuracyDenominator t
    Γ ⊢[PRAAx] le two P ⋏ le (productError (num 8) (num 3)*t) (num 9*P) ⋏
      le P (unit (binaryLength P)) ⋏ le (tailScale P*tailScale P) (columns t P) := by
  intro P
  let cost := productError (num 8) (num 3)*t
  have positive : Γ ⊢[PRAAx] le one cost := by ipra_pos with [ht] using [cost, productError]
  have pay : Γ ⊢[PRAAx] le cost (num 9*P) := by
    have step : Γ ⊢[PRAAx] le cost P := le_succ_self cost
    exact le_trans step (by ipra_le!)
  exact .andI (Common.succ_le_succ positive)
    (.andI pay (.andI (binary_length_correct P).andE₁ (reciprocal_columns_paid t P)))

private theorem accuracy_and_cutoffs (j t z h D rowFloor phaseFloor : PTm n) (B : ZT n)
    (ht : Γ ⊢[PRAAx] le one t) :
    let J := scheduleForParity j t z h D rowFloor phaseFloor B
    let P := J.accuracyDenominator
    let E := J.lowerTimeDenominator
    let T := J.upperTime
    let b := compactIndex J.gammaPrecision h D j B
    let X := num 4*gridDemand J.columns P
    Γ ⊢[PRAAx] le two P ⋏ le (productError (num 8) (num 3)*t) (num 9*P) ⋏
      le P (unit J.gammaPrecision) ⋏ le (tailScale P*tailScale P) J.columns ⋏
      le two E ⋏ le (num 16) T ⋏ le X E ⋏ le X T ⋏
      le (timeDenominator b (num 4) (radius h)) E ⋏ le (top b (num 4) (radius h)) T := by
  intro J P E T b X
  ipra_rcases (reciprocal_payments t ht) as ⟨hP, pay, prec, hC⟩
  ipra_split!
  · exact hP
  · exact pay
  · exact prec
  · exact hC
  · exact le_trans (le_add_right two X) (le_add_right _ _)
  · exact le_trans (le_add_right (num 16) X) (le_add_right _ _)
  · exact le_trans (le_add_left X two) (le_add_right _ _)
  · exact le_trans (le_add_left X (num 16)) (le_add_right _ _)
  · exact le_add_left _ _
  · exact le_add_left _ _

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
  let F := (T*eulerLipschitz h E T k)*unit (TwistThetaFineGammaFactor.referencePrecision a)
  have hK : Γ ⊢[PRAAx] le one K := mesh_factor_positive t (coefficientCutoff t) ht
  have paid := accuracy_and_cutoffs j t z h D rowFloor phaseFloor B ht
  ipra_rcases paid as ⟨hP, productPay, gammaAccuracy, hColumns, hE, hT, head, tail, gammaE, gammaT⟩
  have hC : Γ ⊢[PRAAx] le one C :=
    le_trans (by ipra_pos using [tailScale]) hColumns
  have hE₁ := le_trans (le_succ_self (Γ := Γ) one) hE
  have hT₁ := le_trans (by ipra_pos : Γ ⊢[PRAAx] le one (num 16)) hT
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

/-- On one paid compact window and frozen clock, the ordinary coefficient
bodies give the sharp right suffix comparison at the same Gamma sample. -/
theorem literal_detector_comparison_on_window (d t z h D E T k rowFloor : PTm n) (B : ZT n)
    (hd : Γ ⊢[PRAAx] Primes.prime d) (odd : Γ ⊢[PRAAx] par d ≐ one)
    (ht : Γ ⊢[PRAAx] le one t) (hD : Γ ⊢[PRAAx] le one D)
    (hB : Γ ⊢[PRAAx] le (zabs B) (h*D))
    (hE : Γ ⊢[PRAAx] le two E) (hT : Γ ⊢[PRAAx] le (num 16) T)
    (head : Γ ⊢[PRAAx] le (cutoffDemand t) E) (tail : Γ ⊢[PRAAx] le (cutoffDemand t) T) :
    let a := binaryLength (accuracyDenominator t)
    let b := compactIndex a h D one B
    let J := scheduleOnWindow t z h E T k rowFloor zero
    let K := meshFactor t (coefficientCutoff t)
    let R := J.detectorRefinement
    let V := J.timeDenominator
    let S := pred (K*R)
    let H := J.upperTime*V
    let r := J.rowClock
    let y := gridData r (phaseShift D B) D V
    let F := originGrid plainBody gridPhase (S+H) J.columns d V one r zero z y
    let M := mollifierGrid mobiusBody gridPhase S H J.columns d V one r zero z y
    let G := factorObservation J.gammaPrecision h D one B
    (Γ ⊢[PRAAx] le (timeDenominator b (num 4) (radius h)) E) →
    (Γ ⊢[PRAAx] le (top b (num 4) (radius h)) T) →
    (Γ ⊢[PRAAx] le (frozenPiClock a h D one E T z B) k) →
    (Γ ⊢[PRAAx] (V ≐ t*(K*R)) ⋏ le one R ⋏ le (num 16*V) (S+H) ⋏
      le rowFloor r ⋏ bounded F (num 4) one ⋏
      distanceBounded (qmul F M) (qmul G G) (num 21) t ⋏
      lower G one (pw two (gammaExponent (factorHeight h)))) := by
  intro a b J K R V S H r y F M G gammaE gammaT gammaPi
  let P := J.accuracyDenominator
  let C := J.columns
  let N := J.eulerPanels
  let A := J.meshDemand
  let W := rightMesh t K A N
  let m := two*(t*K)*succ A
  let w := phaseShift D B
  let demand := meshDemand C P (radius h) E T z
  let correction := (T*eulerLipschitz h E T k)*unit (TwistThetaFineGammaFactor.referencePrecision a)
  ipra_rcases (reciprocal_payments t ht) as ⟨hP, productPay, gammaAccuracy, hColumns⟩
  have hK : Γ ⊢[PRAAx] le one K := mesh_factor_positive t (coefficientCutoff t) ht
  have hN : Γ ⊢[PRAAx] le one N := GaussianCompactRiemannName.mesh_positive _ _ _
  have hm : Γ ⊢[PRAAx] le one m := by ipra_pos with [ht, hK] using [m]
  ipra_rcases (right_mesh_paid t K A N ht hK hN) as ⟨meshSize, hW⟩
  have hC : Γ ⊢[PRAAx] le one C := le_trans (by ipra_pos using [tailScale]) hColumns
  have hE₁ := le_trans (le_succ_self (Γ := Γ) one) hE
  have hP₁ := le_trans (le_succ_self (Γ := Γ) one) hP
  have hT₁ := le_trans (by ipra_pos : Γ ⊢[PRAAx] le one (num 16)) hT
  have read : Γ ⊢[PRAAx] V ≐ t*(K*R) :=
    (common_denominator C E t K A N).eqTrans (mul_assoc t K R)
  have hR : Γ ⊢[PRAAx] le one R := detector_refinement_positive C E A N hE₁ hN
  have mesh : Γ ⊢[PRAAx] le demand W := le_trans (le_add_right demand correction) meshSize
  have eulerPaid : Γ ⊢[PRAAx] le correction W := le_trans (le_add_left correction demand) meshSize
  let gridClock := commonClock C P (radius h) E T V
  let gammaClock := TwistThetaOrdinaryRightGammaFactor.phaseClock a h E T
  have clock : Γ ⊢[PRAAx] le gridClock r :=
    le_trans (le_add_right gridClock gammaClock) (le_add_right _ rowFloor)
  have gammaPhase : Γ ⊢[PRAAx] le gammaClock r :=
    le_trans (le_add_left gammaClock gridClock) (le_add_right _ rowFloor)
  have hH : Γ ⊢[PRAAx] le (T*V) (S+H) := le_add_left _ _
  have hHV : Γ ⊢[PRAAx] le V (S+H) :=
    le_trans (le_congr (one_mul V) (.eqRefl _) (mul_le_mul_right V hT₁)) hH
  have hw := phase_shift_real (Γ := Γ) D B
  have hs := phase_source h D E B hD hE₁ hB
  have gamma := ordinary_compact_factor a h D one C W E T k r r m z B hD hB (le_refl one)
    gammaE gammaT gammaPi gammaPhase gammaPhase hm (right_mesh_euler_multiple t K A N) eulerPaid
  ipra_rcases gamma as ⟨gammaClose, gammaFloor⟩
  have closeP := distance_radius_mono_den hP₁ gammaAccuracy gammaClose
  have cap := scheduled_gamma_cap (S+H) C E T t K A N one z r w D (radius h) P G hC hE hT₁ ht hK hN
    hD (le_refl one) hw hs hP head tail hH mesh clock closeP
  have grids := literal_grid_caps (S+H) C E t K A N d r z r w D hC hE₁ ht hK hN hD hw hHV
  have full := literal_scheduled_product (S+H) C W E T d z r w D (radius h) G (num 3) P t
    hd odd hW hE hT₁ hH hs hw head tail mesh clock hP₁ ht hColumns closeP cap productPay
  ipra_split!
  · exact read
  · exact hR
  · exact le_trans (mul_le_mul_right V hT) hH
  · exact le_add_left rowFloor _
  · exact grids.andE₁
  · exact literal_detector_cut H C d t K R V r z D G B hC ht hK hR hD read grids.andE₁ full
  · exact gammaFloor

#print axioms literal_detector_comparison_on_window

/-- The local window can also be computed directly at a single right-edge
point. Use the window theorem when sharing one mesh across vertices. -/
theorem literal_scheduled_detector_comparison (d t z h D rowFloor : PTm n) (B : ZT n)
    (hd : Γ ⊢[PRAAx] Primes.prime d) (odd : Γ ⊢[PRAAx] par d ≐ one)
    (ht : Γ ⊢[PRAAx] le one t) (hD : Γ ⊢[PRAAx] le one D)
    (hB : Γ ⊢[PRAAx] le (zabs B) (h*D)) :
    let J := scheduleForParity one t z h D rowFloor zero B
    let K := meshFactor t (coefficientCutoff t)
    let R := J.detectorRefinement
    let V := J.timeDenominator
    let S := pred (K*R)
    let H := J.upperTime*V
    let r := J.rowClock
    let y := gridData r (phaseShift D B) D V
    let F := originGrid plainBody gridPhase (S+H) J.columns d V one r zero z y
    let M := mollifierGrid mobiusBody gridPhase S H J.columns d V one r zero z y
    let G := factorObservation J.gammaPrecision h D one B
    Γ ⊢[PRAAx] (V ≐ t*(K*R)) ⋏ le one R ⋏ le (num 16*V) (S+H) ⋏
      le rowFloor r ⋏ bounded F (num 4) one ⋏
      distanceBounded (qmul F M) (qmul G G) (num 21) t ⋏
      lower G one (pw two (gammaExponent (factorHeight h))) := by
  let J := scheduleForParity one t z h D rowFloor zero B
  ipra_rcases (accuracy_and_cutoffs one t z h D rowFloor zero B ht) as
    ⟨_, _, _, _, hE, hT, head, tail, gammaE, gammaT⟩
  exact literal_detector_comparison_on_window d t z h D J.lowerTimeDenominator J.upperTime J.frozenPiClock rowFloor
    B hd odd ht hD hB hE hT head tail gammaE gammaT (le_refl _)

#print axioms literal_scheduled_detector_comparison

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryRightMeshSchedule
