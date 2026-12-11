import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryRightGammaFactor
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaRightScheduledGammaCap
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaRightScheduledProduct

/-! Assemble the ordinary right-edge comparison, the grid norm bounds,
and the Gamma floor on one original finite mesh. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryScheduledRight

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open GaussianCoefficientNameBounds (unit)
open GaussianGammaIntegralCutoffs (top)
open GaussianRationalDistanceOrder (distance_radius_mono_den)
open GaussianRationalHorner (qmul)
open GaussianRationalLowerBounds (lower)
open GaussianRationalMetric (bounded distanceBounded)
open GeneratedExponentTables (count)
open TwistChoiceCount (gammaExponent)
open TwistThetaCharacterAmplitudes (rawCharacterBody rawMobiusCharacterBody)
open TwistThetaCoefficientPhaseTransfer (nativeData)
open TwistThetaCommonChartMesh (rightMesh right_mesh_paid right_mesh_euler_multiple)
open TwistThetaGammaFrozenCompact (timeDenominator)
open TwistThetaGammaStripChart (radius factorHeight)
open TwistThetaNativeReciprocalSchedule (tailScale)
open TwistThetaOrdinaryRightGammaChart (phaseShift phase_shift_real phase_source)
open TwistThetaOrdinaryRightGammaFactor (compactIndex eulerLipschitz eulerMesh factorObservation
  frozenPiClock ordinary_compact_factor)
open TwistThetaRetainedPrimitiveData (thetaParity theta_parity_le_one)
open TwistThetaRightCommonInterval (fineStart)
open TwistThetaRightCutoffPayment (gridDemand)
open TwistThetaRightGridSchedule (meshDemand commonClock)
open TwistThetaRightOriginGrid (originGrid)
open TwistThetaRightPhase (gridPhase gridData)
open TwistThetaRightProductAssembly (productError)
open TwistThetaRightScheduledGammaCap (scheduled_gamma_cap)
open TwistThetaRightScheduledGridCap (scheduled_grid_caps)
open TwistThetaRightScheduledProduct (scheduled_right_product)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Both original finite grids and the product target use one ordinary chart.
The frozen Pi clock is independent of the final mesh and row clocks. -/
theorem ordinary_scheduled_right (Q o c s H C E T t K A d z r a h D k P U : PTm n) (B : ZT n)
    (hQ : Γ ⊢[PRAAx] Q ≐ succ (pred Q)) (ho : Γ ⊢[PRAAx] lt o (count Q))
    (hd : Γ ⊢[PRAAx] Primes.prime d) (odd : Γ ⊢[PRAAx] par d ≐ one)
    (late : Γ ⊢[PRAAx] le (RetainedCharacterDyadicRadius.phaseClock (succ s)) c)
    (phase : Γ ⊢[PRAAx] le (RetainedCharacterDyadicRadius.phaseClock r) c)
    (amplitude : Γ ⊢[PRAAx] le (num 7) (unit (succ s)))
    (hD : Γ ⊢[PRAAx] le one D) (hB : Γ ⊢[PRAAx] le (zabs B) (h*D))
    (hE : Γ ⊢[PRAAx] le two E) (hT : Γ ⊢[PRAAx] le one T)
    (ht : Γ ⊢[PRAAx] le one t) (hK : Γ ⊢[PRAAx] le one K)
    (hP : Γ ⊢[PRAAx] le two P) (hU : Γ ⊢[PRAAx] le one U)
    (hC : Γ ⊢[PRAAx] le (tailScale P*tailScale P) C)
    (head : Γ ⊢[PRAAx] le (num 4*gridDemand C P) E)
    (tail : Γ ⊢[PRAAx] le (num 4*gridDemand C P) T)
    (gammaE : Γ ⊢[PRAAx] le (timeDenominator (compactIndex a h D (thetaParity Q o) B) (num 4) (radius h)) E)
    (gammaT : Γ ⊢[PRAAx] le (top (compactIndex a h D (thetaParity Q o) B) (num 4) (radius h)) T)
    (gammaPi : Γ ⊢[PRAAx] le (frozenPiClock a h D (thetaParity Q o) E T z B) k)
    (gammaPhase : Γ ⊢[PRAAx] le (TwistThetaOrdinaryRightGammaFactor.phaseClock a h E T) r)
    (gammaAccuracy : Γ ⊢[PRAAx] le P (unit a))
    (meshDemandPaid : Γ ⊢[PRAAx] le (meshDemand C P (radius h) E T z) A)
    (gammaDemandPaid : Γ ⊢[PRAAx] le ((T*eulerLipschitz h E T k)*unit
      (TwistThetaFineGammaFactor.referencePrecision a)) A)
    (productPay : Γ ⊢[PRAAx] le (productError (num 8) (num 3)*U) (num 9*P)) :
    let N := eulerMesh a h E T k
    let W := rightMesh t K A N
    let V := E*fineStart C W
    let j := thetaParity Q o
    let x := nativeData Q o c s
    let w := phaseShift D B
    let y := gridData r w D V
    let G := factorObservation a h D j B
    let L := originGrid rawCharacterBody gridPhase H C d V j r x z y
    let I := originGrid rawMobiusCharacterBody gridPhase H C d V j r x z y
    (Γ ⊢[PRAAx] le (T*V) H) →
    (Γ ⊢[PRAAx] le (commonClock C P (radius h) E T V) r) →
    (Γ ⊢[PRAAx] distanceBounded (qmul L I) (qmul G G) (num 9) U ⋏
      bounded L (num 4) one ⋏ lower G one (pw two (gammaExponent (factorHeight h)))) := by
  intro N W V j x w y G L I hH clock
  let m := two*(t*K)*succ A
  have hN : Γ ⊢[PRAAx] le one N := GaussianCompactRiemannName.mesh_positive _ _ _
  have hm : Γ ⊢[PRAAx] le one m := by ipra_pos with [ht, hK] using [m]
  ipra_rcases (right_mesh_paid t K A N ht hK hN) as ⟨demand, hW⟩
  have hE₁ := le_trans (le_succ_self (Γ := Γ) one) hE
  have hP₁ := le_trans (le_succ_self (Γ := Γ) one) hP
  have hRV : Γ ⊢[PRAAx] le V H :=
    le_trans (le_congr (one_mul V) (.eqRefl _) (mul_le_mul_right V hT)) hH
  have hCount : Γ ⊢[PRAAx] le one C :=
    le_trans (by ipra_pos using [tailScale]) hC
  have hj := theta_parity_le_one (Γ := Γ) Q o
  have hw := phase_shift_real (Γ := Γ) D B
  have hs := phase_source h D E B hD hE₁ hB
  have mesh := le_trans meshDemandPaid demand
  have gamma := ordinary_compact_factor a h D j C W E T k r r m z B hD hB hj gammaE gammaT
    gammaPi gammaPhase gammaPhase hm (right_mesh_euler_multiple t K A N) (le_trans gammaDemandPaid demand)
  ipra_rcases gamma as ⟨gammaClose, gammaFloor⟩
  have closeP := distance_radius_mono_den hP₁ gammaAccuracy gammaClose
  have norm := scheduled_gamma_cap H C E T t K A N j z r w D (radius h) P G
    hCount hE hT ht hK hN hD hj hw hs hP head tail hH mesh clock closeP
  have grids := scheduled_grid_caps Q o c s H C E t K A N d r z r w D
    hQ ho late amplitude hCount hE₁ ht hK hN hD hw hRV
  ipra_split!
  · exact scheduled_right_product Q o c s H C W E T d z r w D (radius h) G (num 3) P U
      hQ ho hd odd late phase hW hE hT hH hs hw head tail mesh clock hP₁ hU hC closeP norm productPay
  · exact grids.andE₁
  · exact gammaFloor

#print axioms ordinary_scheduled_right

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryScheduledRight
