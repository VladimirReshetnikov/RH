import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryRightGammaFactor
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaRightScheduledProduct
import IPRADerivations.Analysis.RationalArithmetic.Distances.GaussianRationalDistanceOrder
import IPRADerivations.Core.LogicTactics
import IPRADerivations.Core.OrderTactics

/-! The finite right-edge product uses the same ordinary Gamma observation
as the quantitative lower bound, at the rational chart point 2+iB/D. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryRightProduct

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
open TwistThetaRightScheduledProduct (scheduled_right_product)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The ordinary right-edge product compares to the square of the native
Gamma factor with radius 9/U. The same factor satisfies the strip norm floor.
The frozen Pi clock can be fixed before selecting the mesh and row clock. -/
theorem ordinary_right_product (Q o c s H C W E T d z r a h D m M P U : PTm n) (B : ZT n) {k : PTm n}
    (hQ : Γ ⊢[PRAAx] Q ≐ succ (pred Q)) (ho : Γ ⊢[PRAAx] lt o (count Q))
    (hd : Γ ⊢[PRAAx] Primes.prime d) (odd : Γ ⊢[PRAAx] par d ≐ one)
    (late : Γ ⊢[PRAAx] le (RetainedCharacterDyadicRadius.phaseClock (succ s)) c)
    (phase : Γ ⊢[PRAAx] le (RetainedCharacterDyadicRadius.phaseClock r) c)
    (hD : Γ ⊢[PRAAx] le one D) (hB : Γ ⊢[PRAAx] le (zabs B) (h*D))
    (hE : Γ ⊢[PRAAx] le two E) (hT : Γ ⊢[PRAAx] le one T)
    (hH : Γ ⊢[PRAAx] le (T*(E*fineStart C W)) H)
    (head : Γ ⊢[PRAAx] le (num 4*gridDemand C P) E)
    (tail : Γ ⊢[PRAAx] le (num 4*gridDemand C P) T)
    (mesh : Γ ⊢[PRAAx] le (meshDemand C P (radius h) E T z) W)
    (clock : Γ ⊢[PRAAx] le (commonClock C P (radius h) E T (E*fineStart C W)) r)
    (hP : Γ ⊢[PRAAx] le one P) (hU : Γ ⊢[PRAAx] le one U)
    (hC : Γ ⊢[PRAAx] le (tailScale P*tailScale P) C)
    (gammaE : Γ ⊢[PRAAx] le (timeDenominator (compactIndex a h D (thetaParity Q o) B) (num 4) (radius h)) E)
    (gammaT : Γ ⊢[PRAAx] le (top (compactIndex a h D (thetaParity Q o) B) (num 4) (radius h)) T)
    (gammaPi : Γ ⊢[PRAAx] le (frozenPiClock a h D (thetaParity Q o) E T z B) k)
    (gammaPhase : Γ ⊢[PRAAx] le (TwistThetaOrdinaryRightGammaFactor.phaseClock a h E T) r)
    (hm : Γ ⊢[PRAAx] le one m) (gammaMesh : Γ ⊢[PRAAx] W ≐ m*eulerMesh a h E T k)
    (gammaMeshPay : Γ ⊢[PRAAx] le ((T*eulerLipschitz h E T k)*unit
      (TwistThetaFineGammaFactor.referencePrecision a)) W)
    (gammaAccuracy : Γ ⊢[PRAAx] le P (unit a))
    (gammaCap : Γ ⊢[PRAAx] bounded (factorObservation a h D (thetaParity Q o) B) M one)
    (productPay : Γ ⊢[PRAAx] le (productError (num 8) M*U) (num 9*P)) :
    let V := E*fineStart C W
    let j := thetaParity Q o
    let x := nativeData Q o c s
    let y := gridData r (phaseShift D B) D V
    let G := factorObservation a h D j B
    Γ ⊢[PRAAx]
      distanceBounded
        (qmul (originGrid rawCharacterBody gridPhase H C d V j r x z y)
          (originGrid rawMobiusCharacterBody gridPhase H C d V j r x z y)) (qmul G G) (num 9) U ⋏
      lower G one (pw two (gammaExponent (factorHeight h))) := by
  have hW : Γ ⊢[PRAAx] le one W := by
    have hCpos : Γ ⊢[PRAAx] le one C :=
      le_trans (by ipra_pos using [tailScale]) hC
    exact le_trans (by ipra_le! with [hCpos] using [meshDemand]) mesh
  have gamma := ordinary_compact_factor a h D (thetaParity Q o) C W E T k r r m z B
    hD hB (theta_parity_le_one Q o) gammaE gammaT gammaPi gammaPhase gammaPhase hm gammaMesh gammaMeshPay
  ipra_rcases gamma as ⟨gammaClose, gammaFloor⟩
  ipra_split
  · exact scheduled_right_product Q o c s H C W E T d z r (phaseShift D B) D (radius h) _ M P U
      hQ ho hd odd late phase hW hE hT hH (phase_source h D E B hD (le_trans (le_succ_self one) hE) hB)
      (phase_shift_real D B) head tail mesh clock hP hU hC
      (distance_radius_mono_den hP gammaAccuracy gammaClose) gammaCap productPay
  · exact gammaFloor

#print axioms ordinary_right_product

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryRightProduct
