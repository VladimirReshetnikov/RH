import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaRightGridSchedule
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaRightNativeProduct

/-! The right-edge product with the computed finite grid and reciprocal payment. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRightScheduledProduct

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexLogarithmRemainder (re)
open GaussianGammaEulerHeadShift (shifted)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (bounded distanceBounded)
open GeneratedExponentTables (count)
open RetainedCharacterDyadicRadius (phaseClock)
open TwistThetaCharacterAmplitudes (rawCharacterBody rawMobiusCharacterBody)
open TwistThetaCoefficientPhaseTransfer (nativeData)
open TwistThetaNativeReciprocalSchedule (tailScale)
open TwistThetaRetainedPrimitiveData (thetaParity)
open TwistThetaRightCommonInterval (fineStart)
open TwistThetaRightCommonQuadrature (compactQuadrature)
open TwistThetaRightCutoffPayment (gridDemand)
open TwistThetaRightGridSchedule (meshDemand commonClock reciprocal_clock_paid native_mesh_guard scheduled_grid_payment)
open TwistThetaRightNativeProduct (native_right_product)
open TwistThetaRightOriginGrid (originGrid)
open TwistThetaRightPhase (gridPhase gridData)
open TwistThetaRightProductAssembly (productError)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- At the explicit common mesh and clock, the right boundary product
comparison reduces to the Gamma observation and its norm bound. -/
theorem scheduled_right_product (Q o c s H C W E T d z r w B R G M P U : PTm n)
    (hQ : Γ ⊢[PRAAx] Q ≐ succ (pred Q)) (ho : Γ ⊢[PRAAx] lt o (count Q))
    (hd : Γ ⊢[PRAAx] Primes.prime d) (odd : Γ ⊢[PRAAx] par d ≐ one)
    (late : Γ ⊢[PRAAx] le (phaseClock (succ s)) c)
    (hPhase : Γ ⊢[PRAAx] le (phaseClock r) c)
    (hW : Γ ⊢[PRAAx] le one W) (hE : Γ ⊢[PRAAx] le two E) (hT : Γ ⊢[PRAAx] le one T)
    (hH : Γ ⊢[PRAAx] le (T*(E*fineStart C W)) H)
    (hs : Γ ⊢[PRAAx] GaussianEulerExponentCompactBounds.source (shifted w B) R B E)
    (hw : Γ ⊢[PRAAx] ZT.eq (re w) (ZT.ofNat B))
    (head : Γ ⊢[PRAAx] le (num 4*gridDemand C P) E)
    (tail : Γ ⊢[PRAAx] le (num 4*gridDemand C P) T)
    (mesh : Γ ⊢[PRAAx] le (meshDemand C P R E T z) W)
    (clock : Γ ⊢[PRAAx] le (commonClock C P R E T (E*fineStart C W)) r)
    (hP : Γ ⊢[PRAAx] le one P) (hU : Γ ⊢[PRAAx] le one U)
    (hC : Γ ⊢[PRAAx] le (tailScale P*tailScale P) C)
    (gamma : Γ ⊢[PRAAx] distanceBounded
      (compactQuadrature C W E T (E*fineStart C W) (thetaParity Q o) r z r w B) G one P)
    (cap : Γ ⊢[PRAAx] bounded G M one)
    (productPay : Γ ⊢[PRAAx] le (productError (num 8) M*U) (num 9*P)) :
    let V := E*fineStart C W
    let j := thetaParity Q o
    let x := nativeData Q o c s
    let y := gridData r w B V
    Γ ⊢[PRAAx] distanceBounded
      (qmul (originGrid rawCharacterBody gridPhase H C d V j r x z y)
        (originGrid rawMobiusCharacterBody gridPhase H C d V j r x z y)) (qmul G G) (num 9) U :=
  native_right_product Q o c s H C W E T d r r z r r w B R G M P U
    hQ ho hd odd late hPhase hW hE hT hH hs hw (native_mesh_guard C P R E T W z mesh) hP hU hC
    (reciprocal_clock_paid C P R E T (E*fineStart C W) r clock) gamma cap
    (scheduled_grid_payment C P R E T W r z (le_trans (le_succ_self one) hE) head tail mesh clock)
    productPay

#print axioms scheduled_right_product

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRightScheduledProduct
