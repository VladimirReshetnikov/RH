import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaCommonOriginCut
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryRightGammaChart
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaRightPhase

/-! The ordinary right product after the short native Möbius cut. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryRightSuffix

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit)
open GaussianRationalHorner (qmul positive_product)
open GaussianRationalMetric (bounded distanceBounded)
open GeneratedExponentTables (count)
open RetainedCharacterDyadicRadius (phaseClock)
open TwistThetaCharacterAmplitudes (rawCharacterBody rawMobiusCharacterBody)
open TwistThetaCoefficientPhaseTransfer (nativeData rowError)
open TwistThetaCommonOriginCut (native_mobius_short_cut_error)
open TwistThetaOrdinaryRightGammaChart (phaseShift phase_shift_real)
open TwistThetaRetainedPrimitiveData (thetaParity)
open TwistThetaRightMollifierCut (mollifierGrid right_product_bound)
open TwistThetaRightOriginGrid (originGrid)
open TwistThetaRightPhase (gridPhase gridData grid_phase_units)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Delete at most the first 1/T of the original positive-endpoint grid.
The remaining native suffix compares to the same Gamma square within 25/T. -/
theorem ordinary_right_suffix (Q o c s S K H C d T r z D G : PTm n) (B : ZT n)
    (hQ : Γ ⊢[PRAAx] Q ≐ succ (pred Q)) (ho : Γ ⊢[PRAAx] lt o (count Q))
    (late : Γ ⊢[PRAAx] le (phaseClock (succ s)) c) (hC : Γ ⊢[PRAAx] le one C)
    (hT : Γ ⊢[PRAAx] le one T) (hK : Γ ⊢[PRAAx] le one K) (hD : Γ ⊢[PRAAx] le one D)
    (short : Γ ⊢[PRAAx] le S K) (clock : Γ ⊢[PRAAx] le (two*(T*K)*rowError) (unit s)) :
    let V := T*K
    let j := thetaParity Q o
    let x := nativeData Q o c s
    let y := gridData r (phaseShift D B) D V
    let F := originGrid rawCharacterBody gridPhase (S+H) C d V j r x z y
    let M := originGrid rawMobiusCharacterBody gridPhase (S+H) C d V j r x z y
    let tail := mollifierGrid rawMobiusCharacterBody gridPhase S H C d V j r x z y
    (Γ ⊢[PRAAx] bounded F (num 4) one) →
    (Γ ⊢[PRAAx] distanceBounded (qmul F M) (qmul G G) (num 9) T) →
    (Γ ⊢[PRAAx] distanceBounded (qmul F tail) (qmul G G) (num 25) T) := by
  intro V j x y F M tail cap comparison
  have phases := grid_phase_units r (phaseShift D B) D V K hD (positive_product T K hT hK)
    (phase_shift_real D B)
  have cut := native_mobius_short_cut_error gridPhase Q o c s S K H C d T r z y
    hQ ho late hC hT hK short clock phases
  exact right_product_bound F M tail G T hT cap cut comparison

#print axioms ordinary_right_suffix

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryRightSuffix
