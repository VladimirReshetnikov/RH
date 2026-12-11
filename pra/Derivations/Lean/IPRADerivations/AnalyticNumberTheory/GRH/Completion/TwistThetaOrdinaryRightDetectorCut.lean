import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryRightSuffix
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryLiteralRightGrid
import IPRADerivations.Core.RewriteTactics

/-! Preserve the first detector point in the right-edge Möbius suffix. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryRightDetectorCut

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit)
open GaussianRationalFiniteSum (subst_sum)
open GaussianRationalHorner (qmul positive_product subst_qmul)
open GaussianRationalMetric (bounded distanceBounded)
open GeneratedExponentTables (count)
open RetainedCharacterDyadicRadius (phaseClock)
open TwistThetaCharacterAmplitudes (rawCharacterBody rawMobiusCharacterBody)
open TwistThetaCoefficientPhaseTransfer (nativeData rowError)
open TwistThetaOrdinaryAmplitudes (plainBody mobiusBody)
open TwistThetaOrdinaryLiteralRightGrid (literal_right_suffix_sharp)
open TwistThetaOrdinaryRightGammaChart (phaseShift phase_shift_real)
open TwistThetaOrdinaryRightSuffix (ordinary_right_suffix)
open TwistThetaRetainedPrimitiveData (thetaParity)
open TwistThetaRightMollifierCut (mollifierGrid)
open TwistThetaRightOriginGrid (originGrid subst_gridData)
open TwistThetaRightPhase (gridPhase gridData)

variable {n : ℕ} {Γ : List (Fm PTm n)}

ipra_subst originGrid [subst_gridData, subst_sum]
ipra_subst mollifierGrid [subst_gridData, subst_sum]

/-- Transfer the native cut to a detector refinement with exactly the same
time denominator. The address preceding the mesh numerator is the first
sample kept, since the origin grid uses positive endpoints. -/
theorem detector_cut (Q o c s H C d T K R V r z D G : PTm n) (B : ZT n)
    (hQ : Γ ⊢[PRAAx] Q ≐ succ (pred Q)) (ho : Γ ⊢[PRAAx] lt o (count Q))
    (late : Γ ⊢[PRAAx] le (phaseClock (succ s)) c) (hC : Γ ⊢[PRAAx] le one C)
    (hT : Γ ⊢[PRAAx] le one T) (hK : Γ ⊢[PRAAx] le one K)
    (hR : Γ ⊢[PRAAx] le one R) (hD : Γ ⊢[PRAAx] le one D)
    (read : Γ ⊢[PRAAx] V ≐ T*(K*R)) (clock : Γ ⊢[PRAAx] le (two*V*rowError) (unit s)) :
    let S := pred (K*R)
    let j := thetaParity Q o
    let x := nativeData Q o c s
    let y := gridData r (phaseShift D B) D V
    let F := originGrid rawCharacterBody gridPhase (S+H) C d V j r x z y
    let M := originGrid rawMobiusCharacterBody gridPhase (S+H) C d V j r x z y
    let tail := mollifierGrid rawMobiusCharacterBody gridPhase S H C d V j r x z y
    (Γ ⊢[PRAAx] bounded F (num 4) one) →
    (Γ ⊢[PRAAx] distanceBounded (qmul F M) (qmul G G) (num 9) T) →
    (Γ ⊢[PRAAx] distanceBounded (qmul F tail) (qmul G G) (num 25) T) := by
  intro S j x y F M tail cap comparison
  have hKR := positive_product K R hK hR
  have short : Γ ⊢[PRAAx] le S (K*R) :=
    le_congr (.eqRefl S) (Common.pos_of_one_le hKR).eqSymm (le_succ_self S)
  dsimp only [F, M, tail, y] at cap comparison ⊢
  ipra_rw [read] at clock
  ipra_rw [read] at cap using [subst_originGrid, TwistThetaRightPhase.subst_gridData]
  ipra_rw [read] at comparison using [subst_qmul, subst_originGrid, TwistThetaRightPhase.subst_gridData]
  ipra_rw [read] using [subst_qmul, subst_originGrid, subst_mollifierGrid,
    TwistThetaRightPhase.subst_gridData]
  exact ordinary_right_suffix Q o c s S (K*R) H C d T r z D G B
    hQ ho late hC hT hKR hD short clock cap comparison

#print axioms detector_cut

/-- The same exact cut for the literal principal and ordinary Möbius
bodies preserves the sharper radius from the unit coefficient bound. -/
theorem literal_detector_cut (H C d T K R V r z D G : PTm n) (B : ZT n)
    (hC : Γ ⊢[PRAAx] le one C) (hT : Γ ⊢[PRAAx] le one T)
    (hK : Γ ⊢[PRAAx] le one K) (hR : Γ ⊢[PRAAx] le one R) (hD : Γ ⊢[PRAAx] le one D)
    (read : Γ ⊢[PRAAx] V ≐ T*(K*R)) :
    let S := pred (K*R)
    let y := gridData r (phaseShift D B) D V
    let F := originGrid plainBody gridPhase (S+H) C d V one r zero z y
    let M := originGrid mobiusBody gridPhase (S+H) C d V one r zero z y
    let tail := mollifierGrid mobiusBody gridPhase S H C d V one r zero z y
    (Γ ⊢[PRAAx] bounded F (num 4) one) →
    (Γ ⊢[PRAAx] distanceBounded (qmul F M) (qmul G G) (num 9) T) →
    (Γ ⊢[PRAAx] distanceBounded (qmul F tail) (qmul G G) (num 21) T) := by
  intro S y F M tail cap comparison
  have hKR := positive_product K R hK hR
  have short : Γ ⊢[PRAAx] le S (K*R) :=
    le_congr (.eqRefl S) (Common.pos_of_one_le hKR).eqSymm (le_succ_self S)
  dsimp only [F, M, tail, y] at cap comparison ⊢
  ipra_rw [read] at cap using [subst_originGrid, TwistThetaRightPhase.subst_gridData]
  ipra_rw [read] at comparison using [subst_qmul, subst_originGrid, TwistThetaRightPhase.subst_gridData]
  ipra_rw [read] using [subst_qmul, subst_originGrid, subst_mollifierGrid,
    TwistThetaRightPhase.subst_gridData]
  exact literal_right_suffix_sharp S (K*R) H C d T r z D (phaseShift D B) G
    hC hT hKR hD short (phase_shift_real D B) cap comparison

#print axioms literal_detector_cut

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryRightDetectorCut
