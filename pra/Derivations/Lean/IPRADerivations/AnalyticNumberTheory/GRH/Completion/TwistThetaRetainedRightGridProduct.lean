import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryLiteralRightGrid
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaRightGridPhaseTransfer
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryRightDetectorCut
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaRetainedPrimitiveData

/-! Use the detector's own unit amplitudes in the right Mellin grid
and truncate its native Möbius origin on the same mesh. -/

set_option autoImplicit false
set_option maxHeartbeats 450000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRetainedRightGridProduct

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexLogarithmRemainder (re)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianNameArithmetic (product_distance)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_symmetric distance_triangle_same)
open GaussianRationalHorner (qmul subst_qmul positive_product)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalRoundedPower (distance_mul_left)
open GeneratedExponentTables (count)
open RetainedCharacterDyadicRadius (phaseClock)
open TwistThetaCharacterAmplitudes (rawCharacterBody rawMobiusCharacterBody characterBody mobiusCharacterBody)
open TwistThetaCoefficientPhaseTransfer (nativeData rowError selected_phase_terms)
open TwistThetaOrdinaryLiteralRightGrid (radius_from_unit_amplitudes unit_short_cut_error)
open TwistThetaRetainedPrimitiveData (data thetaParity theta_parity_le_one selected_amplitudes)
open TwistThetaRightGridCap (grid_bound)
open TwistThetaRightGridPhaseTransfer (origin_grid_phase_distance)
open TwistThetaRightMollifierCut (mollifierGrid)
open TwistThetaRightOriginGrid (originGrid)
open TwistThetaRightPhase (gridPhase gridData grid_phase_units)
open TwistThetaRightTimeKernel (quadrature)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem normalized_full (Q o d c s Z H C V r z w B T G : PTm n)
    (hQ : Γ ⊢[PRAAx] Q ≐ succ (pred Q)) (ho : Γ ⊢[PRAAx] lt o (count Q))
    (hC : Γ ⊢[PRAAx] le one C) (hT : Γ ⊢[PRAAx] le one T)
    (late : Γ ⊢[PRAAx] le (phaseClock (succ s)) c)
    (paid : Γ ⊢[PRAAx] le (num 32*rowError*T) (unit s)) :
    let j := thetaParity Q o
    let wData := gridData r w B V
    let xf := data Q o s
    let xr := nativeData Q o c s
    let N := Z+H
    let F := originGrid characterBody gridPhase N C d V j r xf z wData
    let M := originGrid mobiusCharacterBody gridPhase N C d V j r xf z wData
    let Fr := originGrid rawCharacterBody gridPhase N C d V j r xr z wData
    let Mr := originGrid rawMobiusCharacterBody gridPhase N C d V j r xr z wData
    (Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift C) ⟶
      bounded (quadrature gridPhase (Syn.shift N) (var 0) (Syn.shift V) (Syn.shift j)
        (Syn.shift r) (Syn.shift z) (Syn.shift wData)) (num 7) (num 4*(succ (var 0)*succ (var 0))))) →
    (Γ ⊢[PRAAx] bounded Fr (num 4) one) →
    (Γ ⊢[PRAAx] distanceBounded (qmul Fr Mr) (qmul G G) (num 9) T) →
    (Γ ⊢[PRAAx] bounded F (num 4) one ⋏
      distanceBounded (qmul F M) (qmul G G) (num 10) T) := by
  intro j wData xf xr N F M Fr Mr cols norm comparison
  have hU := unit_positive (Γ := Γ) s
  ipra_rcases selected_phase_terms Q o c s C hQ ho late as ⟨plain,mobius⟩
  ipra_rcases selected_amplitudes Q o s C hQ ho as ⟨ampF,ampM⟩
  have first := origin_grid_phase_distance rawCharacterBody characterBody N C d V j r xr xf z wData
    rowError (unit s) hC hU plain cols
  have second := origin_grid_phase_distance rawMobiusCharacterBody mobiusCharacterBody N C d V j r xr xf z wData
    rowError (unit s) hC hU mobius cols
  have capF : Γ ⊢[PRAAx] bounded F (num 4) one :=
    grid_bound characterBody N C d V j r xf z wData hC (radius_from_unit_amplitudes characterBody C xf ampF) cols
  have capM : Γ ⊢[PRAAx] bounded M (num 4) one :=
    grid_bound mobiusCharacterBody N C d V j r xf z wData hC (radius_from_unit_amplitudes mobiusCharacterBody C xf ampM) cols
  let E : PTm n := num 4*rowError
  have raw := product_distance F Fr M Mr E E (unit s) (num 4) (num 4) hU
    (distance_symmetric _ _ _ _ hU first) (distance_symmetric _ _ _ _ hU second) capM norm
  have budget : Γ ⊢[PRAAx] le ((E*num 4+num 4*E)*T) (one*unit s) :=
    le_congr (by unfold E; ipra_ring) (one_mul (unit s)).eqSymm paid
  have near := distance_radius_mono _ _ _ _ _ _ hU hT budget raw
  exact .andI capF (distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (distance_triangle_same _ _ _ _ _ _ hT near comparison))

/-- The native unit Möbius cut consumes twelve units, leaving the
plain Mellin factor and its Gamma observation unchanged. -/
theorem normalized_suffix (Q o d s L H C t K R V r z w B G : PTm n)
    (hQ : Γ ⊢[PRAAx] Q ≐ succ (pred Q)) (ho : Γ ⊢[PRAAx] lt o (count Q))
    (hC : Γ ⊢[PRAAx] le one C) (ht : Γ ⊢[PRAAx] le one t)
    (hK : Γ ⊢[PRAAx] le one K) (hR : Γ ⊢[PRAAx] le one R)
    (hB : Γ ⊢[PRAAx] le one B) (hw : Γ ⊢[PRAAx] ZT.eq (re w) (ZT.ofNat B))
    (read : Γ ⊢[PRAAx] V ≐ t*(K*R)) (short : Γ ⊢[PRAAx] le L (K*R)) :
    let j := thetaParity Q o
    let x := data Q o s
    let y := gridData r w B V
    let F := originGrid characterBody gridPhase (L+H) C d V j r x z y
    let M := originGrid mobiusCharacterBody gridPhase (L+H) C d V j r x z y
    let cut := mollifierGrid mobiusCharacterBody gridPhase L H C d V j r x z y
    (Γ ⊢[PRAAx] bounded F (num 4) one) →
    (Γ ⊢[PRAAx] distanceBounded (qmul F M) (qmul G G) (num 10) t) →
    (Γ ⊢[PRAAx] distanceBounded (qmul F cut) (qmul G G) (num 22) t) := by
  intro j x y F M cut cap near
  let V' := t*(K*R)
  have hKR := positive_product K R hK hR
  have phase := grid_phase_units r w B V' (K*R) hB (positive_product _ _ ht hKR) hw
  have amps := (selected_amplitudes Q o s C hQ ho).andE₂
  have raw := unit_short_cut_error mobiusCharacterBody gridPhase L (K*R) H C d t j r x z
    (gridData r w B V') hC ht hKR short (theta_parity_le_one Q o) amps phase
  have trunc : Γ ⊢[PRAAx] distanceBounded M cut (num 3) t := by
    unfold M cut y
    ipra_rw [read] using [TwistThetaOrdinaryRightDetectorCut.subst_originGrid,
      TwistThetaOrdinaryRightDetectorCut.subst_mollifierGrid, TwistThetaRightPhase.subst_gridData]
    exact raw
  have split := distance_mul_left (le_refl one) ht cap trunc
  have trim := distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring : Γ ⊢[PRAAx] num 4*num 3 ≐ num 12)
    (one_mul t) split
  exact distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (distance_triangle_same _ _ _ _ _ _ ht (distance_symmetric _ _ _ _ ht trim) near)

#print axioms normalized_full
#print axioms normalized_suffix

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRetainedRightGridProduct
