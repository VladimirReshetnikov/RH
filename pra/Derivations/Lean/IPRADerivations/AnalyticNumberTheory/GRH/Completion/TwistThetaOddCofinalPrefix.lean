import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOddCesaroPrefix
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOddModeDecay
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOddCofinalGaussian
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryOddReflection

/-! Unweighted reciprocal Fourier modes at the original conductor.
The truncation count can be chosen before the frozen π snapshot. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOddCofinalPrefix

open_ipra
open LeanProofs.IPRA.Analysis
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianFourierCofinalTransform (initialReference)
open GaussianFourierOddPeriodization (period subst_period)
open GaussianFourierOddPeriodizationTail (clockCost)
open GaussianRationalDistanceOrder (distance_congr distance_triangle_same)
open GaussianRationalFiniteSum (sum)
open GaussianRationalHorner (positive_product)
open GaussianRationalMetric (distanceBounded)
open TwistThetaDetectorPanelSchedule (pi_sample_upper)
open TwistThetaFrozenGaussianMass (numerator denominator)
open TwistThetaFrozenGaussianTails (parameters_positive massCap frozen_mass_bound)
open TwistThetaGaussianSchedule (piNumerator piDenominator pi_guard)
open TwistThetaOddCesaroPrefix (mean_to_prefix)
open TwistThetaOddCofinalGaussian (signed_mean_at)
open TwistThetaOddFejerCofinal (precision)
open TwistThetaOddFejerFunding (modeFloor accuracyFloor panelFloor)
open TwistThetaOddModeDecay (row cap cap_pays rows_bounded)
open TwistThetaOddModeModels (body scheduledData)
open TwistThetaOddModePairs (phaseData branch)
open TwistThetaOddPeriodizedCofinalFourier (grid phaseClock piClock)
open TwistThetaOrdinaryOddReflection (period_rescale)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk _ t)

theorem signed_prefix_at (p t a F j U V L N h x y M r : PTm n)
    (hU : Γ ⊢[PRAAx] le one U) (ordered : Γ ⊢[PRAAx] le U V) (range : Γ ⊢[PRAAx] le V (L*(F*U)))
    (hF : Γ ⊢[PRAAx] le one F) (hj : Γ ⊢[PRAAx] le one j) (hr : Γ ⊢[PRAAx] lt r F)
    (hN : Γ ⊢[PRAAx] le one N) (before : Γ ⊢[PRAAx] le N (F*j))
    (tail : Γ ⊢[PRAAx] le (cap F L*unit t) N)
    (early : Γ ⊢[PRAAx] le (two*N*N*cap F L*unit t) (F*j)) :
    let J := F*j
    let c := numerator h (F*U)*numerator h (F*U)
    let d := denominator h V*denominator h V
    let g := grid M a J c d x
    let P := (g.spatialDenominator*g.spatialPanels)*J
    (Γ ⊢[PRAAx] le (modeFloor t c d) J) →
    (Γ ⊢[PRAAx] le (accuracyFloor t J c d) a) →
    (Γ ⊢[PRAAx] le (panelFloor t a J c d) M) →
    (Γ ⊢[PRAAx] le (RetainedCharacterDyadicRadius.phaseClock zero) p) →
    (Γ ⊢[PRAAx] le (phasePrecisionFloor (phaseClock a J c d)) p) →
    (Γ ⊢[PRAAx] le (precision t P J c d) p) →
    (Γ ⊢[PRAAx] le (clockCost d J) (unit g.clock)) →
    (Γ ⊢[PRAAx] distanceBounded (period g.clock c d F g.height r)
      (sum row N (phaseData p F r (scheduledData M a J c d x))) (num 13) (unit t)) := by
  intro J c d g P modes accuracy mesh roots fourier hp hour
  let u := (g.spatialDenominator*g.spatialPanels)*j
  let q := piClock a J c d x
  let e := two*piNumerator q
  let b := piDenominator q
  let Z := initialReference g.cutoff c d
  let z := phaseData p F r (scheduledData M a J c d x)
  have hV := le_trans hU ordered
  have hX := positive_product F U hF hU
  ipra_rcases parameters_positive h (F*U) V hX hV as ⟨hc, hd⟩
  ipra_rcases signed_mean_at p t a F j c d x y M r hc hd hF hj hr modes accuracy mesh roots fourier hp
    as ⟨size, hu, signed⟩
  have address : Γ ⊢[PRAAx] period g.clock c d P g.height (r*u) ≐ period g.clock c d (F*u) g.height (r*u) := by
    ipra_congr (period (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : PTm 6)
      with [.eqRefl g.clock, .eqRefl c, .eqRefl d, size, .eqRefl g.height, .eqRefl (r*u)] using [subst_period]
  have read := address.eqTrans (period_rescale g.clock c d F g.height r u hF hu hd (le_of_lt hr))
  have hb : Γ ⊢[PRAAx] le one b := (pi_guard q).andE₁
  have low : Γ ⊢[PRAAx] le b e := by
    have min : Γ ⊢[PRAAx] le (two*b) (piNumerator q) := (pi_guard q).andE₂
    unfold e
    ipra_le 3*𝔞 b+2*sl min
  have high : Γ ⊢[PRAAx] le e (num 8*b) := by
    have max : Γ ⊢[PRAAx] le (piNumerator q) (num 4*b) := pi_sample_upper q
    unfold e
    ipra_le 2*sl max
  have amp := frozen_mass_bound g.cutoff h (F*U) V x L hX hV range
  have paid := cap_pays h F (F*U) V L (mul_le_mul_left F ordered)
  have rows := rows_bounded p g.clock F r e b c d Z J (massCap L) (cap F L)
    hF roots hb low high hc hd hour amp paid
  have total := mean_to_prefix (branch body false) (branch body true) t J N (cap F L) z
    rows hN before tail early
  exact distance_congr read (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (distance_triangle_same _ _ _ _ _ _ (unit_positive t) signed total)

#print axioms signed_prefix_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOddCofinalPrefix
