import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOddCofinalPrefix
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOddReciprocalKernel

/-! Finite odd Poisson comparison at an arbitrary conductor residue.
All addresses use the same clocks and the same literal kernel. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOddCofinalKernel

open_ipra
open LeanProofs.IPRA.Analysis
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianFourierOddPeriodization (period)
open GaussianFourierOddPeriodizationTail (clockCost)
open GaussianFourierPhasePoint (point)
open GaussianPositiveRationalLogarithm (fraction)
open GaussianRationalDistanceOrder (distance_congr distance_triangle_same)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (distanceBounded)
open TwistThetaFrozenGaussianMass (numerator denominator)
open TwistThetaOddCofinalPrefix (signed_prefix_at)
open TwistThetaOddFejerCofinal (precision)
open TwistThetaOddFejerFunding (modeFloor accuracyFloor panelFloor)
open TwistThetaOddModeDecay (cap)
open TwistThetaOddPeriodizedCofinalFourier (grid phaseClock piClock)
open TwistThetaOddReciprocalKernel (prefix_distance)
open TwistThetaOddReciprocalPayment (charge)
open TwistThetaOrdinaryDualKernel (kernel)
open TwistThetaSqrtPiSnapshot (rootDenominator)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Keep the spatial period, reciprocal parity-one Gaussian kernel and
the exact imaginary prefactor visible at their original clocks. -/
theorem kernel_at (p t a F j U V L N h x y M r : PTm n)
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
    (Γ ⊢[PRAAx] le (charge t N V x L) (rootDenominator h)) →
    (Γ ⊢[PRAAx] le (charge t N V x L) (unit h)) →
    (Γ ⊢[PRAAx] le (charge t N V x L) (unit g.cutoff)) →
    (Γ ⊢[PRAAx] le (charge t N V x L) (unit (piClock a J c d x))) →
    (Γ ⊢[PRAAx] le (charge t N V x L) (unit g.clock)) →
    (Γ ⊢[PRAAx] distanceBounded (period g.clock c d F g.height r)
      (qmul (qmul (point false one one) (qmul (fraction V (F*U)) (fraction V (F*U))))
        (kernel F p r N U V g.clock x)) (num 14) (unit t)) := by
  intro J c d g P modes accuracy mesh roots fourier hp hour root snapshot reference pi value
  have physical := signed_prefix_at p t a F j U V L N h x y M r hU ordered range hF hj hr
    hN before tail early modes accuracy mesh roots fourier hp hour
  have dual := prefix_distance t p g.clock g.cutoff h (piClock a J c d x) F r U V N x L
    hF roots hU (le_trans hU ordered) range hN root snapshot reference pi value
  exact distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (distance_triangle_same _ _ _ _ _ _ (unit_positive t) physical dual)

#print axioms kernel_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOddCofinalKernel
