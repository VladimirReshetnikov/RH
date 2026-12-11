import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaEvenCofinalPrefix
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaEvenReciprocalKernel

/-! Finite even Poisson comparison on a conductor. It holds at
each residue and includes the native phase on the zero frequency. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaEvenCofinalKernel

open_ipra
open LeanProofs.IPRA.Analysis
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianFourierPeriodization (period)
open GaussianPositiveRationalLogarithm (fraction)
open GaussianRationalDistanceOrder (distance_congr distance_triangle_same)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (distanceBounded)
open TwistThetaEvenCofinalPrefix (accuracyFloor prefix_at)
open TwistThetaEvenDualKernel (kernel)
open TwistThetaEvenFejerCofinal (precision)
open TwistThetaEvenReciprocalKernel (prefix_distance)
open TwistThetaFejerCofinalInputs (modes)
open TwistThetaFrozenGaussianMass (numerator denominator)
open TwistThetaOddModeDecay (cap)
open TwistThetaOddReciprocalPayment (charge)
open TwistThetaPeriodizedCofinalFourier (grid phaseClock piClock)
open TwistThetaSqrtPiSnapshot (rootDenominator)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem kernel_at (p t a F j U V L N h x y r : PTm n)
    (hU : Γ ⊢[PRAAx] le one U) (ordered : Γ ⊢[PRAAx] le U V) (range : Γ ⊢[PRAAx] le V (L*(F*U)))
    (hF : Γ ⊢[PRAAx] le one F) (hj : Γ ⊢[PRAAx] le one j) (hr : Γ ⊢[PRAAx] lt r F)
    (hL : Γ ⊢[PRAAx] le one L) (hN : Γ ⊢[PRAAx] le one N) (before : Γ ⊢[PRAAx] le N (F*j))
    (tail : Γ ⊢[PRAAx] le (cap F L*unit t) N)
    (early : Γ ⊢[PRAAx] le (two*N*N*cap F L*unit t) (F*j)) :
    let J := F*j
    let c := numerator h (F*U)*numerator h (F*U)
    let d := denominator h V*denominator h V
    let g := grid a J c d x
    let P := (g.spatialDenominator*g.spatialPanels)*J
    (Γ ⊢[PRAAx] le (modes t c d) J) →
    (Γ ⊢[PRAAx] le (accuracyFloor t J d) a) →
    (Γ ⊢[PRAAx] le (RetainedCharacterDyadicRadius.phaseClock zero) p) →
    (Γ ⊢[PRAAx] le (phasePrecisionFloor (phaseClock a J c d)) p) →
    (Γ ⊢[PRAAx] le (precision t P J c d) p) →
    (Γ ⊢[PRAAx] le (charge t N V x L) (rootDenominator h)) →
    (Γ ⊢[PRAAx] le (charge t N V x L) (unit h)) →
    (Γ ⊢[PRAAx] le (charge t N V x L) (unit g.cutoff)) →
    (Γ ⊢[PRAAx] le (charge t N V x L) (unit (piClock a J c d x))) →
    (Γ ⊢[PRAAx] le (charge t N V x L) (unit g.clock)) →
    (Γ ⊢[PRAAx] distanceBounded (period g.clock c d F g.height r)
      (qmul (fraction V (F*U)) (kernel F p r N U V g.clock x)) (num 13) (unit t)) := by
  intro J c d g P hm ha roots fourier hp root snapshot reference pi value
  have physical := prefix_at p t a F j U V L N h x y r hU ordered range hF hj hr
    hN before tail early hm ha roots fourier hp
  have dual := prefix_distance t p g.clock g.cutoff h (piClock a J c d x) F r U V N x L
    hF roots hU (le_trans hU ordered) hL range hN root snapshot reference pi value
  exact distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (distance_triangle_same _ _ _ _ _ _ (unit_positive t) physical dual)

#print axioms kernel_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaEvenCofinalKernel
