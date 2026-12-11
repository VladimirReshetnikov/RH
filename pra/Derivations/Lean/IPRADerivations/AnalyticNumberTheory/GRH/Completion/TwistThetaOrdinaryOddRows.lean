import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOddCofinalKernel
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOddMeshSubstitution
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryOddSchedule

/-! All conductor residues on a common odd Fourier mesh. Only the
residue varies under the universal quantifier. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryOddRows

open_ipra
open LeanProofs.IPRA.Analysis
open CharacterRootPhaseCutoffs (phasePrecisionFloor subst_phasePrecisionFloor)
open GaussianCoefficientNameBounds (unit subst_unit)
open GaussianFourierOddPeriodizationTail (clockCost subst_clockCost)
open TwistThetaNamedGaussianBilateral (subst_rootDenominator)
open TwistThetaOddCofinalKernel (kernel_at)
open TwistThetaOddFejerCofinal (precision)
open TwistThetaOddFejerFunding (modeFloor accuracyFloor panelFloor)
open TwistThetaOddMeshSubstitution (cutoff subst_cutoff subst_modeFloor subst_accuracyFloor
  subst_panelFloor subst_precision)
open TwistThetaOddModeDecay (cap)
open TwistThetaOddModeModels (sampleCount evaluationClock endpoint subst_sampleCount subst_evaluationClock
  subst_endpoint subst_phaseClock subst_piClock)
open TwistThetaOddPeriodizedCofinalFourier (phaseClock piClock)
open TwistThetaOddReciprocalPayment (charge subst_charge)
open TwistThetaOrdinaryOddSpatialNamed (numeratorSquare denominatorSquare subst_numeratorSquare subst_denominatorSquare)
open TwistThetaOrdinaryResidueComparison (comparisons)
open TwistThetaSqrtPiSnapshot (rootDenominator)

variable {n : ℕ} {Γ : List (Fm PTm n)}

ipra_subst cap [TwistThetaFrozenGaussianTails.massCap]

set_option maxHeartbeats 600000 in
theorem rows_with_ratio (P U V z t L F h j a M l : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hU : Γ ⊢[PRAAx] le one U)
    (time : Γ ⊢[PRAAx] le U V) (back : Γ ⊢[PRAAx] le V (L*(P*U)))
    (hF : Γ ⊢[PRAAx] le one F) (hj : Γ ⊢[PRAAx] le one j)
    (before : Γ ⊢[PRAAx] le F (P*j)) (tail : Γ ⊢[PRAAx] le (cap P L*unit t) F)
    (early : Γ ⊢[PRAAx] le (two*F*F*cap P L*unit t) (P*j)) :
    let J := P*j
    let c := numeratorSquare h P U
    let d := denominatorSquare h V
    let W := charge t F V z L
    let m := evaluationClock M a J c d z
    let K := endpoint M a J c d z
    (Γ ⊢[PRAAx] le (modeFloor t c d) J) →
    (Γ ⊢[PRAAx] le (accuracyFloor t J c d) a) →
    (Γ ⊢[PRAAx] le (panelFloor t a J c d) M) →
    (Γ ⊢[PRAAx] le (RetainedCharacterDyadicRadius.phaseClock zero) l) →
    (Γ ⊢[PRAAx] le (phasePrecisionFloor (phaseClock a J c d)) l) →
    (Γ ⊢[PRAAx] le (precision t (sampleCount M a J c d z) J c d) l) →
    (Γ ⊢[PRAAx] le (clockCost d J) (unit m)) →
    (Γ ⊢[PRAAx] le W (rootDenominator h)) → (Γ ⊢[PRAAx] le W (unit h)) →
    (Γ ⊢[PRAAx] le W (unit (cutoff M a J c d z))) →
    (Γ ⊢[PRAAx] le W (unit (piClock a J c d z))) → (Γ ⊢[PRAAx] le W (unit m)) →
    (Γ ⊢[PRAAx] comparisons m c d P K l F U V m z (num 14) (unit t)) := by
  intro J c d W m K modes accuracy panels roots fourier phase hour root snapshot reference pi value
  unfold comparisons
  ipra_enter [hr] with [hP, hU, time, back, hF, hj, before, tail, early, modes, accuracy, panels, roots,
    fourier, phase, hour, root, snapshot, reference, pi, value] using [J, c, d, W, m, K, subst_cap,
      subst_numeratorSquare, subst_denominatorSquare, subst_modeFloor, subst_accuracyFloor, subst_panelFloor,
      TwistThetaOddMeshSubstitution.subst_phaseClock, subst_phasePrecisionFloor, subst_phaseClock,
      subst_precision, subst_sampleCount, subst_clockCost, subst_unit, subst_charge, subst_rootDenominator,
      subst_cutoff, subst_piClock, subst_evaluationClock, subst_endpoint]
  ipra_scope r sh Δ shifting [P, U, V, z, t, L, F, h, j, a, M, l]
  exact (kernel_at l' t' a' P' j' U' V' L' F' h' z' z' M' r
    hU time back hP hj hr hF before tail early)
    modes accuracy panels roots fourier phase hour root snapshot reference pi value

/-- Specialize the reciprocal-time bound to the original quadratic chart. -/
theorem rows (P U V z t F h j a M l : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hU : Γ ⊢[PRAAx] le one U)
    (time : Γ ⊢[PRAAx] le U V) (back : Γ ⊢[PRAAx] le V (num 16*(P*U)))
    (hF : Γ ⊢[PRAAx] le one F) (hj : Γ ⊢[PRAAx] le one j)
    (before : Γ ⊢[PRAAx] le F (P*j)) (tail : Γ ⊢[PRAAx] le (cap P (num 16)*unit t) F)
    (early : Γ ⊢[PRAAx] le (two*F*F*cap P (num 16)*unit t) (P*j)) :
    let J := P*j
    let c := numeratorSquare h P U
    let d := denominatorSquare h V
    let W := charge t F V z (num 16)
    let m := evaluationClock M a J c d z
    let K := endpoint M a J c d z
    (Γ ⊢[PRAAx] le (modeFloor t c d) J) →
    (Γ ⊢[PRAAx] le (accuracyFloor t J c d) a) →
    (Γ ⊢[PRAAx] le (panelFloor t a J c d) M) →
    (Γ ⊢[PRAAx] le (RetainedCharacterDyadicRadius.phaseClock zero) l) →
    (Γ ⊢[PRAAx] le (phasePrecisionFloor (phaseClock a J c d)) l) →
    (Γ ⊢[PRAAx] le (precision t (sampleCount M a J c d z) J c d) l) →
    (Γ ⊢[PRAAx] le (clockCost d J) (unit m)) →
    (Γ ⊢[PRAAx] le W (rootDenominator h)) → (Γ ⊢[PRAAx] le W (unit h)) →
    (Γ ⊢[PRAAx] le W (unit (cutoff M a J c d z))) →
    (Γ ⊢[PRAAx] le W (unit (piClock a J c d z))) → (Γ ⊢[PRAAx] le W (unit m)) →
    (Γ ⊢[PRAAx] comparisons m c d P K l F U V m z (num 14) (unit t)) :=
  rows_with_ratio P U V z t (num 16) F h j a M l hP hU time back hF hj before tail early

#print axioms rows_with_ratio
#print axioms rows

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryOddRows
