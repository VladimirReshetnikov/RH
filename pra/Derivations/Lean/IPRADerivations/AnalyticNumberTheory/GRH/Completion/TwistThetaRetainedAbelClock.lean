import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryAbelSchedule
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaRetainedCompactSchedule

/-! The fixed precision of the compact Poisson comparison pays for
rounding every inducing-character sample of the full Abel prefix,
including the additional right-grid columns. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRetainedAbelClock

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit)
open GaussianExponentialReference (unit_monotone)
open GaussianRootSchedule (binary_length_correct)
open TwistThetaCoefficientPhaseTransfer (rowError)
open TwistThetaCommonChartSchedule (columns)
open TwistThetaNativeReciprocalSchedule (tailScale)
open TwistThetaOrdinaryPointwisePoisson (reserve)
open TwistThetaOrdinaryRightMeshSchedule (accuracyDenominator)
open TwistThetaRetainedCompactSchedule (detectorBits)
open TwistThetaRightProductAssembly (productError)
open TwistThetaTruncationGrid (coefficientCutoff)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem tail_scale (T : PTm n) (hT : Γ ⊢[PRAAx] le one T) :
    Γ ⊢[PRAAx] le (tailScale (accuracyDenominator T)) (num 65536*T) := by
  unfold tailScale accuracyDenominator productError
  ipra_le! with [hT]

theorem columns_paid (T s : PTm n) (large : Γ ⊢[PRAAx] le (num 128) T)
    (bits : Γ ⊢[PRAAx] le (detectorBits T) s) :
    Γ ⊢[PRAAx] le (columns T (accuracyDenominator T)) (unit s) := by
  let M := num 16*(T*T)
  let A := num 3*M
  let C := two*(M*M)*rowError
  let E := two*reserve T (two*num 64)
  have hT := le_trans (by ipra_le! : Γ ⊢[PRAAx] le one (num 128)) large
  have budget : Γ ⊢[PRAAx] le (C+num 16*((A+(one+A))*C)*E) (unit s) :=
    le_trans (binary_length_correct _).andE₁ (unit_monotone bits)
  have base : Γ ⊢[PRAAx] le (coefficientCutoff T) (two*(M*M)) := by
    unfold M coefficientCutoff
    ipra_le 512*(𝔞 T)^3*sl large+49152*(𝔞 T)^3
  have cutoff := le_trans base (le_congr (Common.mul_one_right _) (.eqRefl _)
    (mul_le_mul_left _ (show Γ ⊢[PRAAx] le one rowError from le_add_left _ _)))
  have tail := tail_scale T hT
  have first : Γ ⊢[PRAAx] le (num 65536*T) (num 16*coefficientCutoff T) := by
    unfold coefficientCutoff
    ipra_le! with [hT]
  have amp : Γ ⊢[PRAAx] le one (A+(one+A)) := le_trans (le_add_right _ _) (le_add_left _ _)
  have increase := le_congr (one_mul C) (.eqRefl _) (mul_le_mul_right C amp)
  have front := le_trans (le_trans tail first) (mul_le_mul_left (num 16) (le_trans cutoff increase))
  have last : Γ ⊢[PRAAx] le (num 65536*T) E := by
    unfold E reserve
    ipra_le! with [hT]
  exact le_trans (Common.add_le_add cutoff (Common.mul_le_mul front (le_trans tail last))) budget

#print axioms columns_paid

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRetainedAbelClock
