import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaRetainedCompactSchedule

/-! The same primitive-character precision floor pays the compact
Poisson comparison and the phase change on the right strip grid. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRetainedRightPhaseBudget

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit)
open GaussianRootSchedule (binary_length_correct)
open TwistThetaCoefficientPhaseTransfer (rowError)
open TwistThetaOrdinaryPointwisePoisson (reserve)
open TwistThetaRetainedCompactSchedule (detectorBits)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem phase_paid (t s : PTm n)
    (ht : Γ ⊢[PRAAx] le one t) (late : Γ ⊢[PRAAx] le (detectorBits t) s) :
    Γ ⊢[PRAAx] le (num 32*rowError*t) (unit s) := by
  let M := num 16*(t*t)
  let C := two*(M*M)*rowError
  let A := num 3*M
  let E := two*reserve t (two*num 64)
  have first : Γ ⊢[PRAAx] le t (t*t) :=
    le_congr (one_mul t) (.eqRefl _) (mul_le_mul_right t ht)
  have hM : Γ ⊢[PRAAx] le one M := by ipra_pos with [ht] using [M]
  have small : Γ ⊢[PRAAx] le (num 16*t) (M*M) :=
    le_trans (mul_le_mul_left (num 16) first)
      (le_congr (one_mul M) (.eqRefl _) (mul_le_mul_right M hM))
  have cost : Γ ⊢[PRAAx] le (num 32*rowError*t) C :=
    le_congr (by ipra_ring) (by unfold C; ipra_ring) (mul_le_mul_right (two*rowError) small)
  have root : Γ ⊢[PRAAx] le (C+num 16*((A+(one+A))*C)*E) (unit (detectorBits t)) :=
    (binary_length_correct _).andE₁
  exact le_trans cost (le_trans (le_add_right _ _) (le_trans root (GaussianExponentialReference.unit_monotone late)))

#print axioms phase_paid

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRetainedRightPhaseBudget
