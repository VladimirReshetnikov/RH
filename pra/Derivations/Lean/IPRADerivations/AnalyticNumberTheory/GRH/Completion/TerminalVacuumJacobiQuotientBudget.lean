import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiHorizontalIncrement
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaDetectorPanelSchedule

/-! Charge the quadratic part of the horizontal quotient to the
second frequency moment. The dyadic observation error retains a
separate bound. -/

set_option autoImplicit false
set_option maxHeartbeats 210000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiQuotientBudget

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalDistanceOrder (distance_radius_mono)
open GaussianRationalMetric (distanceBounded)
open TerminalVacuumJacobiHorizontalIncrement (additionBudget)
open TerminalVacuumJacobiHorizontalSlope (phaseStep)
open TerminalVacuumJacobiPhaseLinear (angleNumerator angleDenominator)
open TerminalVacuumJacobiSignedPhaseLinear (budget)
open TerminalVacuumJacobiSummand (phaseOrder order_positive)
open TwistThetaDetectorPanelSchedule (pi_sample_upper)
open TwistThetaGaussianSchedule (piNumerator piDenominator pi_guard)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk Γ t)

private theorem angle_bound (h N f u : PTm n) :
    Γ ⊢[PRAAx] le (angleNumerator h (phaseStep N f u)*N) (num 4*f*u*angleDenominator h (phaseOrder N)) := by
  have b := pi_sample_upper (Γ := Γ) h
  unfold angleNumerator angleDenominator phaseStep phaseOrder
  ipra_le 16*(𝔞 N)^2*𝔞 f*𝔞 u*sl b

/-- A bound on the actual squared frequency moment controls the
non-dyadic error of a horizontal quotient on one rational row. -/
theorem rebase (X Y h N f u t R S M T x : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hu : Γ ⊢[PRAAx] le one u)
    (hS : Γ ⊢[PRAAx] le one S) (hT : Γ ⊢[PRAAx] le one T)
    (hM : Γ ⊢[PRAAx] le (R*(f*f)*T) (M*S))
    (raw : let A := angleNumerator h (phaseStep N f u)
         let B := angleDenominator h (phaseOrder N)
         let Z := S*(B*B)
         Γ ⊢[PRAAx] distanceBounded X Y
           (N*(additionBudget*Z+R*((A*A)*unit t+budget x*(B*B)))) (u*(Z*unit t))) :
    Γ ⊢[PRAAx] distanceBounded X Y
      (num 16*M*(u*u)*unit t+(additionBudget+R*budget x)*(N*N)*T) ((N*u*T)*unit t) := by
  let A := angleNumerator h (phaseStep N f u)
  let B := angleDenominator h (phaseOrder N)
  let U := unit t
  let C : PTm n := additionBudget
  let L := budget x
  have angle := angle_bound (Γ := Γ) h N f u
  have square : Γ ⊢[PRAAx] le ((A*N)*(A*N)) ((num 4*f*u*B)*(num 4*f*u*B)) :=
    Common.mul_le_mul angle angle
  have hb : Γ ⊢[PRAAx] le one B := Common.one_le_mul _ _ (order_positive N hN) (pi_guard h).andE₁
  have hU := unit_positive (Γ := Γ) t
  have paid : Γ ⊢[PRAAx] le
      ((N*(C*(S*(B*B))+R*((A*A)*U+L*(B*B))))*((N*u*T)*U))
      ((num 16*M*(u*u)*U+(C+R*L)*(N*N)*T)*(u*((S*(B*B))*U))) := by
    ipra_le 𝔞 R*𝔞 u*𝔞 T*(𝔞 U)^2*sl square+
      16*(𝔞 u)^3*(𝔞 B)^2*(𝔞 U)^2*sl hM+
      𝔞 R*𝔞 L*(𝔞 N)^2*𝔞 T*𝔞 u*(𝔞 B)^2*𝔞 U*sl hS
  exact distance_radius_mono _ _ _ _ _ _
    (Common.one_le_mul _ _ hu (Common.one_le_mul _ _
      (Common.one_le_mul _ _ hS (Common.one_le_mul _ _ hb hb)) hU))
    (Common.one_le_mul _ _ (Common.one_le_mul _ _ (Common.one_le_mul _ _ hN hu) hT) hU) paid raw

#print axioms rebase

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiQuotientBudget
