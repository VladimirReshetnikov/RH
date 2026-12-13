import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiLocalDerivative
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiQuotientName

/-! The native arithmetic divided difference converges to the native
Jacobi derivative on the checked physical neighborhood. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiNamedDerivative

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open GaussianCoefficientNameBounds (unit)
open GaussianExponentialReference (unit_monotone)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalMetric (distanceBounded)
open GaussianRootSchedule (binaryLength binary_length_correct)
open TerminalVacuumJacobiExternalStepQuotient (clock)
open TerminalVacuumJacobiGaugeNameQuotient (valueAccuracy)
open TerminalVacuumJacobiLocalStepBudget (accuracy neighborhood)
open TerminalVacuumJacobiQuotientName (nameF nameData name_at clocks_late baseClock endpointClock reciprocalClock)
open TerminalVacuumJacobiReciprocalStepName (cmClock)
open TerminalVacuumJacobiSignedGeometry (size)
open TerminalVacuumJacobiSmallStep (reserve)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def quotientBits (N d t : PTm n) (u v : ZT n) :=
  let A := reserve N (size u v)
  let E := accuracy t
  binaryLength (valueAccuracy A E)+clock d A E

def derivativeBits (t : PTm n) := binaryLength (accuracy t)

/-- Sufficiently late samples of the actual quotient and derivative
names agree within one dyadic unit at the requested accuracy. -/
theorem quotient_at (N d H B t k l : PTm n) (a b u v : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (step : Γ ⊢[PRAAx] le one (size u v))
    (small : Γ ⊢[PRAAx] le (unit (neighborhood d B t)*size u v) N)
    (early : Γ ⊢[PRAAx] le (zabs b) H) (late : Γ ⊢[PRAAx] le (zabs (b+v)) H)
    (band : Γ ⊢[PRAAx] le (zabs b) (N*B))
    (hk : Γ ⊢[PRAAx] le (quotientBits N d t u v) k) (hl : Γ ⊢[PRAAx] le (derivativeBits t) l) :
    Γ ⊢[PRAAx] distanceBounded (ap2 nameF k (nameData N d H a b u v))
      (ap2 TerminalVacuumJacobiDerivativeName.nameF l (TerminalVacuumJacobiDerivativeName.data N d H B a b))
      one (unit t) := by
  let A := reserve N (size u v)
  let E := accuracy t
  let i := baseClock k N d H a b u v
  let j := endpointClock k N d H a b u v
  let r := cmClock N (reciprocalClock k N d H a b u v) v
  have scheduled := clocks_late (Γ := Γ) k N d H a b u v
  have base : Γ ⊢[PRAAx] le (binaryLength (valueAccuracy A E)) k := le_trans (le_add_right _ _) hk
  have hi : Γ ⊢[PRAAx] le (valueAccuracy A E) (unit i) :=
    le_trans (binary_length_correct _).andE₁ (unit_monotone (le_trans base scheduled.andE₁))
  have hj : Γ ⊢[PRAAx] le (valueAccuracy A E) (unit j) :=
    le_trans (binary_length_correct _).andE₁ (unit_monotone (le_trans base scheduled.andE₂.andE₁))
  have hr : Γ ⊢[PRAAx] le (clock d A E) r := le_trans (le_trans (le_add_left _ _) hk) scheduled.andE₂.andE₂
  have hL : Γ ⊢[PRAAx] le E (unit l) := le_trans (binary_length_correct _).andE₁ (unit_monotone hl)
  have localEstimate := TerminalVacuumJacobiLocalDerivative.quotient N d H B t i j l r a b u v hN hd
    step small early late band hi hj hL hr
  exact distance_congr (name_at k N d H a b u v hN).eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _) localEstimate

#print axioms quotient_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiNamedDerivative
