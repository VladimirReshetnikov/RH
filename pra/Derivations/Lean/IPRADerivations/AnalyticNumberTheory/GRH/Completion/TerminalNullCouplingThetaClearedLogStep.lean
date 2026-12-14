import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaClearedCurve

/-! # The logarithmic derivative equation for the cleared theta series

V is the derivative of the negative logarithm. Substituting p z in
T′ = −T V gives (i+1) T[i+1] = −p (T V)[i] for the cleared rows.
No cancellation of i+1 in the coefficient ring is required. -/

set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra.DividedPowers
open Primes (prime)
open Coefficients

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem cleared_equations_at {p k F R S a b N H i : PTm n}
    (eqs : Γ ⊢[PRAAx] clearedEquations p k F R S a b N H) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] clearedStep p k F R S a b H i := by
  have steps := eqs.andE₂
  ipra_elim steps at i with [hi] using [subst_clearedStep]

theorem cleared_log_step (p k F R S a b N i : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (hb : Γ ⊢[PRAAx] coeffScale (pw p k) F one b ≐ b) (hi : Γ ⊢[PRAAx] lt i N) :
    let q := pw p k
    let H := clearedCurve p k F R S a b N
    Γ ⊢[PRAAx] coeffScale q F (succ i) (inst2 readT (succ i) H) ≐
      coeffScale q F p (coeffScale q F (pred q) (cauchy readT readV q F R S H H i)) := by
  have step := cleared_equations_at (cleared_curve_equations p k F R S a b N hp hq hF hR hb) hi
  exact step.eqSymm.sndE.sndE.eqSymm.eqTrans ((Prf.eqRefl _).sndE.sndE)

theorem cleared_log_scalar (p k F R S a b N i : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (hb : Γ ⊢[PRAAx] coeffScale (pw p k) F one b ≐ b) (hi : Γ ⊢[PRAAx] lt i N) :
    let q := pw p k
    let H := clearedCurve p k F R S a b N
    Γ ⊢[PRAAx] coeffScale q F (succ i) (inst2 readT (succ i) H) ≐
      coeffScale q F (p * pred q) (cauchy readT readV q F R S H H i) :=
  (cleared_log_step _ _ _ _ _ _ _ _ _ hp hq hF hR hb hi).eqTrans
    (scale_mul _ _ _ _ _ (le_trans Common.one_le_two hq))

#print axioms cleared_equations_at
#print axioms cleared_log_step
#print axioms cleared_log_scalar

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
