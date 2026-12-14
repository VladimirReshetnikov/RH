import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaClearedCurve
import IPRADerivations.Algebra.FiniteSeries.TaylorDilation
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaClearedExp

/-! # Evaluate cleared theta and parameter series at a packed argument

At precision d the program needs only the first d+1 curve rows. These
evaluations are meaningful on the computed rows without an ordinary
Taylor table. When one exists, the result is evaluation at p times the
argument in the ordinary coordinates. -/

set_option autoImplicit false
set_option maxHeartbeats 1790000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra
open Primes (prime)
open Fermat (subst_prime)
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Algebra.DividedPowers

variable {n : ℕ} {Γ : List (Fm PTm n)}

def thetaTaylor (p k F R S d L a b Z : PTm n) :=
  taylorAt readT (pw p k) F R S (wordLength d L) (succ d) Z (clearedCurve p k F R S a b d)
ipra_subst thetaTaylor [subst_taylorAt,subst_wordLength,subst_clearedCurve,pw]

theorem theta_taylor_at (p k F R S d L a b Z H : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (hb : Γ ⊢[PRAAx] coeffScale (pw p k) F one b ≐ b)
    (ht : Γ ⊢[PRAAx] taylorEquations (pw p k) F R S a b d H) :
    let q := pw p k
    let N := wordLength d L
    Γ ⊢[PRAAx] thetaTaylor p k F R S d L a b Z ≐
      taylorAt readT q F R S N (succ d) (jetScale q F N p Z) H := by
  refine (taylor_at_dilation _ _ _ _ _ _ _ _ _ _ _ _ hq hF hR ?_).eqSymm
  ipra_enter [hi] with [hp,hq,hF,hR,hb,ht] using [subst_clearedCurve,subst_prime,
    subst_taylorEquations,subst_coeffScale,pw]
  exact (readT_row (cleared_curve_agreement hp hq hF hR hb ht (Common.le_of_lt_succ hi))).eqSymm

def parameterTaylor (p k F R S d L a b Z : PTm n) :=
  taylorAt readY (pw p k) F R S (wordLength d L) (succ d) Z (clearedCurve p k F R S a b d)
ipra_subst parameterTaylor [subst_taylorAt,subst_wordLength,subst_clearedCurve,pw]

theorem parameter_taylor_at (p k F R S d L a b Z H : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (hb : Γ ⊢[PRAAx] coeffScale (pw p k) F one b ≐ b)
    (ht : Γ ⊢[PRAAx] taylorEquations (pw p k) F R S a b d H) :
    let q := pw p k
    let N := wordLength d L
    Γ ⊢[PRAAx] parameterTaylor p k F R S d L a b Z ≐
      taylorAt readY q F R S N (succ d) (jetScale q F N p Z) H := by
  refine (taylor_at_dilation _ _ _ _ _ _ _ _ _ _ _ _ hq hF hR ?_).eqSymm
  ipra_enter [hi] with [hp,hq,hF,hR,hb,ht] using [subst_clearedCurve,subst_prime,
    subst_taylorEquations,subst_coeffScale,pw]
  exact (readY_row (cleared_curve_agreement hp hq hF hR hb ht (Common.le_of_lt_succ hi))).eqSymm

#print axioms theta_taylor_at
#print axioms parameter_taylor_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
