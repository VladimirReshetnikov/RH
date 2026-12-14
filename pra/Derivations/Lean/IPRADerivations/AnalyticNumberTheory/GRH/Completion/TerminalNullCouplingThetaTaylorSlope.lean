import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaClearedLogStep
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaCurveSubstitution
import IPRADerivations.Algebra.FiniteSeries.TaylorLog

/-! # The logarithmic Euler equation after linear substitution

Use the V component of the same cleared curve history to obtain
the factor −p Z V(Z) at a supported linear form Z. -/

set_option autoImplicit false
set_option maxHeartbeats 1890000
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

def velocityTaylor (p k F R S d L a b Z : PTm n) :=
  taylorAt readV (pw p k) F R S (wordLength d L) (succ d) Z (clearedCurve p k F R S a b d)
ipra_subst velocityTaylor [subst_taylorAt,subst_wordLength,subst_clearedCurve,pw]

def taylorSlope (p k F R S d L a b Z : PTm n) :=
  let q := pw p k
  let N := wordLength d L
  jetMul q F R S N (velocityTaylor p k F R S d L a b Z) (jetScale q F N (p * pred q) Z)
ipra_subst taylorSlope [subst_velocityTaylor,subst_jetMul,subst_jetScale,subst_wordLength,pw]

theorem cleared_taylor_log_rows (p k F R S d a b : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (hb : Γ ⊢[PRAAx] coeffScale (pw p k) F one b ≐ b) :
    let q := pw p k
    let C := clearedCurve p k F R S a b d
    Γ ⊢[PRAAx] taylorLogRows readT readV q F R S d C C (p * pred q) := by
  dsimp only
  unfold taylorLogRows
  ipra_enter [hi] with [hp,hq,hF,hR,hb] using [subst_prime,pw,subst_coeffScale,subst_clearedCurve]
  exact cleared_log_scalar _ _ _ _ _ _ _ _ _ hp hq hF hR hb hi

theorem log_euler_theta_taylor (p k F R S d L a b Z : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (hb : Γ ⊢[PRAAx] coeffScale (pw p k) F one b ≐ b)
    (supp : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) (pw p k) F (wordLength d L) Z)
    (linear : Γ ⊢[PRAAx] wordLinear (pw p k) F d L Z)
    (low : Γ ⊢[PRAAx] jetVanish (pw p k) F (wordLength d L) Z (FiniteSeries.wordBlock d L)) :
    Γ ⊢[PRAAx] logEuler (pw p k) F R S d L (thetaTaylor p k F R S d L a b Z)
      (taylorSlope p k F R S d L a b Z) :=
  log_euler_taylor _ _ _ _ _ _ _ _ _ _ _ _ hq hF hR supp linear low
    (cleared_taylor_log_rows _ _ _ _ _ _ _ _ hp hq hF hR hb)

theorem taylor_slope_support (p k F R S d L a b Z : PTm n)
    (supp : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) (pw p k) F (wordLength d L) Z) :
    Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) (pw p k) F (wordLength d L)
      (taylorSlope p k F R S d L a b Z) :=
  jet_support_mul _ _ _ _ _ _ _ _ _ (word_support_closed _ _)
    (taylor_at_support _ _ _ _ _ _ _ _ _ _ _ (word_mask_zero _ _) (word_support_closed _ _) supp)
    (jet_support_scale _ _ _ _ _ _ _ supp)

#print axioms cleared_taylor_log_rows
#print axioms log_euler_theta_taylor
#print axioms taylor_slope_support

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
