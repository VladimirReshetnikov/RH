import IPRADerivations.Algebra.DividedPowers.OrdinaryRecovery
import IPRADerivations.Algebra.FiniteSeries.JetRescaleInitial
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaClearedCurve
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaFactorInputs
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaCurveConstant
import IPRADerivations.Algebra.FiniteSeries.MonomialOrder

/-! # Removing the square from a marked theta comparison

At an odd prime the two normalized theta series can be recovered
from their squares. The correcting factor is a nonnegative power
of the horizontal multiplier with the same truncation. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open Primes (prime)
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Algebra.DividedPowers
open LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing
open ModularArithmetic (recoveryExponent)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem marked_curve_factor (p k F R S X d a A r h H : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le one k)
    (odd : Γ ⊢[PRAAx] rem p two ≐ one)
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F)) :
    let q := pw p k
    let hq := le_trans hp.andE₁ (le_base_pw hk)
    let b : TableContext Γ := ⟨q,F,R,S,succ d,hq,hF,hR⟩
    let T := curveSeries p k F R S X d
    let Y := jetRescale q F R S (succ d) r (T A H)
    ∀ D : Jet b, ofJet b Y ^ 2 = ofJet b (T a h) ^ 2 * D →
      ofJet b Y = ofJet b (T a h) * jetPow b D (recoveryExponent p k (succ d) two) := by
  intro q hq b T Y D eq
  have h₃ := PhiLower.three_le_of_odd_prime hp odd
  have rem2 := (Division.div_mod_of_lt (Common.pos_of_two_le hp.andE₁) h₃).andE₂
  have hm : Γ ⊢[PRAAx] neg (dvd p two) :=
    .impI ((Common.ne_of_lt Common.one_le_two).impE (Prf.eqSymm (rem2.wk.eqSymm.eqTrans Prf.hyp0)))
  have init (z t : PTm n) : Γ ⊢[PRAAx] entry (T z t) zero ≐ coeffUnit q F R S :=
    jet_rescale_initial _ _ _ _ _ _ _ hq hF hR (split_series_initial _ _ _ _ _ _ _ _ hp hq hF hR)
  refine jetPow_factor b p k two Y (T a h) D rfl hp hk (Common.one_le_succ d) hm
    (jet_rescale_initial _ _ _ _ _ _ _ hq hF hR (init A H)) (init a h) ?_
  rw [jetPow_two,jetPow_two]
  exact eq

#print axioms marked_curve_factor

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
