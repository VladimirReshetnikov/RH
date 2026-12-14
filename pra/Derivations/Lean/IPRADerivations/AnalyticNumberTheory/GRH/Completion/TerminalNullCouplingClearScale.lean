import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingUniformDegree

/-! The degree bound clears the prime part of the corrected exponential weight
for every term in the same source expansion. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open GaussianRationalSyntheticBounds (natCode)
open RationalArithmetic (multiply)
open RationalDeterminantPrimeIntegral (integral)
open TerminalJetExponential (divisor)
open Valuation (val)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem unit_scale_degree (p D d L c : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hD : Γ ⊢[PRAAx] le one D)
    (hL : Γ ⊢[PRAAx] le (L + L) d) (hc : Γ ⊢[PRAAx] integral p c) :
    Γ ⊢[PRAAx] integral p (multiply (natCode (pw p d)) (unitScale p D d L c)) := by
  have bound := scale_loss_degree p D d L hp hD hL
  refine unit_scale_paid _ _ _ _ _ _ hp hc ?_
  refine le_trans (Common.le_add_monus _ (scaleDebit p D d L)) ?_
  exact le_congr (.eqRefl _) (add_comm _ _) (add_le_add_left _ bound)

#print axioms unit_scale_degree

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
