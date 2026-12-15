import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaSlopeInputs
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaSlopeProgram
import IPRADerivations.Algebra.DividedPowers.LogCorrection

/-! # The inert projection has no quadratic term

No positive degree through p survives projection onto p+1 modulo
p²−1. In particular the quadratic target vanishes for every input
velocity, including at the prime two.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.DividedPowers.Cleared (translated_slope_low)
open Primes (prime)
open TerminalRowMultiplicity (digitRows)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem inert_slope_low (q p D R S y j : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le one q)
    (hj : Γ ⊢[PRAAx] le one j) (hd : Γ ⊢[PRAAx] le j p) :
    Γ ⊢[PRAAx] slopeTarget q p D R S (CurveBranch.inert.period p) y j ≐ digitRows q D zero :=
  translated_slope_low q p D R S (MonicBasis.basis q D one) y j hp hq hj hd

theorem inert_slope_two (q p D R S y : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] slopeTarget q p D R S (CurveBranch.inert.period p) y two ≐ digitRows q D zero :=
  inert_slope_low _ _ _ _ _ _ _ hp hq Common.one_le_two hp.andE₁

#print axioms inert_slope_low
#print axioms inert_slope_two

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
