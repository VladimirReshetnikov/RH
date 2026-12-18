import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLocalDenominator
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLocalReduction
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLocalDeterminant
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalCrossPair
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicGram

/-! # Apply the local Gram tests to the terminal certificate -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open_ipra
open TerminalLocalDenominator (total)

namespace TerminalCrossPair.Data

variable {Γ : List (Fm PTm 1)} (a : Data)

def badDenominator := total a.F a.degree a.P a.Q a.h a.k a.d

def localChecks (r : PTm 1) (b : ZT 1) :=
  let z := a.model.norm.ceiling r b
  TerminalLocalPair.checks a.F a.degree a.P a.Q a.h a.k a.d z.caps z.cutoff z.power

theorem places (r : PTm 1) (b : ZT 1)
    (guards : Γ ⊢[PRAAx] (a.model.norm.ceiling r b).guards)
    (nz : Γ ⊢[PRAAx] (a.model.norm.ceiling r b).nonzero)
    (checks : Γ ⊢[PRAAx] a.localChecks r b) :
    Γ ⊢[PRAAx] (a.model.norm.ceiling r b).places :=
  a.model.places_on_basis r b guards nz
    (TerminalLocalPair.on_basis _ _ _ _ _ _ _ _ _ _ guards.andE₁ checks)

#print axioms places

end TerminalCrossPair.Data
end LeanProofs.IPRA.AnalyticNumberTheory.GRH
