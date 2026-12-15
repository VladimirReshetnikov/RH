import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLocalRemainder
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalCrossCertificate
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicBasisTest

/-! Re-export RationalMonicBasisTest for the determinant argument. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLocalBasis

export LeanProofs.IPRA.Analysis.RationalMonicBasisTest
  (test checks field bound signed)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLocalBasis

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open_ipra
open TerminalCrossScalar (ready)

namespace TerminalCrossCertificate.Model

variable {Γ : List (Fm PTm 1)} (a : Model)

def basisChecks (r : PTm 1) (b : ZT 1) :=
  let z := a.norm.ceiling r b
  TerminalLocalBasis.checks a.F z.G z.degree z.caps z.cutoff z.power

theorem places_on_basis (r : PTm 1) (b : ZT 1)
    (guards : Γ ⊢[PRAAx] (a.norm.ceiling r b).guards)
    (nz : Γ ⊢[PRAAx] (a.norm.ceiling r b).nonzero)
    (checks : Γ ⊢[PRAAx] a.basisChecks r b) :
    Γ ⊢[PRAAx] (a.norm.ceiling r b).places :=
  TerminalLocalBasis.signed _ _ _ _ _ _ guards.andE₁
    (ready a.F a.degree a.A a.k a.d guards.andE₁).andE₂.andE₂ nz checks

#print axioms places_on_basis

end TerminalCrossCertificate.Model
end LeanProofs.IPRA.AnalyticNumberTheory.GRH
