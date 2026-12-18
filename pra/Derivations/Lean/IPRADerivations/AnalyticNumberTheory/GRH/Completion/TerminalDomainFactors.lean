import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalDomainProducer
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicNonzero

/-! # Nonvanishing of the corrected Gram element -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open_ipra

namespace TerminalCorrectedGram.Data

variable {n : ℕ} {Γ : List (Fm PTm n)} (a : Data n) (r : PTm n)

def factorsLive :=
  TerminalDomainFactors.live a.D a.degree ⋏
  (a.auxiliary r ≐ zero ⋎ TerminalDomainFactors.live a.G a.degree) ⋏
  TerminalDomainFactors.live a.Z a.degree

theorem live_of_factors (hm : Γ ⊢[PRAAx] le one a.degree)
    (field : Γ ⊢[PRAAx] a.fieldTest) (h : Γ ⊢[PRAAx] a.factorsLive r) :
    Γ ⊢[PRAAx] a.live r :=
  TerminalDomainFactors.combined a.F a.D a.G a.Z a.degree (a.auxiliary r) hm field
    (TerminalCrossScalar.ready _ _ _ _ _ hm).andE₂.andE₂ (TerminalCrossScalar.shaped _ _)
    (TerminalCrossScalar.shaped _ _) h.andE₁ h.andE₂.andE₁ h.andE₂.andE₂

#print axioms live_of_factors

end TerminalCorrectedGram.Data
end LeanProofs.IPRA.AnalyticNumberTheory.GRH
