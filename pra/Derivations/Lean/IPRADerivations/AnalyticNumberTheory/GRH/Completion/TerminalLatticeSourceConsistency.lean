import IPRADerivations.Analysis.Polynomials.RootFinding.Deflation.GaussianSeparatedLabels
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSourceMatching

/-! A fixed label identifies the same root through an intermediate list.
Only the last list needs a separation test. The precision of the final
estimate is that of the intermediate-to-final comparison. -/

set_option autoImplicit false
set_option maxHeartbeats 390000
set_option maxRecDepth 7100

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSource

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalSeparatedDeflation (separation)
open TerminalGeneratorProduct (paired pick)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def marked (A B m R i : PTm n) := entry B (pick A B m R i)
ipra_subst marked

theorem consistent (A B C m Q R D i : PTm n)
    (hc : Γ ⊢[PRAAx] length C ≐ m) (hq : Γ ⊢[PRAAx] le one Q)
    (sep : Γ ⊢[PRAAx] separation C Q)
    (late : Γ ⊢[PRAAx] lt ((one+one+one)*Q) R)
    (deep : Γ ⊢[PRAAx] le R D) (hi : Γ ⊢[PRAAx] lt i m)
    (ab : Γ ⊢[PRAAx] paired A B m R) (ac : Γ ⊢[PRAAx] paired A C m R)
    (bc : Γ ⊢[PRAAx] paired B C m D) :
    Γ ⊢[PRAAx] distanceBounded (marked A B m R i) (marked A C m R i) one D := by
  ipra_specialize ab at i as b with [hi] using [paired]
  ipra_specialize ac at i as c with [hi] using [paired]
  let j := pick A B m R i
  have hj : Γ ⊢[PRAAx] lt j m := b.andE₁
  ipra_specialize bc at j as t with [hj] using [paired]
  exact GaussianRationalSeparatedDeflation.refine_label hc hq sep late deep c.andE₁ t.andE₁
    b.andE₂ c.andE₂ t.andE₂

#print axioms consistent

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSource
