import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalInverseProducer
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalEulerRank

/-! Aggregate price and local checks with no inverse or separability
coefficients among the input programs. The derivative test uses only
the modulus, so the same computed separator serves all three samples. -/

set_option autoImplicit false
set_option maxHeartbeats 320000
set_option maxRecDepth 5000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalCorrectedProducer.Input

open_ipra
open TerminalGramProducer (Rates)
open TerminalLocalHeight (Budget)
open TerminalOriginalPrimeExponent (SourceData)

variable {Γ : List (Fm PTm 1)} (a : Input) (r : PTm 1) (s : SourceData) (b : Budget) (D : PTm 1)

def rankSamples (z : Rates) (K J : PTm 1) :=
  a.samples r z a.field.separator K J

theorem of_ranks (z : Rates) (K J : PTm 1)
    (hm : Γ ⊢[PRAAx] le one a.field.degree) (hh : Γ ⊢[PRAAx] le one a.field.rowCount)
    (hr : Γ ⊢[PRAAx] le r a.field.columnCount) (hD : Γ ⊢[PRAAx] le one D)
    (rank : Γ ⊢[PRAAx] a.field.full r) (sep : Γ ⊢[PRAAx] a.field.eulerRank)
    (pos : Γ ⊢[PRAAx] z.positive) (pay : Γ ⊢[PRAAx] a.affordable r b D z)
    (bounds : Γ ⊢[PRAAx] a.rankSamples r z K J) (places : Γ ⊢[PRAAx] a.localTests r s) :
    Γ ⊢[PRAAx] (a.data r s b D).sizes r :=
  a.completed_of_rank r s b D z a.field.separator K J hm hh hr hD rank
    (a.field.separable_of_rank hm sep) pos pay bounds places

#print axioms of_ranks

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalCorrectedProducer.Input
