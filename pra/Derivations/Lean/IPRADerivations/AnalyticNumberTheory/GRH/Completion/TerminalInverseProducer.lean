import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGramProducer
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLocalSingleRank
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalInverseCheck

/-! Use the actual rank tests in the aggregate producer. One global
rank gives the scalar inverse, and one rank per prime suffices for
each local change of basis. -/

set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 5000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence_length)
open TerminalGramProducer (Rates)
open TerminalInverseColumn (regular inverse)
open TerminalLocalHeight (Budget)
open TerminalOriginalPrimeExponent (SourceData)

namespace TerminalCorrectedGram.Data

variable {n : ℕ} {Γ : List (Fm PTm n)} (a : Data n)

def full (r : PTm n) := regular (a.A r) a.degree

theorem inverse_of_rank (r : PTm n) (hm : Γ ⊢[PRAAx] le one a.degree) (h : Γ ⊢[PRAAx] a.full r) :
    Γ ⊢[PRAAx] a.unitTest (a.H r) (inverse (a.A r) a.degree) := by
  have rows := (a.input_at r hm).andE₂
  exact TerminalInverseCheck.check a.F (a.H r) a.degree hm (sequence_length _ _ _) rows.andE₁ rows.andE₂ h

#print axioms inverse_of_rank

end TerminalCorrectedGram.Data

namespace TerminalCorrectedProducer.Input

variable {Γ : List (Fm PTm 1)} (a : Input) (r : PTm 1) (s : SourceData) (b : Budget) (D : PTm 1)

theorem completed_of_rank (z : Rates) (W K J : PTm 1)
    (hm : Γ ⊢[PRAAx] le one a.field.degree) (hh : Γ ⊢[PRAAx] le one a.field.rowCount)
    (hr : Γ ⊢[PRAAx] le r a.field.columnCount) (hD : Γ ⊢[PRAAx] le one D)
    (rank : Γ ⊢[PRAAx] a.field.full r) (sep : Γ ⊢[PRAAx] a.field.separable W)
    (pos : Γ ⊢[PRAAx] z.positive) (pay : Γ ⊢[PRAAx] a.affordable r b D z)
    (bounds : Γ ⊢[PRAAx] a.samples r z W K J) (places : Γ ⊢[PRAAx] a.localTests r s) :
    Γ ⊢[PRAAx] (a.data r s b D).sizes r :=
  a.completed r s b D z _ W K J hm hh hr hD (a.field.inverse_of_rank r hm rank)
    sep pos pay bounds (a.finite_of_tests r s places)

#print axioms completed_of_rank

end TerminalCorrectedProducer.Input
end LeanProofs.IPRA.AnalyticNumberTheory.GRH
