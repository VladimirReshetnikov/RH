import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullChangeLiveCoefficient
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSourceEvaluationReading
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorSourceDistinct

/-! # A live filling behind a nonzero changed entry

The first search picks a word in the original family. Its coefficient
at the result of the second search is nonzero. This witness uses the
actual records of the target filling. -/

set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 9200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.FamilyNetwork

open_ipra
open LeanProofs.IPRA.Analysis.RationalPrimeValuation (nonzero)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open TerminalJetDivisibility (factorialTerms)
open SourceEvaluation (fillings fillings_at)
open MinorSource (width)

variable {Γ : List (Fm PTm 1)} (a : FamilyNetwork 1)

theorem live_filling (E V G C t b d U i : PTm 1) (L : PTm 2)
    (hi : Γ ⊢[PRAAx] lt i a.words) :
    let F := fillings (MinorSource.records a.records E V G C t a.Q b) a.records a.Q
    let s := width a.records a.Q
    let w := a.liveWord F s d U L i
    let j := jetIndex (inst2 F w (var 0)) s d (factorialTerms (TerminalJetDivisibility.exponents d U) U) L
    (Γ ⊢[PRAAx] nonzero (entry (a.changedRow F s d U L) i)) →
    (Γ ⊢[PRAAx] MinorSource.live a.records E V G C t a.Q b w d j) := by
  intro F s w j nz
  have h := a.live_word_coefficient F s d U L i hi nz
  refine .andI h.andE₁ ?_
  rw [← fillings_at]
  exact h.andE₂.andE₂

#print axioms live_filling

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.FamilyNetwork
