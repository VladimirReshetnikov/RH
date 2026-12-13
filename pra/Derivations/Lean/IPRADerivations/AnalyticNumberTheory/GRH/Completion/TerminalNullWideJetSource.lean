import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReductionEstimate
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullBlendMatch

/-! Retain extra columns after the last source coefficient without changing any source derivative. -/

set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.FamilyNetwork

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open TerminalModelGuard (theory maximal)
open TerminalModelNumerals (Generated)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)
open Primes (prime)
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open TerminalJetExponential (scales)
open RationalPrimeValuation (nonzero)
open TerminalFillingTraceLabelCounts (traceHeightSum)
open TerminalJetDivisibility (factorialTerms)
open TerminalFillingPolynomialProduct (fillingHorizon)
open TerminalJetChain (pairing multiply_at)
open RationalAlgebra (multiply_congr)

variable {Γ : List (Fm PTm 1)}

variable (a : FamilyNetwork 1) (A : PTm 2) (s d U : PTm 1) (G : PTm 2)

theorem raw_at_wider (J : PTm 1) (wide : Γ ⊢[PRAAx] le (commonWidth A s d a.fullWords) J)
    (v : PTm 1) (hv : Γ ⊢[PRAAx] lt v a.fullWords) :
    Γ ⊢[PRAAx] inst2 (a.rawJets A s d U G) v (var 0) ≐
      inst2 (applyRows (jetFunctional d U G) (fillingMatrix A s d) J) v (var 0) := by
  let F := inst2 A v (var 0 : PTm 1)
  let c := factorialTerms (TerminalJetDivisibility.exponents d U) U
  have width := le_trans (width_covered A s d a.fullWords v hv) wide
  have tail := jet_tail (Γ := Γ) F s d c G (monus J (succ (fillingHorizon F (succ d) s)))
    (var 0 : PTm 1)
  simp only [jetWidth,slot_inst] at tail
  have h := row_jet_value (Γ := Γ) A s d U G v J (var 0 : PTm 1)
  rw [apply_rows_at,slot_inst]
  rw [slot_inst] at h
  exact (a.raw_at A s d U G v hv).eqTrans
    (h.eqTrans ((RationalSumSegments.sum_congr _ (eq_add_of_le width) (.eqRefl _)).eqTrans tail)).eqSymm

#print axioms raw_at_wider

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.FamilyNetwork
