import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullWideJetSource

/-! Use the original Schur row in the adjoint identity at any larger width. Only the source has a zero tail. -/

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

variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)

theorem wider_pairing (g : Generated M x) (A : PTm 2) (s d U : PTm 1) (G : PTm 2)
    (J : PTm 1) (wide : le (commonWidth A s d a.fullWords) J ∈ theory M x)
    (f : ZB) (y : PTm 1) :
    let K := fillingMatrix A s d
    let F := jetFunctional d U G
    (a.rationalSchur (a.changedRow A s d U G) f y ≐
      TerminalJetChain.pairing (changeWeights a a.pivotMatrix K a.fullWords f y) F J (var 0)) ∈ theory M x := by
  intro K F
  let B := a.schurPolynomial a.pivotMatrix f y
  let Z := applyRows F K J
  have nil : Uses (theory M x) [] := by simp [Uses]
  have eq : (TerminalJetChain.pairing B (a.rawJets A s d U G) a.fullWords (var 0) ≐
      TerminalJetChain.pairing B Z a.fullWords (var 0)) ∈ theory M x := by
    refine Blend.sum_in_model g _ _ _ _ _ ?_
    intro v hv
    rw [multiply_at,multiply_at]
    have ctx := prepend wide (prepend hv nil)
    exact close (maximal M x) ctx (multiply_congr (.eqRefl _)
      (a.raw_at_wider A s d U G J (item ctx 0) v (item ctx 1)))
  have ctx := prepend eq nil
  refine close (maximal M x) ctx ?_
  refine (transpose_basis a (a.rawJets A s d U G) a.pivotMatrix a.fullWords f y).eqTrans
    ((item ctx 0).eqTrans ?_)
  exact (transpose_basis a Z a.pivotMatrix a.fullWords f y).eqSymm.eqTrans
    (transpose_twice a F a.pivotMatrix K a.fullWords J f y)

#print axioms wider_pairing

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.FamilyNetwork
