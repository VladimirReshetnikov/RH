import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReductionEntry

/-! Compute the projected coefficient by a single rational sum over the masked retained products. -/

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.FamilyNetwork

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory of_derivation)
open Primes (prime)
open RationalPrimeDivisibility (agreeing_terms_in_model)
open RationalFiniteFubini (column)

variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)
    (hp : prime a.p ∈ theory M x) (ok : a.valid (theory M x))
    (P b l : PTm 1)
    (hl : lt l a.degree ∈ theory M x)

def retainedCoefficient (A : PTm 2) (s d j : PTm 1) :=
  column (TerminalJetChain.first (a.retainedScalar P b l) (fillingMatrix A s d))
    j a.fullWords (var 0 : PTm 1)

include hp ok hl

theorem retained_coefficient_agrees (A : PTm 2) (s d j : PTm 1) :
    agreesAt a.p (succ (succ P)) (a.retainedCoefficient P b l A s d j)
      (fstT (a.projectedCoefficient P b l (fillingMatrix A s d) j)) ∈ theory M x := by
  let L := a.retainedScalar P b l
  let R := a.schurPolynomial a.pivotMatrix (a.projectedLift P b l) (var 0)
  have h := agreeing_terms_in_model (M := M) (x := x) L R a.p (succ (succ P)) a.fullWords (var 0) (var 0)
    (fun i hi => a.retained_scalar_agrees hp ok P b l i hl hi)
  have e := a.projected_real (M := M) (x := x) P b l (fillingMatrix A s d) j
  unfold changeWeights at e
  rw [column_action_at, slot_inst] at e
  exact of_derivation (ipra_uses [hp, h, e]) (agree_congr (.eqRefl _) Prf.hyp2
    (agree_filling_column L R A s d a.p _ a.fullWords j (var 0) Prf.hyp0 Prf.hyp1))

#print axioms retained_coefficient_agrees

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.FamilyNetwork
