import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplayLinearNetwork
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLiftSubstRows

/-! Use the explicit matrix of substituted monomials in the adaptive comparison. -/

set_option autoImplicit false
set_option maxHeartbeats 1120000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplayLinear

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthResidueSums (weightedVector weighted_vector_at weightedCoordinate coordinateBody
  coordinate_body_at scalarVector scalar_vector_at)
open VectorJet (residue subst_residue fixedColumn fixed_column_at weights weights_at combine)
open Primes (prime)
open TerminalFillingTraceLabelCounts (traceHeightSum)
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open TerminalModelNumerals (Generated)
open TerminalModelInstances (all_iff)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)
open MinorSubst (volume)
open TerminalJetExponential (scales)
open RationalPrimeValuation (nonzero)

variable {Γ : List (Fm PTm 1)}

variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)

def substitution (P b d R U : PTm 1) : PTm 3 :=
  LiftSubst.matrix a.p a.degree a.S P R d U (slotCount a.Q b)

def atSlots (P b S V r R U z : PTm 1) :=
  let d := traceHeightSum V r r
  let N := slotCount a.Q b
  let X := LiftSubst.assignment (pw a.p (succ P)) a.degree R d U z N
  VectorGrid.slotValue a P b S V r (LiftSubst.images a.p a.degree a.S P X (succ d) N)

def comparison (Ω : Set (Fm PTm 1)) (k P b S V r : PTm 1) (A : PTm 2)
    (s R U J c : PTm 1) : Prop :=
  let d := traceHeightSum V r r
  let B := substitution a P b d R U
  ∀ l : PTm 1, lt l a.degree ∈ Ω →
    let z := VectorGrid.point a k P b l S V r A s B J c
    (entry (VectorGrid.sourceValue a P b A s d c J z) l ≐
      entry (atSlots a P b S V r R U z) l) ∈ Ω

theorem vector_tests (g : Generated M x) (hp : prime a.p ∈ theory M x)
    (k P b S V r : PTm 1) (A : PTm 2) (s R U J c : PTm 1)
    (wide : lt (pw (succ (traceHeightSum V r r)) U * traceHeightSum V r r * slotCount a.Q b)
      J ∈ theory M x)
    (leP : le k (succ P) ∈ theory M x)
    (eq : comparison a (theory M x) k P b S V r A s R U J c) :
    VectorGrid.tests a (theory M x) k P b S V r A s
      (substitution a P b (traceHeightSum V r r) R U) J c := by
  intro l hl
  let d := traceHeightSum V r r
  let N := slotCount a.Q b
  let B := substitution a P b d R U
  let z := VectorGrid.point a k P b l S V r A s B J c
  let X := LiftSubst.assignment (pw a.p (succ P)) a.degree R d U z N
  refine VectorGrid.comparison_of_match a g k P b l S V r A s B J c hp hl leP ?_
  exact ⟨LiftSubst.images a.p a.degree a.S P X (succ d) N,
    LiftSubst.slot_rows a.p a.degree a.S P R d U N (slotTerms b S V r) J l z hp hl wide,eq l hl⟩

#print axioms vector_tests

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplayLinear
