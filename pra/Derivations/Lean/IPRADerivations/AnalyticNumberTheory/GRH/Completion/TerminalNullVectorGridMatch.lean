import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullVectorGridPoint

/-! Reduce the comparison at the chosen point to equality of two evaluated coordinates. -/

set_option autoImplicit false
set_option maxHeartbeats 1720000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.VectorGrid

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

variable {Γ : List (Fm PTm 1)}

variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)

def sourceValue (P b : PTm 1) (A : PTm 2) (s d c J z : PTm 1) :=
  let q := pw a.p (succ P)
  let W := readings (naturalTable a.p (succ P) (fillingMatrix A s d)) J z
  scalarVector q a.degree c (weightedVector W (VectorJet.samples a (succ P) b) q a.degree a.fullWords (var 0))

def slotValue (P b S V r : PTm 1) (X : PTm 2) :=
  weightedVector (weights a.p (succ P) (slotScalar b S V r)) X (pw a.p (succ P)) a.degree
    (slotTerms b S V r) (var 0)

def pointMatch (Ω : Set (Fm PTm 1)) (P b l S V r : PTm 1)
    (A : PTm 2) (s : PTm 1) (B : PTm 3) (J c z : PTm 1) : Prop :=
  ∃ X : PTm 2, slotRows Ω B X l (slotTerms b S V r) J (pw a.p (succ P)) z ∧
    (entry (sourceValue a P b A s (traceHeightSum V r r) c J z) l ≐
      entry (slotValue a P b S V r X) l) ∈ Ω

theorem comparison_of_match (g : Generated M x)
    (k P b l S V r : PTm 1) (A : PTm 2) (s : PTm 1) (B : PTm 3) (J c : PTm 1)
    (hp : prime a.p ∈ theory M x) (hl : lt l a.degree ∈ theory M x)
    (leP : le k (succ P) ∈ theory M x)
    (cmp : pointMatch a (theory M x) P b l S V r A s B J c (point a k P b l S V r A s B J c)) :
    comparison (theory M x) a.p k P J (source a P b l A s (traceHeightSum V r r) c)
      (target a P b l S V r B) := by
  let z := point a k P b l S V r A s B J c
  obtain ⟨X,rows,eq⟩ := cmp
  have nil : Uses (theory M x) [] := by simp [Uses]
  have hq := close (maximal M x) (prepend hp nil)
    (pw_one_le (le_trans Common.one_le_two (item (prepend hp nil) 0).andE₁) (succ P))
  have slot := sampled_slot g (weights a.p (succ P) (slotScalar b S V r)) X B l
    a.degree (slotTerms b S V r) J (pw a.p (succ P)) z hq hl rows
  have ctx := prepend hq (prepend hl (prepend eq (prepend slot nil)))
  refine at_point a k P b l S V r A s B J c hp hl leP ?_
  apply close (maximal M x) ctx
  exact (sampled_source (VectorJet.samples a (succ P) b) (naturalTable a.p (succ P)
    (fillingMatrix A s (traceHeightSum V r r))) c l a.degree a.fullWords J (pw a.p (succ P)) z
    (item ctx 0) (item ctx 1)).eqTrans ((item ctx 2).eqTrans (item ctx 3).eqSymm)

#print axioms comparison_of_match

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.VectorGrid
