import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullVectorGridSlotRows

/-! Fix the test point using the two concrete natural column tables. -/

set_option autoImplicit false
set_option maxHeartbeats 1310000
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

def sourceBody (P b l : PTm 1) (A : PTm 2) (s d c : PTm 1) : PTm 2 :=
  pB (kernel (scaled c l (VectorJet.samples a (succ P) b))
    (naturalTable a.p (succ P) (fillingMatrix A s d)))

def targetBody (P b l S V r : PTm 1) (B : PTm 3) : PTm 2 :=
  pB (kernel (weights a.p (succ P) (slotScalar b S V r)) (projection B l))

def point (k P b l S V r : PTm 1) (A : PTm 2) (s : PTm 1) (B : PTm 3) (J c : PTm 1) :=
  node (sourceBody a P b l A s (traceHeightSum V r r) c) (targetBody a P b l S V r B)
    a.p k J (pairT a.fullWords (var 0)) (pairT (slotTerms b S V r) (var 0))

theorem reduce_entry {p P k u v : PTm 1} (hp : Γ ⊢[PRAAx] prime p)
    (leP : Γ ⊢[PRAAx] le k (succ P)) (eq : Γ ⊢[PRAAx] u ≐ rem v (pw p (succ P))) :
    Γ ⊢[PRAAx] rem u (pw p k) ≐ rem v (pw p k) := by
  have pos := Common.pos_of_two_le hp.andE₁
  exact lower pos leP ((congrAp2 remF eq (.eqRefl _)).eqTrans
    (Division.rem_idempotent (Common.pos_pw pos _)))

theorem at_point (k P b l S V r : PTm 1) (A : PTm 2) (s : PTm 1) (B : PTm 3) (J c : PTm 1)
    (hp : prime a.p ∈ theory M x) (hl : lt l a.degree ∈ theory M x)
    (leP : le k (succ P) ∈ theory M x)
    (e :
      let z := point a k P b l S V r A s B J c
      let q := pw a.p (succ P)
      (rem (value (sourceBody a P b l A s (traceHeightSum V r r) c) J (pairT a.fullWords (var 0)) z) q ≐
       rem (value (targetBody a P b l S V r B) J (pairT (slotTerms b S V r) (var 0)) z) q) ∈ theory M x) :
    comparison (theory M x) a.p k P J (source a P b l A s (traceHeightSum V r r) c)
      (target a P b l S V r B) := by
  refine ⟨sourceBody a P b l A s (traceHeightSum V r r) c, targetBody a P b l S V r B,
    pairT a.fullWords (var 0), pairT (slotTerms b S V r) (var 0), ?_, e⟩
  intro j _
  have ctx := prepend hp (prepend hl (prepend leP (by simp [Uses] : Uses (theory M x) [])))
  constructor
  · exact close (maximal M x) ctx (reduce_entry (item ctx 0) (item ctx 2)
      (combine_source a.p (succ P) a.degree a.fullWords c l j (VectorJet.samples a (succ P) b)
        (fillingMatrix A s (traceHeightSum V r r)) (item ctx 0) (item ctx 1)))
  · exact close (maximal M x) ctx (reduce_entry (item ctx 0) (item ctx 2)
      (combine_target a.p (succ P) a.degree (slotTerms b S V r) l j (slotScalar b S V r)
        B (item ctx 1)))

#print axioms reduce_entry
#print axioms at_point

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.VectorGrid
