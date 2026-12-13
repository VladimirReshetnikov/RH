import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplayLinearGuardRows

/-! Run the sparse row test at any lift precision above the adaptive comparison depth. -/

set_option autoImplicit false
set_option maxHeartbeats 870000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplayLinear

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthResidueSums (weightedVector subst_weightedVector weighted_vector_at)
open HeckeColengthResidueAlgebra (packed_vectors_eq_of_entries)
open Primes (prime)
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)
open TerminalFillingTraceLabelCounts (traceHeightSum degreeCounts)
open TerminalFillingKronecker (totalDegree)
open Valuation (val)
open TerminalJetDivisibility (coefficient)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def testAt (a : FamilyNetwork 1) (Ω : Set (Fm PTm 1)) (P R U b S V r J : PTm 1)
    (T : PTm 2) : Prop :=
  let d := traceHeightSum V r r
  let N := slotCount a.Q b
  let D := guardDigits a.p T J
  ∀ i : PTm 1, lt i (slotTerms b S V r) ∈ Ω →
    (coefficient (slotFilling b S V r) r d i ≐ GaussianRationalHorner.qzero) ∉ Ω →
    (totalDegree (degreeCounts (succ d) i N) N ≐ d) ∈ Ω →
    let k := D + val a.p (inst2 (slotFactor a.Q b V r) i (var 0))
    (LiftSubst.pulled a.p a.degree a.S P R d U N i k J T ≐ sequence zero a.degree zero) ∈ Ω

theorem rows_of_test_at {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)
    (H P R U b S V r J : PTm 1) (T : PTm 2)
    (hp : prime a.p ∈ theory M x)
    (wide : lt (pw (succ (traceHeightSum V r r)) U * traceHeightSum V r r * slotCount a.Q b)
      J ∈ theory M x)
    (enough : le (H + VectorGrid.depth (succ H + guardDigits a.p T J) J zero) P ∈ theory M x)
    (test : testAt a (theory M x) P R U b S V r J T) :
    VectorJet.rows a (theory M x) b S V r T (substitution a P b (traceHeightSum V r r) R U) J := by
  intro i hi live degree
  have hk := row_precision_at a H U b V r J P i T hp wide enough degree
  have ctx := prepend hp (prepend hk (prepend wide (prepend (test i hi live degree)
    (by simp [Uses] : Uses (theory M x) []))))
  exact close (maximal M x) ctx
    ((LiftSubst.row_vector a.p a.degree a.S P R (traceHeightSum V r r) U (slotCount a.Q b)
      i _ J T (item ctx 0) (item ctx 1) (item ctx 2)).eqTrans (item ctx 3))

#print axioms rows_of_test_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplayLinear
