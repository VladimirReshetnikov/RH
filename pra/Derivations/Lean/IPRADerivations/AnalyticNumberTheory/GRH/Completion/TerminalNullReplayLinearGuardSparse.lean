import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplayLinearGuardCommon

/-! Use the scaled criterion directly on the sparse expansion of the lifted substitution. -/

set_option autoImplicit false
set_option maxHeartbeats 970000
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
open VectorJet (rowVector factors fixedRow)
open HeckeColengthResidueSums (scalarVector scalar_vector_at subst_scalarVector)
open Products (fact)
open TerminalJetDivisibility (factorial_terms_at exponents_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def commonTest (a : FamilyNetwork 1) (Ω : Set (Fm PTm 1)) (P R U b S V r J : PTm 1)
    (T : PTm 2) : Prop :=
  let d := traceHeightSum V r r
  let N := slotCount a.Q b
  let K := commonOrder a.p d J T
  ∀ i : PTm 1, lt i (slotTerms b S V r) ∈ Ω →
    (coefficient (slotFilling b S V r) r d i ≐ GaussianRationalHorner.qzero) ∉ Ω →
    (totalDegree (degreeCounts (succ d) i N) N ≐ d) ∈ Ω →
    (scalarVector (pw a.p K) a.degree (multiplicity d N i)
      (LiftSubst.pulled a.p a.degree a.S P R d U N i K J T) ≐ sequence zero a.degree zero) ∈ Ω

theorem scaled_pulled {Δ : List (Fm PTm 1)} (p F S P R d U N i K J : PTm 1) (T : PTm 2)
    (hp : Δ ⊢[PRAAx] prime p) (hk : Δ ⊢[PRAAx] le K (succ P))
    (wide : Δ ⊢[PRAAx] lt (pw (succ d) U * d * N) J) :
    Δ ⊢[PRAAx] scalarVector (pw p K) F (multiplicity d N i)
      (rowVector p K F T (LiftSubst.matrix p F S P R d U N) J i) ≐
      scalarVector (pw p K) F (multiplicity d N i) (LiftSubst.pulled p F S P R d U N i K J T) := by
  ipra_rw [LiftSubst.row_vector p F S P R d U N i K J T hp hk wide] using [subst_scalarVector]

variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)
    (H P R U b S V r J : PTm 1) (T : PTm 2)
    (hp : prime a.p ∈ theory M x)
    (wide : lt (pw (succ (traceHeightSum V r r)) U * traceHeightSum V r r * slotCount a.Q b)
      J ∈ theory M x)
    (enough : le (H + VectorGrid.depth (succ H + guardDigits a.p T J) J zero) P ∈ theory M x)

include hp wide enough

theorem common_rows_of_test (test : commonTest a (theory M x) P R U b S V r J T) :
    commonRows a (theory M x) b S V r T (substitution a P b (traceHeightSum V r r) R U) J := by
  intro i hi live degree
  have ctx := prepend hp (prepend degree (prepend wide (prepend enough (prepend (test i hi live degree)
    (by simp [Uses] : Uses (theory M x) [])))))
  have hk := common_order_room a.p (traceHeightSum V r r) U (slotCount a.Q b) i J H P T
    (item ctx 1) (item ctx 2) (item ctx 3)
  exact close (maximal M x) ctx
    ((scaled_pulled a.p a.degree a.S P R (traceHeightSum V r r) U (slotCount a.Q b)
      i _ J T (item ctx 0) hk (item ctx 2)).eqTrans (item ctx 4))

theorem test_at_of_common (test : commonTest a (theory M x) P R U b S V r J T) :
    testAt a (theory M x) P R U b S V r J T := by
  have rows := rows_of_common a b S V r T _ J hp
    (common_rows_of_test a H P R U b S V r J T hp wide enough test)
  intro i hi live degree
  have hk := row_precision_at a H U b V r J P i T hp wide enough degree
  have ctx := prepend hp (prepend hk (prepend wide (prepend (rows i hi live degree)
    (by simp [Uses] : Uses (theory M x) []))))
  exact close (maximal M x) ctx
    ((LiftSubst.row_vector a.p a.degree a.S P R (traceHeightSum V r r) U (slotCount a.Q b)
      i _ J T (item ctx 0) (item ctx 1) (item ctx 2)).eqSymm.eqTrans (item ctx 3))

#print axioms scaled_pulled
#print axioms common_rows_of_test
#print axioms test_at_of_common

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplayLinear
