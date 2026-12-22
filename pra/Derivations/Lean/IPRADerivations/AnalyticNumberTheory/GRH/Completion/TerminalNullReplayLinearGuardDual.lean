import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplayLinearGuardIdentity

/-! For the lifted substitution, it suffices to test the transposed series at the common precision. -/

set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplayLinear

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthResidueSums (weightedVector subst_weightedVector weighted_vector_at)
open HeckeColengthResidueAlgebra (packed_vectors_eq_of_entries)
open Primes (prime)
open TerminalFillingTraceLabelCounts (degreeCounts subst_degreeCounts)
open TerminalFillingKronecker (substitutedExponent totalDegree)
open MinorSubst (degreeWord subst_degreeWord)
open VectorJet (rowVector factors fixedRow fixed_row_at fixedColumn fixed_column_at)
open HeckeColengthResidueSums (scalarVector scalar_vector_at subst_scalarVector coordinateBody coordinate_body_at)
open TerminalJetResidueProducts (rem_sum_factor)
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open TerminalModelNumerals (Generated)
open TerminalModelInstances (all_iff)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)
open TerminalFillingTraceLabelCounts (traceHeightSum)
open TerminalJetDivisibility (coefficient)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def dualTest (a : FamilyNetwork 1) (Ω : Set (Fm PTm 1))
    (P R U b S V r J : PTm 1) (T : PTm 2) (C : PTm 3) : Prop :=
  let d := traceHeightSum V r r
  let N := slotCount a.Q b
  let K := commonOrder a.p d J T
  let q := pw a.p (succ P)
  ∀ i : PTm 1, lt i (slotTerms b S V r) ∈ Ω →
    (coefficient (slotFilling b S V r) r d i ≐ GaussianRationalHorner.qzero) ∉ Ω →
    (totalDegree (degreeCounts (succ d) i N) N ≐ d) ∈ Ω →
    (∀ j : PTm 1, lt j J ∈ Ω → degreeWord d U j d ∈ Ω →
      let B := LiftSubst.coeff q a.degree (LiftSubst.expanded a.p a.degree a.S P R d U N i) j
      (scalarVector q a.degree (multiplicity d N i) B ≐
        scalarVector q a.degree (multiplicity d U j) (inst3 C j i (var 0))) ∈ Ω) ∧
    (dualColumn a.p K a.degree d U i J T C ≐ sequence zero a.degree zero) ∈ Ω

theorem common_rows_of_dual {M : PRAModel} {x : M.V} (a : FamilyNetwork 1) (g : Generated M x)
    (H P R U b S V r J : PTm 1) (T : PTm 2) (C : PTm 3)
    (hp : prime a.p ∈ theory M x)
    (wide : lt (pw (succ (traceHeightSum V r r)) U * traceHeightSum V r r * slotCount a.Q b)
      J ∈ theory M x)
    (enough : le (H + VectorGrid.depth (succ H + guardDigits a.p T J) J zero) P ∈ theory M x)
    (test : dualTest a (theory M x) P R U b S V r J T C) :
    commonRows a (theory M x) b S V r T (substitution a P b (traceHeightSum V r r) R U) J := by
  intro i hi live degree
  let d := traceHeightSum V r r
  let N := slotCount a.Q b
  obtain ⟨eq,z⟩ := test i hi live degree
  have read := axis_of_entries g a.p a.degree a.S P R d U N i J C eq
  have ctx := prepend hp (prepend degree (prepend wide (prepend enough (prepend read (prepend z
    (by simp [Uses] : Uses (theory M x) []))))))
  have hk := common_order_room a.p d U N i J H P T
    (item ctx 0) (item ctx 1) (item ctx 2) (item ctx 3)
  exact close (maximal M x) ctx ((dual_identity a.p a.degree a.S P R d U N i _ J T C
    (item ctx 0) hk (item ctx 1) (item ctx 4)).eqSymm.eqTrans (item ctx 5))

#print axioms common_rows_of_dual

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplayLinear
