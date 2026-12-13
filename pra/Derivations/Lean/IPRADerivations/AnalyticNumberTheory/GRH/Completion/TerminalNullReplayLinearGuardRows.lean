import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplayLinearGuardProduct

/-! Twisting every matrix entry by one lifted element preserves the derivative row tests. -/

set_option autoImplicit false
set_option maxHeartbeats 1030000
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
open VectorJet (rowVector factors fixedRow fixed_row_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem twist_row {Δ : List (Fm PTm 1)} (p F S H A k J i : PTm 1) (T : PTm 2) (B : PTm 3)
    (hp : Δ ⊢[PRAAx] prime p) (hF : Δ ⊢[PRAAx] le one F)
    (hk : Δ ⊢[PRAAx] le k (succ H))
    (z : Δ ⊢[PRAAx] rowVector p k F T B J i ≐ sequence zero F zero) :
    Δ ⊢[PRAAx] rowVector p k F T (twist p F S H A B) J i ≐ sequence zero F zero := by
  refine weighted_product (factors T p k J) (fixedRow B i) (fixedRow (twist p F S H A B) i)
    p F S H A J (var 0) k hp hk ?_ z
  refine lift_weighted _ _ _ _ _ _ _ _ _ _ _ _ hp hF ?_
  ipra_enter [_hj]
  refine .andI (.eqRefl _) ?_
  simp only [fixed_row_at,twist_at,MinorLift.substitute_slot,Syn.shift]
  exact .eqRefl _

theorem row_precision_at {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)
    (H U b V r J P i : PTm 1) (T : PTm 2)
    (hp : prime a.p ∈ theory M x)
    (wide : lt (pw (succ (traceHeightSum V r r)) U * traceHeightSum V r r * slotCount a.Q b)
      J ∈ theory M x)
    (enough : le (H + VectorGrid.depth (succ H + guardDigits a.p T J) J zero) P ∈ theory M x)
    (degree : (totalDegree (degreeCounts (succ (traceHeightSum V r r)) i (slotCount a.Q b))
      (slotCount a.Q b) ≐ traceHeightSum V r r) ∈ theory M x) :
    le (guardDigits a.p T J + val a.p (inst2 (slotFactor a.Q b V r) i (var 0))) (succ P)
      ∈ theory M x := by
  have ctx := prepend hp (prepend degree (prepend wide (prepend enough
    (by simp [Uses] : Uses (theory M x) []))))
  exact close (maximal M x) ctx (le_trans (LiftSubst.row_precision a.p a.Q b V r i U
    (guardDigits a.p T J) H J (item ctx 0) (item ctx 1) (item ctx 2))
      (Order.succ_le_succ (item ctx 3)))

theorem twist_rows {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)
    (H U b S V r J A P : PTm 1) (T : PTm 2) (B : PTm 3)
    (hp : prime a.p ∈ theory M x) (hF : le one a.degree ∈ theory M x)
    (wide : lt (pw (succ (traceHeightSum V r r)) U * traceHeightSum V r r * slotCount a.Q b)
      J ∈ theory M x)
    (enough : le (H + VectorGrid.depth (succ H + guardDigits a.p T J) J zero) P ∈ theory M x)
    (rows : VectorJet.rows a (theory M x) b S V r T B J) :
    VectorJet.rows a (theory M x) b S V r T (twist a.p a.degree a.S P A B) J := by
  intro i hi live degree
  have hk := row_precision_at a H U b V r J P i T hp wide enough degree
  have ctx := prepend hp (prepend hF (prepend hk (prepend (rows i hi live degree)
    (by simp [Uses] : Uses (theory M x) []))))
  exact close (maximal M x) ctx (twist_row a.p a.degree a.S P A _ J i T B
    (item ctx 0) (item ctx 1) (item ctx 2) (item ctx 3))

#print axioms twist_row
#print axioms row_precision_at
#print axioms twist_rows

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplayLinear
