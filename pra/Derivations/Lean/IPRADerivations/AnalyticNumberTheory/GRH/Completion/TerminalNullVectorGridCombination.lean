import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullVectorGridColumnSums

/-! Compare the natural representatives with both columns of the derivative test. -/

set_option autoImplicit false
set_option maxHeartbeats 1150000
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

variable {Γ : List (Fm PTm 1)}

theorem combine_target (p k F M l j : PTm 1) (A : PTm 2) (B : PTm 3)
    (hl : Γ ⊢[PRAAx] lt l F) :
    Γ ⊢[PRAAx] entry (combine p k F M A (fixedColumn B j)) l ≐
      rem (inst2 (pB (kernel (weights p k A) (projection B l))) j (pairT M (var 0))) (pw p k) := by
  have h := slot_sum (Γ := Γ) p k l j A B M (var 0)
  rw [slot_inst,slot_inst] at h
  exact (weighted_vector_at _ _ _ _ _ _ _ hl).eqTrans (congrAp2 remF h.eqSymm (.eqRefl _))

theorem combine_source (p k F M c l j : PTm 1) (V : PTm 2) (A : PTm 3)
    (hp : Γ ⊢[PRAAx] prime p) (hl : Γ ⊢[PRAAx] lt l F) :
    Γ ⊢[PRAAx] entry (scalarVector (pw p k) F c (combine p k F M (fixedColumn A j) V)) l ≐
      rem (inst2 (pB (kernel (scaled c l V) (naturalTable p k A))) j (pairT M (var 0))) (pw p k) := by
  have h := retained_sum (Γ := Γ) p k c l j V A M (var 0)
  rw [slot_inst,slot_inst,slot_inst] at h
  have pos := Common.pos_pw (Common.pos_of_two_le hp.andE₁) k
  unfold combine
  ipra_rw [scalar_vector_at _ _ _ _ _ hl,weighted_vector_at _ _ _ _ _ _ _ hl,h]
  exact rem_mul_congr pos (.eqRefl _) (Division.rem_idempotent pos)

#print axioms combine_target
#print axioms combine_source

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.VectorGrid
