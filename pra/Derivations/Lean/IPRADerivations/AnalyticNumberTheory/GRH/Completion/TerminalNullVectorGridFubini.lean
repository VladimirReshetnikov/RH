import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullVectorGridKernel

/-! Evaluate the weighted polynomial by evaluating its rows before summing. -/

set_option autoImplicit false
set_option maxHeartbeats 960000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.VectorGrid

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthResidueSums (weightedVector weighted_vector_at weightedCoordinate coordinateBody
  coordinate_body_at scalarVector scalar_vector_at)
open VectorJet (residue subst_residue fixedColumn fixed_column_at weights weights_at combine)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem column_term (w : PTm 2) (A : PTm 3) (M x z j : PTm n) :
    Γ ⊢[PRAAx] inst2 (pB (evaluated w A)) j (pairT M (pairT z x)) ≐
      inst2 (monomial (pB (kernel w A))) j (pairT z (pairT M x)) := by
  ipra_rw [pB_at,power_term_at,pB_at,mul_comm _ (pw z j)]
  refine sum_scale_bounded _ _ _ _ _ _ ?_
  ipra_enter [_hi]
  ipra_rw [read_column,evaluated_at,read_column]
  ipra_ring

theorem row_term (w : PTm 2) (A : PTm 3) (J x z i : PTm n) :
    Γ ⊢[PRAAx] inst2 (oB (evaluated w A)) i (pairT J (pairT z x)) ≐
      inst2 w i x * value (rowB A) J (pairT i x) z := by
  refine (oB_at _ _ _ _).eqTrans (sum_scale_bounded _ _ _ _ _ _ ?_)
  ipra_enter [_hj]
  ipra_rw [read_row,evaluated_at,power_term_at,read_row]
  rw [kernel_at]
  ipra_ring

theorem evaluate_columns (w : PTm 2) (A : PTm 3) (M J x z : PTm n) :
    Γ ⊢[PRAAx] value (pB (kernel w A)) J (pairT M x) z ≐
      ap2 (sumF (oB (evaluated w A))) M (pairT J (pairT z x)) := by
  refine Prf.eqSymm ((fubini _ _ _ _).eqTrans (sum_congr_bounded _ _ _ _ _ ?_))
  ipra_enter [_hj]
  exact column_term _ _ _ _ _ _

#print axioms column_term
#print axioms row_term
#print axioms evaluate_columns

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.VectorGrid
