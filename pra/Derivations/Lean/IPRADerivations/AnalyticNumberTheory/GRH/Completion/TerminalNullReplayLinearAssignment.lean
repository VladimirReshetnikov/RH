import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplayLinearMatrix

/-! Evaluate the full substitution matrix by summing only the entries of the direction row. -/

set_option autoImplicit false
set_option maxHeartbeats 960000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplayLinear

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open MinorSubst (linearIndex subst_linearIndex linear_index_lt volume subst_volume)
open VectorGrid (read_row read_column)
open GaussianRationalFiberVandermonde (table subst_table table_lookup)
open LiftSubst (pointTerm point_term assignment assignment_coordinate)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem assign_at (q F Q b m L d z i l : PTm n) (hi : Γ ⊢[PRAAx] lt i (slotCount Q b))
    (hl : Γ ⊢[PRAAx] lt l F) :
    Γ ⊢[PRAAx] entry (entry (assignment q F (matrix Q b m F L) d
      (volume Q b m) z (slotCount Q b)) i) l ≐
        rem (ap2 (sumF (oB evaluated)) m
          (pairT (volume Q b m) (pairT (data b m i (entry L i) l) (pairT d z)))) q := by
  refine (assignment_coordinate _ _ _ _ _ _ _ _ _ hi hl).eqTrans (congrAp2 remF ?_ (.eqRefl _))
  refine Prf.eqTrans ?_ (fubini _ _ _ _).eqSymm
  refine sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hj] with [hi,hl] using [subst_matrix,subst_slotCount,subst_volume,subst_pairT,
    subst_data,subst_entry]
  ipra_rw [point_term,evaluated_column,power_at]
  exact congrMul (.eqRefl _) (matrix_at _ _ _ _ _ _ _ _ hi hj hl)

#print axioms assign_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplayLinear
