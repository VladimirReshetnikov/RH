import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLinearSlotMatrix

/-! At a direction used by a column, the sparse coefficient is the
row scale times the transformed direction entry. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalMatrixFiniteSums (scalarDot)
open GaussianRationalRowIndependence (transpose)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem linear_matrix_direction (Y G C m Q N s h k b a : PTm n)
    (hs : Γ ⊢[PRAAx] lt s Q) (hh : Γ ⊢[PRAAx] lt h N)
    (hk : Γ ⊢[PRAAx] lt k h) (hb : Γ ⊢[PRAAx] lt b N) (ha : Γ ⊢[PRAAx] lt a m) :
    Γ ⊢[PRAAx] cell (linearMatrix Y G C m Q N) (columnSlot N s h k b) a ≐
      pairT (address N m s b a) (qmul (cell (entry C s) h b)
        (scalarDot (entry Y s) (transpose (cell G s h) h h) h a k)) := by
  have idx := slot_indices N s h k b hh hk hb
  refine (linear_matrix_at _ _ _ _ _ _ _ _ (column_slot_lt _ _ _ _ _ _ hs hh hk hb) ha).eqTrans ?_
  dsimp only [linearIndex,linearWeight]
  ipra_rw [idx.andE₁,idx.andE₂.andE₁,idx.andE₂.andE₂.andE₁,idx.andE₂.andE₂.andE₂] using
    [subst_address,subst_cell,subst_entry,subst_newDirections,subst_qmul]
  exact congrPairT (.eqRefl _) (qmul_congr (.eqRefl _) (new_direction_at _ _ _ _ _ _ ha hk))

#print axioms linear_matrix_direction

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst
