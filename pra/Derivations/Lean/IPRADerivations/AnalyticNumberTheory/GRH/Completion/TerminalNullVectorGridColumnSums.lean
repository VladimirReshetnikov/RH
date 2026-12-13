import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullVectorGridRepresentatives

/-! Identify both column sums before reduction. The outer scalar belongs to the retained source. -/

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

theorem slot_sum (p k l j : PTm 1) (A : PTm 2) (B : PTm 3) (M x : PTm n) :
    Γ ⊢[PRAAx] inst2 (pB (kernel (weights p k A) (projection B l))) (inst1 j x) (pairT M x) ≐
      ap2 (sumF (coordinateBody (weights p k A) (fixedColumn B j))) M (pairT x (inst1 l x)) := by
  refine (pB_at _ _ _ _).eqTrans (sum_congr_bounded _ _ _ _ _ ?_)
  ipra_enter [_hi] using [subst_inst1,subst_pairT]
  refine (read_column _ _ _ _).eqTrans (Prf.eqTrans ?_ (coordinate_body_at _ _ _ _ _).eqSymm)
  rw [kernel_at,projection_at]
  exact congrMul (.eqRefl _) (entry_congr (by rw [← fixed_column_at]; exact .eqRefl _) (.eqRefl _))

theorem retained_sum (p k c l j : PTm 1) (V : PTm 2) (A : PTm 3) (M x : PTm n) :
    Γ ⊢[PRAAx] inst2 (pB (kernel (scaled c l V) (naturalTable p k A))) (inst1 j x) (pairT M x) ≐
      inst1 c x * ap2 (sumF (coordinateBody (weights p k (fixedColumn A j)) V))
        M (pairT x (inst1 l x)) := by
  refine (pB_at _ _ _ _).eqTrans (sum_scale_bounded _ _ _ _ _ _ ?_)
  ipra_enter [_hi] using [subst_inst1,subst_pairT]
  refine (read_column _ _ _ _).eqTrans (Prf.eqTrans ?_
    (congrMul (.eqRefl _) (coordinate_body_at _ _ _ _ _)).eqSymm)
  rw [kernel_at,scaled_at,natural_at,← fixed_column_at,← weights_at]
  exact (mul_comm _ _).eqTrans ((mul_assoc _ _ _).eqSymm.eqTrans
    ((congrMul (mul_comm _ _) (.eqRefl _)).eqTrans (mul_assoc _ _ _)))

#print axioms slot_sum
#print axioms retained_sum

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.VectorGrid
