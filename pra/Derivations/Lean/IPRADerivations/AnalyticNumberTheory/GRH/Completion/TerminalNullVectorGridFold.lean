import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullVectorGridRowValues

/-! Express evaluations of both column polynomials as coordinates of sums of lifted vectors. -/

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

theorem source_fold (V W : PTm 2) (A : PTm 3) (c l : PTm 1) (F M J q x z : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hl : Γ ⊢[PRAAx] lt (inst1 l x) F)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift M) ⟶
      rem (value (rowB A) (Syn.shift J) (pairT (var 0) (Syn.shift x)) (Syn.shift z)) (Syn.shift q) ≐
      rem (inst2 W (var 0) (Syn.shift x)) (Syn.shift q))) :
    Γ ⊢[PRAAx] rem (value (pB (kernel (scaled c l V) A)) J (pairT M x) z) q ≐
      entry (scalarVector q F (inst1 c x) (weightedVector W V q F M x)) (inst1 l x) := by
  ipra_rw [evaluate_columns,scalar_vector_at _ _ _ _ _ hl,weighted_vector_at _ _ _ _ _ _ _ hl]
  unfold weightedCoordinate
  have pos := Common.pos_of_one_le hq
  refine Prf.eqTrans ?_ (rem_mul_congr pos (.eqRefl _) (Division.rem_idempotent pos)).eqSymm
  refine TerminalJetResidueProducts.rem_sum_factor _ _ _ _ _ _ _ hq ?_
  ipra_enter [hi] with [hq] using [subst_inst1,subst_pairT]
  exact source_term V W A c l _ _ _ _ _ hq (h.allOpen.wk.impE hi)

theorem slot_fold (w X : PTm 2) (B : PTm 3) (l : PTm 1) (F M J q x z : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hl : Γ ⊢[PRAAx] lt (inst1 l x) F)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift M) ⟶
      rem (value (rowB (projection B l)) (Syn.shift J) (pairT (var 0) (Syn.shift x))
        (Syn.shift z)) (Syn.shift q) ≐
      rem (entry (inst2 X (var 0) (Syn.shift x)) (Syn.shift (inst1 l x))) (Syn.shift q))) :
    Γ ⊢[PRAAx] rem (value (pB (kernel w (projection B l))) J (pairT M x) z) q ≐
      entry (weightedVector w X q F M x) (inst1 l x) := by
  ipra_rw [evaluate_columns,weighted_vector_at _ _ _ _ _ _ _ hl]
  refine rem_sum_congr _ _ _ _ _ (Common.pos_of_one_le hq) ?_
  ipra_enter [hi] with [hq] using [subst_inst1,subst_pairT]
  have e := h.allOpen.wk.impE hi
  simp only [Syn.shift,subst_inst1] at e
  exact slot_term w X B l _ _ _ _ _ hq e

#print axioms source_fold
#print axioms slot_fold

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.VectorGrid
