import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullVectorGridCombination

/-! Replace a polynomial row by its value under a congruence before summing. -/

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

theorem source_term (V W : PTm 2) (A : PTm 3) (c l : PTm 1) (J q x z i : PTm n)
    (hq : Γ ⊢[PRAAx] le one q)
    (h : Γ ⊢[PRAAx] rem (value (rowB A) J (pairT i x) z) q ≐ rem (inst2 W i x) q) :
    Γ ⊢[PRAAx] rem (inst2 (oB (evaluated (scaled c l V) A)) i (pairT J (pairT z x))) q ≐
      rem (inst1 c x * inst2 (coordinateBody W V) i (pairT x (inst1 l x))) q := by
  ipra_rw [row_term]
  rw [scaled_at]
  refine (rem_mul_congr (Common.pos_of_one_le hq) (.eqRefl _) h).eqTrans ?_
  refine congrAp2 remF (Prf.eqTrans ?_ (congrMul (.eqRefl _) (coordinate_body_at W V x i _).eqSymm))
    (.eqRefl _)
  exact (mul_assoc _ _ _).eqTrans (congrMul (.eqRefl _) (mul_comm _ _))

theorem slot_term (w X : PTm 2) (B : PTm 3) (l : PTm 1) (J q x z i : PTm n)
    (hq : Γ ⊢[PRAAx] le one q)
    (h : Γ ⊢[PRAAx] rem (value (rowB (projection B l)) J (pairT i x) z) q ≐
      rem (entry (inst2 X i x) (inst1 l x)) q) :
    Γ ⊢[PRAAx] rem (inst2 (oB (evaluated w (projection B l))) i (pairT J (pairT z x))) q ≐
      rem (inst2 (coordinateBody w X) i (pairT x (inst1 l x))) q := by
  ipra_rw [row_term]
  exact (rem_mul_congr (Common.pos_of_one_le hq) (.eqRefl _) h).eqTrans
    (congrAp2 remF (coordinate_body_at w X x i _).eqSymm (.eqRefl _))

#print axioms source_term
#print axioms slot_term

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.VectorGrid
