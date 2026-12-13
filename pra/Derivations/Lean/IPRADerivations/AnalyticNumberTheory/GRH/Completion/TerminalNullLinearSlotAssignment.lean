import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLinearSlotValue

/-! Read an arbitrary output position, including all padding positions,
of the actual substitution used in the column determinant product. -/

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

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem assignment_slot (X Y G C m Q N i : PTm n)
    (hi : Γ ⊢[PRAAx] lt i (slotCount Q N)) :
    Γ ⊢[PRAAx] entry (assignment X Y G C m Q N) i ≐
      slotValue X Y G C m (slotSite N i) (slotHeight N i) (slotOrdinal N i) (slotRow N i) := by
  refine (sequence_decode valueBody (x := pairT N (data X Y G C m)) hi).eqTrans ?_
  have body : Γ ⊢[PRAAx] inst2 valueBody i (pairT N (data X Y G C m)) ≐
      decode (data X Y G C m) (slotKey N i) := by
    ipra_eval [valueBody,subst_decode,subst_slotKey]
  exact body.eqTrans (decode_at X Y G C m _ _ _ _)

theorem linear_form_at (x Y G C m Q N i : PTm n)
    (hi : Γ ⊢[PRAAx] lt i (slotCount Q N)) :
    Γ ⊢[PRAAx] linearForm (linearMatrix Y G C m Q N) x m i ≐
      entry (assignment (sites x Q N m) Y G C m Q N) i :=
  (linear_slot_value _ _ _ _ _ _ _ _ hi).eqTrans (assignment_slot _ _ _ _ _ _ _ _ hi).eqSymm

#print axioms assignment_slot
#print axioms linear_form_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst
