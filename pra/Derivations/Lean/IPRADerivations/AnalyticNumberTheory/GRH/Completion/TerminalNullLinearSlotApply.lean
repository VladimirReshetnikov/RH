import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLinearSlotAssignment

/-! Applying every sparse row reconstructs the original slot assignment
as a coded sequence, including when the source dimension vanishes. -/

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
open LeanProofs.IPRA.Foundations.SequenceComposition (sequence_congr_bounded)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def linearApplyBody : PTm 2 :=
  let u := sndT (var 1)
  linearForm (fstT (var 1)) (fstT u) (sndT u) (var 0)

def linearApply (M x m U : PTm n) :=
  sequence linearApplyBody U (pairT M (pairT x m))
ipra_subst linearApply

theorem linear_apply_body_at (M x m i : PTm n) :
    Γ ⊢[PRAAx] inst2 linearApplyBody i (pairT M (pairT x m)) ≐ linearForm M x m i := by
  ipra_eval [linearApplyBody,subst_linearForm]

theorem linear_apply_at (M x m U i : PTm n) (hi : Γ ⊢[PRAAx] lt i U) :
    Γ ⊢[PRAAx] entry (linearApply M x m U) i ≐ linearForm M x m i :=
  (sequence_decode _ hi).eqTrans (linear_apply_body_at M x m i)

theorem linear_assignment (x Y G C m Q N : PTm n) :
    Γ ⊢[PRAAx] linearApply (linearMatrix Y G C m Q N) x m (slotCount Q N) ≐
      assignment (sites x Q N m) Y G C m Q N := by
  refine sequence_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hi] using [subst_pairT,subst_linearMatrix,subst_sites,subst_data,subst_slotCount]
  exact (linear_apply_body_at _ _ _ _).eqTrans
    ((linear_form_at _ _ _ _ _ _ _ _ hi).eqTrans (sequence_decode valueBody hi))

#print axioms linear_apply_body_at
#print axioms linear_apply_at
#print axioms linear_assignment

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst
