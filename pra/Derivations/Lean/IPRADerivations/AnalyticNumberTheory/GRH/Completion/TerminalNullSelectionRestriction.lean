import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSelectionRectangle
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullTransportSelectors

/-! Restrict a simultaneous preservation statement to a smaller live
rectangle. In the same step the original matrix can be replaced by
any matrix with the same entries on that rectangle. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem selected_det_agree (p F S H U W m N R h : PTm n)
    (same : Γ ⊢[PRAAx] directionRectangle U W m N)
    (hr : Γ ⊢[PRAAx] selectorRange R h m) (hh : Γ ⊢[PRAAx] le h N) :
    Γ ⊢[PRAAx] liftDet p F S H (selectedDirections U R h) h ≐
      liftDet p F S H (selectedDirections W R h) h := by
  ipra_rw [selected_directions_agree U W m N R h same hr hh] using [subst_liftDet]

theorem restrict_selectors_at (p F S H V U W M L m N h R : PTm n)
    (preserved : Γ ⊢[PRAAx] selectorsPreserved p F S H V U M L)
    (same : Γ ⊢[PRAAx] directionRectangle U W m N)
    (hm : Γ ⊢[PRAAx] le m M) (hN : Γ ⊢[PRAAx] le N L)
    (hr : Γ ⊢[PRAAx] selectorRange R h m) (hh : Γ ⊢[PRAAx] le h N) :
    Γ ⊢[PRAAx] liftDet p F S H (selectedDirections (entry V h) R h) h ≐
      liftDet p F S H (selectedDirections W R h) h :=
  (selectors_preserved_at p F S H V U M L h R preserved (le_trans hh hN)
    (selector_range_mono R h m M hr hm)).eqTrans (selected_det_agree _ _ _ _ _ _ _ _ _ _ same hr hh)

theorem restrict_selectors (p F S H V U W M L m N : PTm n)
    (preserved : Γ ⊢[PRAAx] selectorsPreserved p F S H V U M L)
    (same : Γ ⊢[PRAAx] directionRectangle U W m N)
    (hm : Γ ⊢[PRAAx] le m M) (hN : Γ ⊢[PRAAx] le N L) :
    Γ ⊢[PRAAx] selectorsPreserved p F S H V W m N := by
  unfold selectorsPreserved preservedAt
  ipra_enter [hh,hr] with [preserved,same,hm,hN] using [subst_selectorsPreserved,
    subst_directionRectangle,subst_selectorRange,subst_liftDet,subst_selectedDirections,subst_entry]
  exact restrict_selectors_at _ _ _ _ _ _ _ _ _ _ _ _ _ preserved same hm hN hr hh.andE₂

#print axioms selected_det_agree
#print axioms restrict_selectors_at
#print axioms restrict_selectors

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
