import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSelectionLift
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSelectionTranspose
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullTranspose

/-! A lifted left action on a rectangular site acts on each selected
minor through the very same square left action. The row selectors are
unchanged, even when some positions occur repeatedly. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem selection_det (p F S H U R h : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F) :
    Γ ⊢[PRAAx] liftDet p F S H (selectedDirections U R h) h ≐
      liftDet p F S H (directedSelection U R h) h :=
  lift_det_transpose _ _ _ _ _ _ _ hp hF (selection_transposed U R h)

theorem selection_lift_det (p F S H g U R h m : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F)
    (hr : Γ ⊢[PRAAx] selectorRange R h m) :
    Γ ⊢[PRAAx] liftDet p F S H (selectedDirections (liftMatrix p F S H g U h h m) R h) h ≐
      liftDet p F S H (liftMatrix p F S H g (directedSelection U R h) h h h) h :=
  (selection_det _ _ _ _ _ _ _ hp hF).eqTrans (directed_selection_det p F S H g U R h m hr)

theorem selection_lift_preserved (p F S H g U R h m : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F)
    (hr : Γ ⊢[PRAAx] selectorRange R h m)
    (det : Γ ⊢[PRAAx] liftDet p F S H (liftMatrix p F S H g (directedSelection U R h) h h h) h ≐
      liftDet p F S H (directedSelection U R h) h) :
    Γ ⊢[PRAAx] liftDet p F S H (selectedDirections (liftMatrix p F S H g U h h m) R h) h ≐
      liftDet p F S H (selectedDirections U R h) h :=
  (selection_lift_det p F S H g U R h m hp hF hr).eqTrans
    (det.eqTrans (selection_det p F S H U R h hp hF).eqSymm)

#print axioms selection_det
#print axioms selection_lift_det
#print axioms selection_lift_preserved

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
