import IPRADerivations.Algebra.FiniteSeries.DualFrobenius
import IPRADerivations.Algebra.FiniteSeries.GramCopies

/-! # Transport a site resolution to every coordinate of a block -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded)
open LeanProofs.IPRA.Foundations.QuotientCoordinates (bounds eq_of_quo_rem_eq)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

/-- Column u of M is carried to column T(u) of Y. -/
def columnPartners (p F R S t M Y e m T : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift t) ⟶
    frobeniusPartner (Syn.shift p) (Syn.shift F) (Syn.shift R) (Syn.shift S)
      (Syn.shift M) (Syn.shift Y) (Syn.shift e) (Syn.shift m) (var 0) (entry (Syn.shift T) (var 0)))
omit [Coefficients] in
ipra_subst columnPartners [subst_frobeniusPartner,subst_entry,Syn.subst_shift,Syn.shift_subst]

theorem column_partner_at (p F R S t M Y e m T u : PTm n)
    (cols : Γ ⊢[PRAAx] columnPartners p F R S t M Y e m T) (hu : Γ ⊢[PRAAx] lt u t) :
    Γ ⊢[PRAAx] frobeniusPartner p F R S M Y e m u (entry T u) := by
  unfold columnPartners at cols
  ipra_elim cols at u with [hu] using [subst_frobeniusPartner,subst_entry]

theorem gram_row_of_columns (p F R S t m w M Y W e T u j : PTm n)
    (hp : Γ ⊢[PRAAx] le one p) (hu : Γ ⊢[PRAAx] lt u (t*w)) (hj : Γ ⊢[PRAAx] lt j (t*w))
    (hq : Γ ⊢[PRAAx] quo j w ≐ entry T (quo u w)) (hr : Γ ⊢[PRAAx] rem j w ≐ rem u w)
    (frame : Γ ⊢[PRAAx] dualFrame p F R S t M Y W m)
    (cols : Γ ⊢[PRAAx] columnPartners p F R S t M Y e m T) :
    Γ ⊢[PRAAx] gramRow p F R S (t*w) (copyMatrix p F t m w M) (copyWeights m w W) e (w*m) u j := by
  have partner := column_partner_at _ _ _ _ _ _ _ _ _ _ _ cols (bounds _ _ _ hu).andE₁
  ipra_rw [hq.eqSymm] at partner using [subst_frobeniusPartner]
  exact gram_row_copies _ _ _ _ _ _ _ _ _ _ _ _ hp hu hj hr.eqSymm
    (gram_row_of_dual _ _ _ _ _ _ _ _ _ _ _ _ frame partner (bounds _ _ _ hj).andE₁)

#print axioms column_partner_at
#print axioms gram_row_of_columns

end LeanProofs.IPRA.Algebra.FiniteSeries
