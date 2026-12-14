import IPRADerivations.Algebra.FiniteSeries.DualFrame
import IPRADerivations.Algebra.FiniteSeries.Folds

/-! # Transport a fixed dual frame along a Frobenius permutation -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

/-- Applying Frobenius e times to column u of M produces column j of Y. -/
def frobeniusPartner (p F R S M Y e m u j : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift m) ⟶
    coeffPower (Syn.shift p) (Syn.shift F) (Syn.shift R) (Syn.shift S)
      (entry (entry (Syn.shift M) (var 0)) (Syn.shift u)) (pw (Syn.shift p) (Syn.shift e)) ≐
        entry (entry (Syn.shift Y) (var 0)) (Syn.shift j))
omit [Coefficients] in
ipra_subst frobeniusPartner [subst_entry,subst_coeffPower,pw,Syn.subst_shift,Syn.shift_subst]

theorem gram_of_partner (p F R S M Y W e m u j v : PTm n)
    (partner : Γ ⊢[PRAAx] frobeniusPartner p F R S M Y e m u j) :
    Γ ⊢[PRAAx] frobeniusGram p F R S M W e m u v ≐ crossGram p F R S M Y W m j v := by
  unfold frobeniusPartner at partner
  apply fold_congr
  ipra_enter [hh] using [subst_gramData,subst_crossGramData]
  refine (gram_term_at _ _ _ _ _ _ _ _ _ _).eqTrans (Prf.eqTrans ?_ (cross_term_at _ _ _ _ _ _ _ _ _ _).eqSymm)
  exact scalar_right_congr _ _ _ (mul_pair_congr _ _ _ _ (partner.allOpen.wk.impE hh) (.eqRefl _))

theorem gram_row_of_dual (p F R S t M Y W e m u j : PTm n)
    (frame : Γ ⊢[PRAAx] dualFrame p F R S t M Y W m)
    (partner : Γ ⊢[PRAAx] frobeniusPartner p F R S M Y e m u j) (hj : Γ ⊢[PRAAx] lt j t) :
    Γ ⊢[PRAAx] gramRow p F R S t M W e m u j := by
  have row := dual_frame_at _ _ _ _ _ _ _ _ _ _ frame hj
  unfold dualRow at row
  have off := row.andE₂
  refine .andI ((gram_of_partner _ _ _ _ _ _ _ _ _ _ _ _ partner).eqTrans row.andE₁) ?_
  ipra_enter [hv,ne] with [partner] using [subst_frobeniusPartner]
  exact (gram_of_partner _ _ _ _ _ _ _ _ _ _ _ _ partner).eqTrans ((off.allOpen.wk2.impE hv).impE ne)

#print axioms gram_of_partner
#print axioms gram_row_of_dual

end LeanProofs.IPRA.Algebra.FiniteSeries
