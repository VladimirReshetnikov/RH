import IPRADerivations.Algebra.FiniteSeries.JetRescale
import IPRADerivations.Algebra.FiniteSeries.TaylorWeights

/-! # Move a natural dilation across evaluation on a linear form

The coefficient of index i multiplies the i-th power of the form.
Every surviving monomial in that power has degree i. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded sequence_eq_of_entries)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem word_dilation_eval (q F R S d L p Z A : PTm n)
    (hq : Γ ⊢[PRAAx] le one q)
    (supp : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) q F (wordLength d L) Z)
    (hom : Γ ⊢[PRAAx] wordHomogeneous q F d L one Z) :
    let N := wordLength d L
    Γ ⊢[PRAAx] wordDilation q F d L p (evalJet q F R S d N Z A) ≐
      evalJet q F R S d N Z (jetDilation q F (succ d) p A) := by
  dsimp only
  apply degree_weights_sum (pw (var 1) (var 0)) (taylorBody jetEntry) (taylorBody jetEntry)
    q F d L p (succ d) _ _ hq
  ipra_enter [hi] with [hq,supp,hom] using [subst_taylorData,subst_wordLength,subst_jetSupport,
    subst_wordHomogeneous,subst_jetDilation]
  ipra_scope i sh Δ shifting [q,F,R,S,d,L,Z,A,p]
  have term := taylor_body_at (Γ := Δ) jetEntry q' F' R' S' (wordLength d' L') Z' A' i
  refine (degree_weights_congr _ _ _ _ _ _ term).eqTrans ?_
  refine (linear_power_act_weights _ _ _ _ _ _ _ _ _ _ _ hq supp hom).eqTrans
    (Prf.eqTrans ?_ (taylor_body_at _ _ _ _ _ _ _ _ _).eqSymm)
  refine jet_act_congr _ _ _ _ _ ?_ (.eqRefl _)
  refine (scalar_right_congr _ _ _ (jet_entry _ _)).eqTrans (Prf.eqTrans ?_
    ((jet_entry _ _).eqTrans (jet_dilation_at _ _ _ _ _ _ hi)).eqSymm)
  ipra_eval [subst_coeffScale,pw]

#print axioms word_dilation_eval

end LeanProofs.IPRA.Algebra.FiniteSeries
