import IPRADerivations.Algebra.FiniteSeries.JetRescale
import IPRADerivations.Algebra.FiniteSeries.RescaleSum
import IPRADerivations.Algebra.FiniteSeries.HomogeneousPower
import IPRADerivations.Algebra.FiniteSeries.RescalePower

/-! # Move coefficient rescaling across evaluation on a linear form -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded sequence_eq_of_entries)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem word_rescale_eval (q F R S d L z Z A : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (supp : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) q F (wordLength d L) Z)
    (hom : Γ ⊢[PRAAx] wordHomogeneous q F d L one Z) :
    let N := wordLength d L
    Γ ⊢[PRAAx] wordRescale q F R S d L z (evalJet q F R S d N Z A) ≐
      evalJet q F R S d N Z (jetRescale q F R S (succ d) z A) := by
  dsimp only
  apply word_rescale_sum (taylorBody jetEntry) (taylorBody jetEntry)
    q F R S d L z (succ d) _ _ (le_trans Common.one_le_two hq)
  ipra_enter [hi] with [hq,hF,hR,supp,hom] using [subst_taylorData,subst_wordLength,subst_jetSupport,
    subst_wordHomogeneous,subst_jetRescale,pw]
  ipra_scope i sh Δ shifting [q,F,R,S,d,L,Z,A,z]
  have term := taylor_body_at (Γ := Δ) jetEntry q' F' R' S' (wordLength d' L') Z' A' i
  have deg := word_homogeneous_linear_power q' F' R' S' d' L' Z' i supp hom
  refine (word_rescale_congr _ _ _ _ _ _ (.eqRefl _) term).eqTrans ?_
  refine (word_rescale_homogeneous _ _ _ _ _ _ _ _ _
    (word_homogeneous_act _ _ _ _ _ _ _ _ _ deg)).eqTrans ?_
  refine (jet_act_pair _ _ _ _ _ _ _ _ hq hF hR).eqTrans
    (Prf.eqTrans ?_ (taylor_body_at _ _ _ _ _ _ _ _ _).eqSymm)
  refine jet_act_congr _ _ _ _ _ ?_ (.eqRefl _)
  exact (mul_pair_congr _ _ _ _ (.eqRefl _) (jet_entry _ _)).eqTrans
    ((jet_entry _ _).eqTrans (jet_rescale_at _ _ _ _ _ _ _ _ hi)).eqSymm

#print axioms word_rescale_eval

end LeanProofs.IPRA.Algebra.FiniteSeries
