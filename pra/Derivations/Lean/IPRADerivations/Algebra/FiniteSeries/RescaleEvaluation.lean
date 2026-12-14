import IPRADerivations.Algebra.FiniteSeries.ShiftRescaleEvaluation
import IPRADerivations.Algebra.FiniteSeries.PowerComposition

/-! # Rescaling the variable after substitution

The ordinary coefficient rescaling is the offset operation at
zero. Thus no exponent is shifted on the outer series. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded sequence_eq_of_entries)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem offset_rescale_at_zero (q F R S N X T : PTm n) :
    Γ ⊢[PRAAx] offsetRescale q F R S N X zero T ≐ jetRescale q F R S N X T := by
  refine sequence_eq_of_entries _ _ _ _ _ ?_
  ipra_enter [hi] using [subst_offsetRescale,subst_jetRescale]
  refine (offset_rescale_at _ _ _ _ _ _ _ _ _ hi).eqTrans (Prf.eqTrans ?_ (jet_rescale_at _ _ _ _ _ _ _ _ hi).eqSymm)
  exact mul_pair_congr _ _ _ _ (coeff_power_congr _ _ _ _ (.eqRefl _) (monus_zero _)) (.eqRefl _)

theorem jet_rescale_eval (q F R S d N X T g : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] jetRescale q F R S N X (evalJet q F R S d N T g) ≐
      evalJet q F R S d N (jetRescale q F R S N X T) g := by
  refine (offset_rescale_at_zero _ _ _ _ _ _ _).eqSymm.eqTrans ?_
  apply offset_rescale_sum (taylorBody jetEntry) (taylorBody jetEntry)
    q F R S N X zero (succ d) _ _ (le_trans Common.one_le_two hq)
  ipra_enter [_hi] with [hq,hF,hR] using [subst_taylorData,subst_jetRescale,pw]
  ipra_scope j sh Δ shifting [q,F,R,S,N,T,X]
  have low : Δ ⊢[PRAAx] jetVanish q' F' N' T' zero := by
    unfold jetVanish
    ipra_enter [_hj,hz]
    exact lt_zero_absurd _ hz
  have powers := offset_rescale_power q' F' R' S' N' X' zero T' j hq hF hR low
  ipra_rw [zero_mul] at powers using [subst_offsetRescale]
  ipra_rw [taylor_body_at,taylor_body_at] using [subst_offsetRescale]
  refine (offset_rescale_act _ _ _ _ _ _ _ _ _ hq hF hR).eqTrans ?_
  exact jet_act_congr _ _ _ _ _ (.eqRefl _) (powers.eqTrans
    (jet_power_congr _ _ _ _ _ (offset_rescale_at_zero _ _ _ _ _ _ _) (.eqRefl _)))

#print axioms offset_rescale_at_zero
#print axioms jet_rescale_eval

end LeanProofs.IPRA.Algebra.FiniteSeries
