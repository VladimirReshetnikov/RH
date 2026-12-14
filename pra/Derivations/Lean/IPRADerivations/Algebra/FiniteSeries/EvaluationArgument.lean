import IPRADerivations.Algebra.FiniteSeries.JetRescale
import IPRADerivations.Algebra.FiniteSeries.TaylorAction

/-! # Absorb the coefficient multiplying the argument into a univariate jet -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem eval_jet_rescale (q F R S d N X B A : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] evalJet q F R S d N B (jetRescale q F R S (succ d) X A) ≐
      evalJet q F R S d N (jetAct q F R S N X B) A := by
  refine .eqSymm (taylor_at_act _ _ _ _ _ _ _ _ _ _ _ _ hq hF hR ?_)
  ipra_enter [hi] with [hq,hF] using [subst_jetRescale]
  refine (mul_pair_congr _ _ _ _ (jet_entry _ _) (.eqRefl _)).eqTrans ?_
  exact (coeff_mul_comm _ _ _ _ _ _ (le_trans Common.one_le_two hq) hF).eqTrans
    ((jet_entry _ _).eqTrans (jet_rescale_at _ _ _ _ _ _ _ _ hi)).eqSymm

#print axioms eval_jet_rescale

end LeanProofs.IPRA.Algebra.FiniteSeries
