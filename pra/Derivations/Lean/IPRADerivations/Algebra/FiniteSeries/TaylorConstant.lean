import IPRADerivations.Algebra.FiniteSeries.TaylorEvaluation
import IPRADerivations.Algebra.FiniteSeries.SumConstant
import IPRADerivations.Algebra.FiniteSeries.UnitTail
import IPRADerivations.Algebra.FiniteSeries.GapOrder

/-! # The constant coefficient of a Taylor polynomial on a jet

At a jet with zero constant term only the initial Taylor coefficient
contributes. This holds for every nonempty truncation of the sum. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem taylor_constant (f : PTm 2) (q F R S N d A H : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hN : Γ ⊢[PRAAx] le one N) (init : Γ ⊢[PRAAx] inst2 f zero H ≐ coeffUnit q F R S)
    (low : Γ ⊢[PRAAx] jetVanish q F N A one) :
    Γ ⊢[PRAAx] entry (taylorAt f q F R S N (succ d) A H) zero ≐ coeffUnit q F R S := by
  refine jet_sum_constant _ _ _ _ _ _ _ _ hq hF hR hN ?_ ?_
  · refine (entry_congr (taylor_body_at _ _ _ _ _ _ _ _ _) (.eqRefl _)).eqTrans ?_
    have head := jet_act_congr q F R S N init (jet_power_zero q F R S N A)
    exact (entry_congr (head.eqTrans (jet_act_unit_square _ _ _ _ _ hq hF hR)) (.eqRefl _)).eqTrans
      (jet_unit_at_zero _ _ _ _ _ hN)
  · ipra_enter [pos,_hi] with [hN,low] using [subst_taylorData,subst_jetVanish]
    refine (entry_congr (taylor_body_at _ _ _ _ _ _ _ _ _) (.eqRefl _)).eqTrans ?_
    exact jet_vanish_at _ _ _ _ _ _ (jet_vanish_act _ _ _ _ _ _ _ _
      (jet_vanish_positive_power _ _ _ _ _ _ _ _ pos low)) hN (le_refl one)

#print axioms taylor_constant

end LeanProofs.IPRA.Algebra.FiniteSeries
