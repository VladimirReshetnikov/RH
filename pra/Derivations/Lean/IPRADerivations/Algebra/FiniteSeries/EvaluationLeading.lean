import IPRADerivations.Algebra.FiniteSeries.JetEvaluation
import IPRADerivations.Algebra.FiniteSeries.PowerLeading

/-! # The leading coefficient after substitution

At degree m, outer terms below m vanish by hypothesis, and powers
above m vanish because the inner series has zero constant term.
The remaining product keeps the coefficient unit explicit. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem eval_jet_leading_power (q F R S d N Z A m : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (low : Γ ⊢[PRAAx] jetVanish q F N Z one)
    (ha : Γ ⊢[PRAAx] jetVanish q F (succ d) A m)
    (hd : Γ ⊢[PRAAx] le m d) (hi : Γ ⊢[PRAAx] lt m N) :
    Γ ⊢[PRAAx] entry (evalJet q F R S d N Z A) m ≐
      coeffMul q F R S (entry A m) (coeffPower q F R S (entry Z one) m) := by
  refine (jet_sum_at _ _ _ _ _ _ _ hi).eqTrans ?_
  refine (fold_single_slot _ _ _ _ _ m hq (Common.lt_succ_of_le hd) ?_).eqTrans ?_
  · ipra_enter [hj,ne] with [low,ha,hi] using [subst_pairT,subst_taylorData,subst_jetVanish]
    ipra_scope j sh Δ shifting [m]
    refine (jet_slice_at _ _ _ _).eqTrans ?_
    refine (entry_congr (taylor_body_at _ _ _ _ _ _ _ _ _) (.eqRefl _)).eqTrans ?_
    refine (jet_act_at _ _ _ _ _ _ _ _ hi).eqTrans ?_
    ipra_cases (lt_or_le m' j) as [late,early] with [low,ha,hi,hj,ne]
    · refine (mul_pair_congr _ _ _ _ (.eqRefl _) ?_).eqTrans (empty_product _ _ _ _ _)
      exact jet_vanish_at _ _ _ _ _ _ (jet_vanish_power _ _ _ _ _ _ _ _ low) hi
        (lt_congr (.eqRefl _) (one_mul j).eqSymm late)
    ipra_cases (lt_or_eq_of_le early) as [small,eq] with [ha,hj,ne]
    · exact (mul_pair_congr _ _ _ _ ((jet_entry _ _).eqTrans (jet_vanish_at _ _ _ _ _ _ ha hj small))
        (.eqRefl _)).eqTrans (empty_left_product _ _ _ _ _)
    · exact .botE _ (ne.impE eq.eqSymm)
  · refine Prf.eqTrans ?_ (zero_add_product _ _ _ _ _ _ hq)
    refine sum_congr _ _ (.eqRefl _) ((jet_slice_at _ _ _ _).eqTrans ?_)
    refine (entry_congr (taylor_body_at _ _ _ _ _ _ _ _ _) (.eqRefl _)).eqTrans ?_
    refine (jet_act_at _ _ _ _ _ _ _ _ hi).eqTrans (mul_pair_congr _ _ _ _ (jet_entry _ _) ?_)
    refine (entry_congr (.eqRefl _) (one_mul m).eqSymm).eqTrans ?_
    exact jet_power_leading _ _ _ _ _ _ _ _ hq low (lt_congr (one_mul m).eqSymm (.eqRefl _) hi)

theorem eval_jet_leading (q F R S d N Z A m : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (low : Γ ⊢[PRAAx] jetVanish q F N Z one) (tan : Γ ⊢[PRAAx] entry Z one ≐ coeffUnit q F R S)
    (ha : Γ ⊢[PRAAx] jetVanish q F (succ d) A m)
    (hd : Γ ⊢[PRAAx] le m d) (hi : Γ ⊢[PRAAx] lt m N) :
    Γ ⊢[PRAAx] entry (evalJet q F R S d N Z A) m ≐
      coeffMul q F R S (entry A m) (coeffUnit q F R S) := by
  refine (eval_jet_leading_power _ _ _ _ _ _ _ _ _ (le_trans Common.one_le_two hq) low ha hd hi).eqTrans ?_
  exact mul_pair_congr _ _ _ _ (.eqRefl _)
    ((coeff_power_congr _ _ _ _ tan (.eqRefl _)).eqTrans (coeff_unit_power _ _ _ _ _ hq hF hR))

#print axioms eval_jet_leading_power
#print axioms eval_jet_leading

end LeanProofs.IPRA.Algebra.FiniteSeries
