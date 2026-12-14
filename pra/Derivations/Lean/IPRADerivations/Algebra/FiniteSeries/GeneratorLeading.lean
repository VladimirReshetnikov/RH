import IPRADerivations.Algebra.FiniteSeries.EvaluationLinear
import IPRADerivations.Algebra.FiniteSeries.EvaluationLinearTerm
import IPRADerivations.Algebra.FiniteSeries.EvaluationOrder
import IPRADerivations.Algebra.FiniteSeries.VanishingSums

/-! # Leading coefficient after a tangent-one change of coordinate

If A vanishes below a positive degree m, every nonlinear correction
E(A) vanishes below 2m. This also applies at the last stored degree.
The leading coefficient retains the action of the unit on raw codes. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem generator_leading (q F R S d A E m : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hd : Γ ⊢[PRAAx] le one d)
    (ha : Γ ⊢[PRAAx] jetVanish q F (succ d) A m)
    (he : Γ ⊢[PRAAx] jetVanish q F (succ d) E two)
    (hm : Γ ⊢[PRAAx] le one m) (hi : Γ ⊢[PRAAx] lt m (succ d)) :
    let H := jetAdd q F (succ d) (jetMonomial q F (succ d) one (coeffUnit q F R S)) E
    let W := evalJet q F R S d (succ d) A H
    Γ ⊢[PRAAx] jetVanish q F (succ d) W m ⋏
      entry W m ≐ coeffMul q F R S (coeffUnit q F R S) (entry A m) := by
  have pos := le_trans Common.one_le_two hq
  have cut : Γ ⊢[PRAAx] lt m (m * two) :=
    le_congr (by ipra_ring) (by ipra_ring) (add_le_add_right m hm)
  have tail := eval_jet_vanish q F R S d (succ d) A E m two ha he (Common.succ_le_succ hd)
  have lin := eval_jet_linear_term q F R S d (succ d) A _ hq hF hR hd (unit_square _ _ _ _ hq hF hR)
  ipra_rw [eval_jet_add _ _ _ _ _ _ _ _ _ pos,lin] using [subst_jetVanish,subst_entry,subst_jetAdd]
  refine .andI (jet_vanish_add _ _ _ _ _ _ (jet_vanish_act _ _ _ _ _ _ _ _ ha)
    (jet_vanish_weaken _ _ _ _ _ _ tail (le_of_lt cut))) ?_
  refine (jet_add_at _ _ _ _ _ _ hi).eqTrans ((add_comm_vec _ _ _ _).eqTrans ?_)
  exact (sum_congr _ _ (jet_vanish_at _ _ _ _ _ _ tail hi cut) (jet_act_at _ _ _ _ _ _ _ _ hi)).eqTrans
    (zero_add_product _ _ _ _ _ _ pos)

#print axioms generator_leading

end LeanProofs.IPRA.Algebra.FiniteSeries
