import IPRADerivations.Algebra.FiniteSeries.TableSums

/-! # Sums in the coefficient argument of the action on finite series -/

set_option autoImplicit false
set_option maxHeartbeats 300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.SequenceComposition (sequence_congr_bounded)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem jet_act_coeff_zero (q F R S N Z : PTm n) :
    Γ ⊢[PRAAx] jetAct q F R S N (coeffZero q F) Z ≐ jetZero q F N := by
  apply sequence_congr_bounded jetActBody (var 1)
  ipra_enter [_hi] using [subst_jetActData,subst_coeffZero]
  exact (jet_act_body _ _ _ _ _ _ _).eqTrans (empty_left_product _ _ _ _ _)

theorem jet_act_coeff_add (q F R S N A B Z : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] jetAct q F R S N (coeffAdd q F A B) Z ≐
      jetAdd q F N (jetAct q F R S N A Z) (jetAct q F R S N B Z) := by
  apply sequence_congr_bounded jetActBody jetAddBody
  ipra_enter [hi] with [hq] using [subst_jetActData,subst_coeffAdd,subst_jetAddData,subst_jetAct]
  refine (jet_act_body _ _ _ _ _ _ _).eqTrans (Prf.eqTrans ?_ (jet_add_body _ _ _ _ _).eqSymm)
  exact (add_mul_vec _ _ _ _ _ _ _ hq).eqTrans (sum_congr _ _
    (jet_act_at _ _ _ _ _ _ _ _ hi).eqSymm (jet_act_at _ _ _ _ _ _ _ _ hi).eqSymm)

theorem jet_act_coeff_sum (f g : PTm 2) (q F R S N Z t x y : PTm n)
    (hq : Γ ⊢[PRAAx] le one q)
    (rows : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift t) ⟶
      jetAct (Syn.shift q) (Syn.shift F) (Syn.shift R) (Syn.shift S) (Syn.shift N)
        (inst2 f (var 0) (Syn.shift x)) (Syn.shift Z) ≐ inst2 g (var 0) (Syn.shift y))) :
    Γ ⊢[PRAAx] jetAct q F R S N (coeffSum f q F t x) Z ≐ jetSum g q F N t y := by
  ipra_induct_upto t using [subst_jetAct,subst_coeffSum,subst_jetSum]
  · ipra_rw [coeff_sum_zero f,jet_sum_zero g] using [subst_jetAct]
    exact jet_act_coeff_zero _ _ _ _ _ _
  · ipra_step [ih,hi] with [hq] using [subst_jetAct,subst_coeffSum,subst_jetSum]
    ipra_rw [coeff_sum_succ f,jet_sum_succ g] using [subst_jetAct]
    exact (jet_act_coeff_add _ _ _ _ _ _ _ _ hq).eqTrans
      (jet_add_congr _ _ _ ih (rows.allOpen.wk2.impE hi))

#print axioms jet_act_coeff_zero
#print axioms jet_act_coeff_add
#print axioms jet_act_coeff_sum

end LeanProofs.IPRA.Algebra.FiniteSeries
