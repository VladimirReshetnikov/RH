import IPRADerivations.Algebra.FiniteSeries.JetEuler
import IPRADerivations.Algebra.FiniteSeries.SumActionScale
import IPRADerivations.Algebra.FiniteSeries.CoefficientPowers
import IPRADerivations.Algebra.FiniteSeries.Constants

/-! # Factor a constant and a common derivative across an Euler sum

Prove the coefficient action and scalar simultaneously across
the sum. No cancellation of either factor is needed. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem jet_sum_euler_act_scale_mul (f g : PTm 2) (q F R S N C a B t x y : PTm n)
    (hq : Γ ⊢[PRAAx] le one q)
    (rows : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift t) ⟶
      jetAct (Syn.shift q) (Syn.shift F) (Syn.shift R) (Syn.shift S) (Syn.shift N)
        (Syn.shift C) (jetEuler (Syn.shift q) (Syn.shift F) (Syn.shift N)
          (inst2 f (var 0) (Syn.shift x))) ≐
      jetMul (Syn.shift q) (Syn.shift F) (Syn.shift R) (Syn.shift S) (Syn.shift N)
        (jetScale (Syn.shift q) (Syn.shift F) (Syn.shift N)
          (Syn.shift a) (inst2 g (var 0) (Syn.shift y))) (Syn.shift B))) :
    Γ ⊢[PRAAx] jetAct q F R S N C (jetEuler q F N (jetSum f q F N t x)) ≐
      jetMul q F R S N (jetScale q F N a (jetSum g q F N t y)) B := by
  ipra_induct_upto t using [subst_jetAct,subst_jetEuler,subst_jetSum,subst_jetScale,subst_jetMul]
  · ipra_rw [jet_sum_zero f,jet_sum_zero g,jet_euler_zero,jet_scale_zero_series,jet_zero_mul]
      using [subst_jetAct,subst_jetEuler,subst_jetMul,subst_jetScale]
    exact jet_act_zero_series _ _ _ _ _ _ hq
  · ipra_step [ih,hi] with [hq] using [subst_jetAct,subst_jetEuler,subst_jetSum,subst_jetScale,subst_jetMul]
    ipra_rw [jet_sum_succ f,jet_sum_succ g,jet_euler_add _ _ _ _ _ hq,jet_act_add _ _ _ _ _ _ _ _ hq,
      jet_scale_add_series _ _ _ _ _ _ hq,jet_add_mul _ _ _ _ _ _ _ _ hq]
      using [subst_jetAct,subst_jetEuler,subst_jetMul,subst_jetScale]
    exact jet_add_congr _ _ _ ih (rows.allOpen.wk2.impE hi)

theorem jet_period_rescale_act (q F R S N I X ρ Y A r : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (base : Γ ⊢[PRAAx] coeffPower q F R S X I ≐ ρ) :
    let act := jetAct q F R S N
    let power := jetPower q F R S N
    Γ ⊢[PRAAx] act (coeffMul q F R S (coeffPower q F R S ρ r) A) (power Y (r*I)) ≐
      act A (power (act X Y) (r*I)) := by
  have pos := le_trans Common.one_le_two hq
  refine Prf.eqSymm ((jet_act_congr _ _ _ _ _ (.eqRefl _)
    (jet_act_power _ _ _ _ _ _ _ _ hq hF hR)).eqTrans ?_)
  refine (jet_act_pair _ _ _ _ _ _ _ _ hq hF hR).eqTrans ?_
  refine jet_act_congr _ _ _ _ _ ?_ (.eqRefl _)
  refine (coeff_mul_comm _ _ _ _ _ _ pos hF).eqTrans (mul_pair_congr _ _ _ _ ?_ (.eqRefl _))
  refine (coeff_power_congr _ _ _ _ (.eqRefl _) (mul_comm r I)).eqTrans ?_
  exact (coeff_power_mul _ _ _ _ _ _ _ hq hF hR).eqTrans (coeff_power_congr _ _ _ _ base (.eqRefl _))

#print axioms jet_sum_euler_act_scale_mul
#print axioms jet_period_rescale_act

end LeanProofs.IPRA.Algebra.FiniteSeries
