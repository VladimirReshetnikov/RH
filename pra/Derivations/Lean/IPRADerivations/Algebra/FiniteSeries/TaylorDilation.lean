import IPRADerivations.Algebra.FiniteSeries.ActionAdd
import IPRADerivations.Algebra.FiniteSeries.FrobeniusGram
import IPRADerivations.Algebra.FiniteSeries.LinearForm
import IPRADerivations.Algebra.FiniteSeries.TaylorEvaluation

/-! # Dilation of an internally bounded Taylor expansion

Scaling the argument by p multiplies each coefficient of order i by
p^i. At order zero we only need that scaling the unit by one fixes it.
-/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.SequenceComposition (sequence_congr_bounded)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem jet_scale_comp (q F N a b A : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] jetScale q F N a (jetScale q F N b A) ≐ jetScale q F N (a*b) A := by
  apply sequence_congr_bounded jetScaleBody jetScaleBody
  ipra_enter [hi] with [hq] using [subst_jetScaleData,subst_jetScale]
  refine (jet_scale_body _ _ _ _ _).eqTrans (Prf.eqTrans ?_ (jet_scale_body _ _ _ _ _).eqSymm)
  exact (scalar_right_congr _ _ _ (jet_scale_at _ _ _ _ _ _ hi)).eqTrans (scale_mul _ _ _ _ _ hq)

theorem jet_power_scale (q F R S N p A i : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] jetPower q F R S N (jetScale q F N p A) i ≐
      jetScale q F N (pw p i) (jetPower q F R S N A i) := by
  ipra_induct i using [subst_jetPower,subst_jetScale,pw]
  · ipra_rw [pw_zero,jet_power_zero,jet_power_zero] using [subst_jetScale]
    exact (jet_unit_one _ _ _ _ _ hq hF hR).eqSymm
  · ipra_step [ih] with [hq,hF] using [subst_jetPower,subst_jetScale,pw]
    have pos := le_trans Common.one_le_two hq
    ipra_rw [jet_power_succ,jet_power_succ,ih,jet_scale_mul _ _ _ _ _ _ _ _ pos,
      (jet_mul_scaled _ _ _ _ _ _ _ _ pos hF).eqSymm,pw_succ] using [subst_jetScale,subst_jetMul]
    exact jet_scale_comp _ _ _ _ _ _ pos

theorem taylor_at_dilation (f g : PTm 2) (q F R S N m p A H K : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (rows : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      coeffScale (Syn.shift q) (Syn.shift F) (pw (Syn.shift p) (var 0))
        (inst2 f (var 0) (Syn.shift H)) ≐ inst2 g (var 0) (Syn.shift K))) :
    Γ ⊢[PRAAx] taylorAt f q F R S N m (jetScale q F N p A) H ≐ taylorAt g q F R S N m A K := by
  apply jet_sum_congr (taylorBody f) (taylorBody g)
  ipra_enter [hi] with [hq,hF,hR] using [subst_taylorData,subst_jetScale,pw]
  have pos := le_trans Common.one_le_two hq
  refine (taylor_body_at _ _ _ _ _ _ _ _ _).eqTrans (Prf.eqTrans ?_ (taylor_body_at _ _ _ _ _ _ _ _ _).eqSymm)
  refine (jet_act_congr _ _ _ _ _ (.eqRefl _) (jet_power_scale _ _ _ _ _ _ _ _ hq hF hR)).eqTrans ?_
  refine (jet_act_scale _ _ _ _ _ _ _ _ pos hF).eqTrans ?_
  exact (jet_act_scaled_coeff _ _ _ _ _ _ _ _ pos).eqSymm.eqTrans
    (jet_act_congr _ _ _ _ _ (rows.allOpen.wk.impE hi) (.eqRefl _))

#print axioms jet_scale_comp
#print axioms jet_power_scale
#print axioms taylor_at_dilation

end LeanProofs.IPRA.Algebra.FiniteSeries
