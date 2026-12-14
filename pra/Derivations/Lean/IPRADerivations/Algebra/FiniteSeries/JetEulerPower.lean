import IPRADerivations.Algebra.FiniteSeries.JetEulerProduct
import IPRADerivations.Algebra.FiniteSeries.FrobeniusScale
import IPRADerivations.Algebra.FiniteSeries.ProductNormalization
import IPRADerivations.Algebra.FiniteSeries.FrobeniusGram
import IPRADerivations.Algebra.FiniteSeries.ActionAdd

/-! # Euler derivatives of powers at arbitrary arguments

Keep the exponent-zero factor even at i = 0 to avoid requiring
a normalized code for the argument Y. The coefficient form lets
an internal scalar identity be used directly in a sum. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem jet_euler_power_succ (q F R S N Y i : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    let E := jetEuler q F N
    let power := jetPower q F R S N Y
    Γ ⊢[PRAAx] E (power (succ i)) ≐
      jetScale q F N (succ i) (jetMul q F R S N (power i) (E Y)) := by
  dsimp only
  have pos := le_trans Common.one_le_two hq
  ipra_induct i using [subst_jetEuler,subst_jetPower,subst_jetScale,subst_jetMul]
  · refine (jet_euler_congr _ _ _ (jet_power_succ _ _ _ _ _ _ _)).eqTrans ?_
    refine (jet_euler_mul _ _ _ _ _ _ _ pos hF).eqTrans ?_
    refine (jet_add_congr _ _ _ ?_ (.eqRefl _)).eqTrans ((jet_zero_add_mul _ _ _ _ _ _ _ pos).eqTrans
      (jet_scale_one_product _ _ _ _ _ _ _ pos).eqSymm)
    refine (jet_mul_congr _ _ _ _ _ ?_ (.eqRefl _)).eqTrans (jet_zero_mul _ _ _ _ _ _)
    exact (jet_euler_congr _ _ _ (jet_power_zero _ _ _ _ _ _)).eqTrans (jet_euler_unit _ _ _ _ _ pos)
  · ipra_step [ih] with [hq,hF,hR,pos] using [subst_jetEuler,subst_jetPower,subst_jetScale,subst_jetMul,pw]
    refine (jet_euler_congr _ _ _ (jet_power_succ _ _ _ _ _ _ _)).eqTrans ?_
    refine (jet_euler_mul _ _ _ _ _ _ _ pos hF).eqTrans ?_
    refine Prf.eqTrans ?_ (jet_scale_succ _ _ _ _ _ pos).eqSymm
    refine jet_add_congr _ _ _ ?_ (jet_scale_one_product _ _ _ _ _ _ _ pos).eqSymm
    refine (jet_mul_congr _ _ _ _ _ ih (.eqRefl _)).eqTrans ?_
    refine (jet_scale_mul _ _ _ _ _ _ _ _ pos).eqTrans (jet_scale_congr _ _ _ (.eqRefl _) ?_)
    refine (jet_mul_assoc _ _ _ _ _ _ _ _ hq hF hR).eqTrans ?_
    refine (jet_mul_congr _ _ _ _ _ (.eqRefl _) (jet_mul_comm _ _ _ _ _ _ _ pos hF)).eqTrans ?_
    exact (jet_mul_assoc _ _ _ _ _ _ _ _ hq hF hR).eqSymm.eqTrans
      (jet_mul_congr _ _ _ _ _ (jet_power_succ _ _ _ _ _ _ _).eqSymm (.eqRefl _))

theorem jet_euler_monomial (q F R S N Y i a : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    let E := jetEuler q F N
    let power := jetPower q F R S N Y
    let act := jetAct q F R S N
    Γ ⊢[PRAAx] E (act a (power (succ i))) ≐
      jetMul q F R S N (act (coeffScale q F (succ i) a) (power i)) (E Y) := by
  have pos := le_trans Common.one_le_two hq
  refine (jet_euler_act _ _ _ _ _ _ _ pos hF).eqTrans ?_
  refine (jet_act_congr _ _ _ _ _ (.eqRefl _) (jet_euler_power_succ _ _ _ _ _ _ _ hq hF hR)).eqTrans ?_
  refine (jet_act_scale _ _ _ _ _ _ _ _ pos hF).eqTrans ?_
  exact (jet_act_scaled_coeff _ _ _ _ _ _ _ _ pos).eqSymm.eqTrans
    (jet_act_mul _ _ _ _ _ _ _ _ hq hF hR).eqSymm

#print axioms jet_euler_power_succ
#print axioms jet_euler_monomial

end LeanProofs.IPRA.Algebra.FiniteSeries
