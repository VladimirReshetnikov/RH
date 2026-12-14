import IPRADerivations.Algebra.FiniteSeries.ActionAdd
import IPRADerivations.Algebra.FiniteSeries.ActionInverse
import IPRADerivations.Algebra.FiniteSeries.FrobeniusGram

/-! # A quadratic identity for a sum of finite jets

For Y = Z + W write Y² as Z² + 2WY − W². Keeping the
coefficient action throughout gives equality of table codes,
even when the input coefficients have not been reduced. -/

set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem jet_act_double (q F R S N c A : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    let act := jetAct q F R S N
    Γ ⊢[PRAAx] act (coeffScale q F two c) A ≐ jetAdd q F N (act c A) (act c A) := by
  have split : Γ ⊢[PRAAx] two ≐ one + one := by ipra_ring
  refine (jet_act_scaled_coeff _ _ _ _ _ _ _ _ hq).eqTrans ?_
  refine (jet_scale_congr _ _ _ split (.eqRefl _)).eqTrans ?_
  refine (jet_scale_add _ _ _ _ _ _ hq).eqTrans ?_
  exact jet_add_congr _ _ _ (jet_one_act _ _ _ _ _ _ _ hq) (jet_one_act _ _ _ _ _ _ _ hq)

variable [ModularCoefficients]

private theorem cross_difference (q F R S N c Z W Y : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hF : Γ ⊢[PRAAx] le one F)
    (eq : Γ ⊢[PRAAx] Y ≐ jetAdd q F N Z W) :
    let act := jetAct q F R S N
    let mul := jetMul q F R S N
    Γ ⊢[PRAAx] jetAdd q F N (act c (mul W Y))
      (act (coeffScale q F (pred q) c) (mul W W)) ≐ act c (mul Z W) := by
  have split := (jet_mul_comm q F R S N W Y hq hF).eqTrans
    ((jet_mul_congr _ _ _ _ _ eq (.eqRefl _)).eqTrans (jet_add_mul _ _ _ _ _ _ _ _ hq))
  refine (jet_add_congr _ _ _
    ((jet_act_congr _ _ _ _ _ (.eqRefl _) split).eqTrans (jet_act_add _ _ _ _ _ _ _ _ hq))
    (jet_act_scaled_coeff _ _ _ _ _ _ _ _ hq)).eqTrans ?_
  refine (jet_add_assoc _ _ _ _ _ _ hq).eqTrans ?_
  refine (jet_add_congr _ _ _ (.eqRefl _)
    ((jet_add_comm _ _ _ _ _).eqTrans (jet_neg_add_act _ _ _ _ _ _ _ hq))).eqTrans ?_
  exact (jet_add_comm _ _ _ _ _).eqTrans (jet_zero_add_act _ _ _ _ _ _ _ hq)

theorem jet_act_square_of_sum (q F R S N c Z W Y : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hF : Γ ⊢[PRAAx] le one F)
    (eq : Γ ⊢[PRAAx] Y ≐ jetAdd q F N Z W) :
    let act := jetAct q F R S N
    let mul := jetMul q F R S N
    let add := jetAdd q F N
    Γ ⊢[PRAAx] add (add (act c (mul Z Z)) (act (coeffScale q F two c) (mul W Y)))
      (act (coeffScale q F (pred q) c) (mul W W)) ≐ act c (mul Y Y) := by
  have right := (jet_mul_congr q F R S N (.eqRefl Z) eq).eqTrans (jet_mul_add _ _ _ _ _ _ _ _ hq)
  have left := (jet_mul_congr q F R S N eq (.eqRefl Y)).eqTrans (jet_add_mul _ _ _ _ _ _ _ _ hq)
  let act := jetAct q F R S N
  let mul := jetMul q F R S N
  let add := jetAdd q F N
  have high : Γ ⊢[PRAAx] add (act (coeffScale q F two c) (mul W Y))
      (act (coeffScale q F (pred q) c) (mul W W)) ≐ add (act c (mul Z W)) (act c (mul W Y)) := by
    refine (jet_add_congr _ _ _ (jet_act_double _ _ _ _ _ _ _ hq) (.eqRefl _)).eqTrans ?_
    refine (jet_add_assoc _ _ _ _ _ _ hq).eqTrans ?_
    exact (jet_add_congr _ _ _ (.eqRefl _) (cross_difference _ _ _ _ _ _ _ _ _ hq hF eq)).eqTrans
      (jet_add_comm _ _ _ _ _)
  refine (jet_add_assoc _ _ _ _ _ _ hq).eqTrans ?_
  refine (jet_add_congr _ _ _ (.eqRefl _) high).eqTrans ?_
  refine (jet_add_assoc _ _ _ _ _ _ hq).eqSymm.eqTrans ?_
  refine (jet_add_congr _ _ _ ((jet_act_add _ _ _ _ _ _ _ _ hq).eqSymm.eqTrans
    (jet_act_congr _ _ _ _ _ (.eqRefl _) right.eqSymm)) (.eqRefl _)).eqTrans ?_
  exact (jet_act_add _ _ _ _ _ _ _ _ hq).eqSymm.eqTrans
    (jet_act_congr _ _ _ _ _ (.eqRefl _) left.eqSymm)

#print axioms jet_act_double
#print axioms jet_act_square_of_sum

end LeanProofs.IPRA.Algebra.FiniteSeries
