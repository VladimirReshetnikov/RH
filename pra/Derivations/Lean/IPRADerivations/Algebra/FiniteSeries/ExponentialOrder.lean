import IPRADerivations.Algebra.FiniteSeries.ClearedExponential
import IPRADerivations.Algebra.FiniteSeries.GradedProduct
import IPRADerivations.Algebra.FiniteSeries.UnitSum
import IPRADerivations.Algebra.FiniteSeries.FrobeniusSum
import IPRADerivations.Algebra.FiniteSeries.JetRescaleWeights
import IPRADerivations.Algebra.FiniteSeries.ShiftRescaleEvaluation

/-! Clear twice the exponential order in each summand.

At order i this uses degree i+i. It pays for p^i i! and splits
additively in products. The argument will carry the rest of the
clearing power, which depends on its homogeneous degree. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}
open LeanProofs.IPRA.Analysis.ExponentialScalar (subst_weight weight_unit)

def orderExpBody : PTm 2 :=
  let v := sndT (var 1)
  let a := fstT (fstT v)
  let b := sndT (fstT v)
  let c := fstT (sndT v)
  let e := sndT (sndT v)
  jetMainTerm (fstT a) (sndT a) (fstT b) (sndT b) (fstT c) (sndT c)
    (var 0 + var 0) (fstT (var 1)) (sndT e) (var 0)

theorem order_exp_at (p k F R S X N A i : PTm n) :
    Γ ⊢[PRAAx] inst2 orderExpBody i (jetMainData p k F R S X zero N A) ≐
      jetMainTerm p k F R S X (i+i) N A i := by
  ipra_eval [orderExpBody,jetMainData,mainData,subst_jetMainTerm]

def orderExp (p k F R S X N A m : PTm n) :=
  jetSum orderExpBody (pw p k) F N (succ m) (jetMainData p k F R S X zero N A)
omit [Coefficients] in
ipra_subst orderExp [subst_jetSum,subst_jetMainData,pw]

theorem order_exp_graded (p k F R S X N A a m : PTm n)
    (hA : Γ ⊢[PRAAx] jetVanish (pw p k) F N A a) :
    Γ ⊢[PRAAx] gradedThrough orderExpBody (pw p k) F N (jetMainData p k F R S X zero N A) a m := by
  unfold gradedThrough
  ipra_enter [_hi] with [hA] using [subst_jetVanish,subst_jetMainData,pw]
  ipra_rw [order_exp_at] using [subst_jetVanish]
  exact jet_vanish_scale _ _ _ _ _ _ (jet_vanish_act _ _ _ _ _ _ _ _ (jet_vanish_power _ _ _ _ _ _ _ _ hA))

theorem jet_main_initial (p k F R S X N A : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F)) :
    Γ ⊢[PRAAx] jetMainTerm p k F R S X (zero+zero) N A zero ≐ jetUnit (pw p k) F R S N := by
  unfold jetMainTerm jetPiece
  dsimp only
  ipra_rw [add_zero,mul_zero] using [subst_jetScale,subst_weight,subst_jetAct,subst_coeffPower]
  refine (jet_scale_congr _ _ _ (weight_unit _ _ hp hq) ?_).eqTrans (jet_unit_one _ _ _ _ _ hq hF hR)
  refine (jet_act_congr _ _ _ _ _ (coeff_power_zero _ _ _ _ _) (jet_power_zero _ _ _ _ _ _)).eqTrans ?_
  exact jet_act_unit_square _ _ _ _ _ hq hF hR

theorem jet_main_zero_arg (p k F R S X d N i : PTm n)
    (hq : Γ ⊢[PRAAx] le one (pw p k)) (hi : Γ ⊢[PRAAx] le one i) :
    Γ ⊢[PRAAx] jetMainTerm p k F R S X d N (jetZero (pw p k) F N) i ≐ jetZero (pw p k) F N := by
  refine (jet_scale_congr _ _ _ (.eqRefl _) ?_).eqTrans (jet_scale_zero_series _ _ _ _)
  refine (jet_act_congr _ _ _ _ _ (.eqRefl _) (jet_zero_power _ _ _ _ _ _ hi)).eqTrans ?_
  exact jet_act_zero_series _ _ _ _ _ _ hq

theorem order_exp_zero (p k F R S X N m : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F)) :
    Γ ⊢[PRAAx] orderExp p k F R S X N (jetZero (pw p k) F N) m ≐ jetUnit (pw p k) F R S N := by
  refine jet_sum_unit _ _ _ _ _ _ _ _ hq hF hR ?_ ?_
  · exact (order_exp_at _ _ _ _ _ _ _ _ _).eqTrans (jet_main_initial _ _ _ _ _ _ _ _ hp hq hF hR)
  · ipra_enter [hi,_hm] with [hq] using [subst_jetMainData,subst_jetZero,pw]
    exact (order_exp_at _ _ _ _ _ _ _ _ _).eqTrans
      (jet_main_zero_arg _ _ _ _ _ _ _ _ _ (le_trans Common.one_le_two hq) hi)

theorem order_exp_congr (p k F R S X N m : PTm n) {A B : PTm n}
    (eq : Γ ⊢[PRAAx] A ≐ B) :
    Γ ⊢[PRAAx] orderExp p k F R S X N A m ≐ orderExp p k F R S X N B m := by
  ipra_rw [eq] using [subst_orderExp]

theorem rescale_order_exp (p k F R S X N z A m : PTm n)
    (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F)) :
    let D := jetRescale (pw p k) F R S N z
    Γ ⊢[PRAAx] D (orderExp p k F R S X N A m) ≐ orderExp p k F R S X N (D A) m := by
  dsimp only
  refine (offset_rescale_at_zero _ _ _ _ _ _ _).eqSymm.eqTrans ?_
  refine offset_rescale_sum orderExpBody orderExpBody _ _ _ _ _ _ _ _ _ _
    (le_trans Common.one_le_two hq) ?_
  ipra_enter [_hi] with [hq,hF,hR] using [subst_jetMainData,subst_jetRescale,pw]
  refine (offset_rescale_at_zero _ _ _ _ _ _ _).eqTrans ?_
  ipra_rw [order_exp_at,order_exp_at] using [subst_jetRescale]
  exact jet_rescale_weighted_power _ _ _ _ _ _ _ _ _ _ hq hF hR

#print axioms subst_orderExp
#print axioms order_exp_at
#print axioms order_exp_graded
#print axioms jet_main_initial
#print axioms jet_main_zero_arg
#print axioms order_exp_zero
#print axioms order_exp_congr
#print axioms rescale_order_exp

end LeanProofs.IPRA.Algebra.FiniteSeries
