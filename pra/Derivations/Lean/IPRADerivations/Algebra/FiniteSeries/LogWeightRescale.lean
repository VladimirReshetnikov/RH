import IPRADerivations.Algebra.FiniteSeries.LogWeightInner
import IPRADerivations.Algebra.FiniteSeries.RootPowerOffset
import IPRADerivations.Algebra.FiniteSeries.SparseEvaluation
import IPRADerivations.Algebra.FiniteSeries.SumActionScale

/-! # Change of variable in the inner logarithmic integral

Each degree p−1+rI contributes X^(p−1) p^(r+1) U^r, equal to
p X^(p−1+rI) when X^I = pU. This gives evaluation of the
original sparse polynomial at XY without division by X. -/

set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem log_inner_slope_rescale_term (p h F R S N U X Y χ r : PTm n)
    (hq : Γ ⊢[PRAAx] le two (pw p h)) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw (pw p h) F))
    (root : Γ ⊢[PRAAx] coeffPower (pw p h) F R S X (pred (pw p two)) ≐
      coeffScale (pw p h) F p U) :
    let q := pw p h
    let act := jetAct q F R S N
    let e := pred p + r * pred (pw p two)
    Γ ⊢[PRAAx] act (coeffPower q F R S X (pred p)) (logInnerSlopeTerm p h F R S N U Y χ r) ≐
      jetScale q F N p (act (entry χ e) (jetPower q F R S N (act X Y) e)) := by
  refine Prf.eqTrans ?_ (jet_root_power_offset _ _ _ _ _ _ _ _ _ _ _ _ _ _ hq hF hR root)
  refine jet_act_congr _ _ _ _ _ (.eqRefl _) (jet_act_congr _ _ _ _ _ ?_ (.eqRefl _))
  ipra_rw [pw_succ p r,mul_comm (pw p r) p] using [subst_coeffScale]

theorem log_inner_slope_rescale (p h F R S N d U X Y χ : PTm n)
    (hq : Γ ⊢[PRAAx] le two (pw p h)) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw (pw p h) F))
    (root : Γ ⊢[PRAAx] coeffPower (pw p h) F R S X (pred (pw p two)) ≐
      coeffScale (pw p h) F p U) :
    let q := pw p h
    let act := jetAct q F R S N
    let I := pred (pw p two)
    Γ ⊢[PRAAx] act (coeffPower q F R S X (pred p)) (logInnerSlope p h F R S N d U Y χ) ≐
      jetScale q F N p (jetSum sparseBody q F N (succ d)
        (sparseData q F R S N I (pred p) (act X Y) χ)) := by
  refine jet_sum_act_scale logInnerSlopeBody sparseBody _ _ _ _ _ _ _ _ _ _
    (le_trans Common.one_le_two hq) ?_
  ipra_enter [_hi] with [hq,hF,hR,root] using [pw,subst_logSumData,subst_sparseData,
    subst_jetAct,subst_inst2]
  refine (jet_act_congr _ _ _ _ _ (.eqRefl _) (log_inner_slope_at _ _ _ _ _ _ _ _ _ _)).eqTrans ?_
  refine (log_inner_slope_rescale_term _ _ _ _ _ _ _ _ _ _ _ hq hF hR root).eqTrans ?_
  exact jet_scale_congr _ _ _ (.eqRefl _) (sparse_body_at _ _ _ _ _ _ _ _ _ _).eqSymm

variable [ModularCoefficients]

theorem log_inner_euler_rescale (p h F R S d U X Y χ : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (h3 : Γ ⊢[PRAAx] le (succ two) p)
    (hh : Γ ⊢[PRAAx] le one h) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw (pw p h) F))
    (root : Γ ⊢[PRAAx] coeffPower (pw p h) F R S X (pred (pw p two)) ≐
      coeffScale (pw p h) F p U)
    (low : Γ ⊢[PRAAx] jetVanish (pw p h) F (succ d)
      (jetAct (pw p h) F R S (succ d) X Y) one)
    (supp : Γ ⊢[PRAAx] congruenceSupport (pw p h) F (succ d) (pred (pw p two)) (pred p) χ) :
    let q := pw p h
    let N := succ d
    let act := jetAct q F R S N
    let E := jetEuler q F N
    Γ ⊢[PRAAx] act (coeffPower q F R S X (pred p)) (E (logInnerSum p h F R S N d U Y χ)) ≐
      jetMul q F R S N (jetScale q F N p (evalJet q F R S d N (act X Y) χ)) (E Y) := by
  have hp2 := hp.andE₁
  have hq := le_trans hp2 (le_base_pw hh)
  have hp1 := le_trans Common.one_le_two hp2
  have square : Γ ⊢[PRAAx] lt p (p*p) := by ipra_le! with [hp2]
  have hb : Γ ⊢[PRAAx] lt (pred p) (pred (pw p two)) :=
    le_congr (Common.pos_of_one_le hp1) (.eqRefl _) (Common.le_of_lt_succ
      (lt_congr (.eqRefl _) ((Common.pw_two p).eqSymm.eqTrans
        (Common.pos_of_one_le (pw_one_le hp1 two))) square))
  refine (jet_act_congr _ _ _ _ _ (.eqRefl _)
    (log_inner_euler _ _ _ _ _ _ _ _ _ _ hp h3 hh hF hR)).eqTrans ?_
  refine (jet_act_mul _ _ _ _ _ _ _ _ hq hF hR).eqSymm.eqTrans ?_
  refine jet_mul_congr _ _ _ _ _ ?_ (.eqRefl _)
  refine (log_inner_slope_rescale _ _ _ _ _ _ _ _ _ _ _ hq hF hR root).eqTrans ?_
  exact jet_scale_congr _ _ _ (.eqRefl _)
    (eval_jet_sparse _ _ _ _ _ _ _ _ _ (le_trans Common.one_le_two hq) hb low supp).eqSymm

#print axioms log_inner_slope_rescale_term
#print axioms log_inner_slope_rescale
#print axioms log_inner_euler_rescale

end LeanProofs.IPRA.Algebra.FiniteSeries
