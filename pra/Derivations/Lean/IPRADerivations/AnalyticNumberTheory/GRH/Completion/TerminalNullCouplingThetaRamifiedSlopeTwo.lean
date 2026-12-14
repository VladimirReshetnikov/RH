import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaFunctionalHigh
import IPRADerivations.Algebra.FiniteSeries.CoefficientPowers

/-! # The ramified slope in degree two

The V history starts with two zero rows when its initial parameter
is zero. Thus only the explicit quadratic correction contributes to
the degree-two slope. This degree survives the ramified filter. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra.DividedPowers
open LeanProofs.IPRA.Analysis.RationalArithmetic (select subst_select select_zero select_one)
open Coefficients
open HeckeColengthResidueSums (scalarVector)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem cleared_v_one (p k D R S d a : PTm n) (hd : Γ ⊢[PRAAx] le one d) :
    let q := pw p k
    let C := clearedCurve p k D R S a (coeffZero q D) d
    Γ ⊢[PRAAx] inst2 readV one C ≐ coeffZero q D := by
  let q := pw p k
  have init := curve_history_equations (Γ := Γ) q D R S a (coeffZero q D) d
  have step := readV_row (curve_equations_at (i := zero) init hd)
  refine (readV_row (derivative_row_at _ _ _ _ _ _ hd)).eqTrans ?_
  refine (scalar_right_congr _ _ _ (step.eqTrans ?_)).eqTrans (scalar_zero_vec _ _ _)
  exact (sum_congr _ _ (constant_zero _ _ _) (readX_row init.andE₁)).eqTrans (empty_add_empty _ _)

theorem slope_coefficient_two (p k D R S d a h : PTm n)
    (hq : Γ ⊢[PRAAx] le one (pw p k)) (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] inst2 slopeBody two (slopeData p k D R S d a h) ≐
      scalarVector (pw p k) D (p*two) h := by
  have pos : Γ ⊢[PRAAx] lt zero two := Common.one_le_two
  refine (slope_coefficient _ _ _ _ _ _ _ _ _).eqTrans ?_
  refine (sum_congr _ _ (select_zero _ _ _ (eqb_of_ne (Order.ne_symm (Common.ne_of_lt pos))))
    (select_one _ _ _ (eqb_of_eq (.eqRefl _)))).eqTrans ?_
  refine Prf.eqTrans ?_ (zero_scalar _ _ _ _ hq)
  refine sum_congr _ _ ?_ (.eqRefl _)
  exact (scalar_right_congr _ _ _ ((congrInst2 readV (pred_succ one) (.eqRefl _)).eqTrans
    (cleared_v_one _ _ _ _ _ _ _ hd))).eqTrans (scalar_zero_vec _ _ _)

theorem ramified_quadratic_weight (p : PTm n) (hp : Γ ⊢[PRAAx] le two p) :
    let m := CurveBranch.ramified.period p
    Γ ⊢[PRAAx] inst2 degreeClassWeight two (pairT m (succ p)) ≐ one := by
  let m := CurveBranch.ramified.period p
  have period : Γ ⊢[PRAAx] m ≐ pred p := congrPred (Common.pw_one _)
  have eq := Common.pos_of_one_le (le_trans Common.one_le_two hp)
  have pos := Common.pos_of_one_le (le_congr (.eqRefl _) period.eqSymm
    (Common.le_of_lt_succ (le_congr (.eqRefl _) eq hp)))
  have rep : Γ ⊢[PRAAx] succ p ≐ two + m * one := by
    refine (congrSucc eq).eqTrans (Prf.eqTrans ?_
      (congrAdd (.eqRefl _) (congrMul period (.eqRefl _))).eqSymm)
    ipra_ring
  have hit := (congrAp2 remF rep (.eqRefl _)).eqTrans (Division.div_mod_add_mul pos).andE₂
  have read : Γ ⊢[PRAAx] inst2 degreeClassWeight two (pairT m (succ p)) ≐
      select (eqb (rem two m) (rem (succ p) m)) zero one := by
    ipra_eval [degreeClassWeight,subst_select,subst_eqb,rem]
  exact read.eqTrans (select_one _ _ _ (eqb_of_eq hit.eqSymm))

theorem ramified_slope_two (p k D R S d a h : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hq : Γ ⊢[PRAAx] le one (pw p k))
    (hD : Γ ⊢[PRAAx] le one D) (hd : Γ ⊢[PRAAx] le one d) :
    let q := pw p k
    Γ ⊢[PRAAx] slopeTarget q p D R S (CurveBranch.ramified.period p) (slopeData p k D R S d a h) two ≐
      scalarVector q D (p*two) (monicMul q D R S (generatorPower q D R S two) h) := by
  unfold slopeTarget
  ipra_rw [ramified_quadratic_weight _ hp] using [subst_coeffScale]
  refine (one_product _ _ _ _ _ _ hq).eqTrans ?_
  refine (mul_pair_congr _ _ _ _ (slope_coefficient_two _ _ _ _ _ _ _ _ hq hd) (.eqRefl _)).eqTrans ?_
  exact (coeff_scalar_left _ _ _ _ _ _ _ hq).eqTrans
    (scalar_right_congr _ _ _ (coeff_mul_comm _ _ _ _ _ _ hq hD))

#print axioms cleared_v_one
#print axioms slope_coefficient_two
#print axioms ramified_quadratic_weight
#print axioms ramified_slope_two

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
