import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaSlopeTaylor
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaClearedCurve

/-! # The slope starts in degree two

The shift removes the constant term. The initial value V(0) = 0
removes the linear term, and the correction is quadratic.
-/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra.DividedPowers
open LeanProofs.IPRA.Analysis.RationalArithmetic (select_zero select_one)
open Primes (prime)
open Coefficients

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem slope_initial (p k D R S d a h j : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hD : Γ ⊢[PRAAx] le one D) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) D))
    (hj : Γ ⊢[PRAAx] lt j two) :
    Γ ⊢[PRAAx] inst2 slopeBody j (slopeData p k D R S d a h) ≐ coeffZero (pw p k) D := by
  have init := readV_row (cleared_curve_initial p k D R S a (coeffZero (pw p k) D) d hp hq hD hR)
  refine (slope_coefficient p k D R S d a h j).eqTrans ?_
  refine (sum_congr _ _ ?_ (select_zero _ _ _ (eqb_of_ne (Common.ne_of_lt hj)))).eqTrans
    (empty_add_empty _ _)
  ipra_cases (lt_or_eq_of_le (Common.le_of_lt_succ hj)) as [lo,lin] with [init]
  · exact select_one _ _ _ (eqb_of_eq (le_antisymm (Common.le_of_lt_succ lo) (zero_le _)))
  · have ne := Common.ne_of_lt (lt_congr (.eqRefl zero) lin.eqSymm (le_refl one))
    refine (select_zero _ _ _ (eqb_of_ne (Order.ne_symm ne))).eqTrans ?_
    have prev := (congrPred lin).eqTrans (pred_succ zero)
    exact (scalar_right_congr _ _ _
      ((congrInst2 readV prev (.eqRefl _)).eqTrans init)).eqTrans (scalar_zero_vec _ _ _)

#print axioms slope_initial

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
