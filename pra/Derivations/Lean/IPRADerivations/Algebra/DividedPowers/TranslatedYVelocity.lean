import IPRADerivations.Algebra.DividedPowers.TaylorEquations
import IPRADerivations.Algebra.FiniteSeries.ConstantCoefficient
import IPRADerivations.Algebra.FiniteSeries.CubicCoefficients
import IPRADerivations.Algebra.FiniteSeries.EvaluationLinear
import IPRADerivations.Algebra.FiniteSeries.EvaluationProduct

/-! # The velocity of the translated Y coordinate as an ordinary jet

The polynomial 1 + 3X² − aY has constant term one on a trajectory
starting at the origin. It commutes with truncated substitution and
recovers the coefficient used by the ordinary Taylor recurrence.

These declarations (`yVelocity`, `y_velocity_at`, `y_velocity_initial`,
`eval_y_velocity`) were the content of `OrdinaryVelocity` until that file
received other content; `ProjectedVelocity` uses them, so they are kept
here unchanged. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence sequence_decode)
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def yVelocity (q F R S N a X Y : PTm n) :=
  let add := jetAdd q F N
  let scale := jetScale q F N
  add (add (jetUnit q F R S N) (scale (succ two) (jetMul q F R S N X X)))
    (scale (pred q) (jetAct q F R S N a Y))
omit [Coefficients] in
ipra_subst yVelocity [subst_jetAdd,subst_jetUnit,subst_jetScale,subst_jetMul,subst_jetAct]

theorem y_velocity_at (q F R S N a H i : PTm n) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] entry (yVelocity q F R S N a (sequence readX N H) (sequence readY N H)) i ≐
      taylorY q F R S a H i := by
  refine (jet_add_at _ _ _ _ _ _ hi).eqTrans (sum_congr _ _ ?_ ?_)
  · refine (jet_add_at _ _ _ _ _ _ hi).eqTrans (sum_congr _ _ (sequence_decode constantBody hi) ?_)
    exact (jet_scale_at _ _ _ _ _ _ hi).eqTrans
      (scalar_right_congr _ _ _ (jet_mul_read readX readX _ _ _ _ _ _ _ _ hi))
  · refine (jet_scale_at _ _ _ _ _ _ hi).eqTrans (scalar_right_congr _ _ _ ?_)
    exact (jet_act_at _ _ _ _ _ _ _ _ hi).eqTrans
      (mul_pair_congr _ _ _ _ (.eqRefl _) (sequence_decode readY hi))

theorem y_velocity_initial (q F R S N a X Y : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hn : Γ ⊢[PRAAx] le one N)
    (hx : Γ ⊢[PRAAx] entry X zero ≐ coeffZero q F)
    (hy : Γ ⊢[PRAAx] entry Y zero ≐ coeffZero q F) :
    Γ ⊢[PRAAx] entry (yVelocity q F R S N a X Y) zero ≐ coeffUnit q F R S := by
  have pos := le_trans Common.one_le_two hq
  have unit := unit_square q F R S hq hF hR
  have add : Γ ⊢[PRAAx] coeffAdd q F (coeffUnit q F R S) (coeffZero q F) ≐ coeffUnit q F R S :=
    (add_comm_vec _ _ _ _).eqTrans ((sum_congr _ _ (.eqRefl _) unit.eqSymm).eqTrans
      ((zero_add_product _ _ _ _ _ _ pos).eqTrans unit))
  refine (jet_add_at _ _ _ _ _ zero hn).eqTrans ((sum_congr _ _ ?_ ?_).eqTrans add)
  · refine (jet_add_at _ _ _ _ _ zero hn).eqTrans ((sum_congr _ _ (jet_unit_at_zero _ _ _ _ _ hn) ?_).eqTrans add)
    refine (jet_scale_at _ _ _ _ _ zero hn).eqTrans ((scalar_right_congr _ _ _ ?_).eqTrans (scalar_zero_vec _ _ _))
    exact (jet_mul_at_zero _ _ _ _ _ _ _ pos hn).eqTrans
      ((mul_pair_congr _ _ _ _ hx hx).eqTrans (empty_product _ _ _ _ _))
  · refine (jet_scale_at _ _ _ _ _ zero hn).eqTrans ((scalar_right_congr _ _ _ ?_).eqTrans (scalar_zero_vec _ _ _))
    exact (jet_act_at _ _ _ _ _ _ _ zero hn).eqTrans
      ((mul_pair_congr _ _ _ _ (.eqRefl _) hy).eqTrans (empty_product _ _ _ _ _))

theorem eval_y_velocity (q F R S d N T a X Y j : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (low : Γ ⊢[PRAAx] jetVanish q F N T j) (cut : Γ ⊢[PRAAx] le N (j * succ d)) :
    let ev := evalJet q F R S d N T
    Γ ⊢[PRAAx] ev (yVelocity q F R S (succ d) a X Y) ≐ yVelocity q F R S N a (ev X) (ev Y) := by
  have pos := le_trans Common.one_le_two hq
  refine (eval_jet_add _ _ _ _ _ _ _ _ _ pos).eqTrans (jet_add_congr _ _ _ ?_ ?_)
  · refine (eval_jet_add _ _ _ _ _ _ _ _ _ pos).eqTrans
      (jet_add_congr _ _ _ (eval_jet_unit _ _ _ _ _ _ _ hq hF hR) ?_)
    exact (eval_jet_scale _ _ _ _ _ _ _ _ _ pos).eqTrans
      (jet_scale_congr _ _ _ (.eqRefl _) (eval_jet_mul _ _ _ _ _ _ _ _ _ _ hq hF hR low cut))
  · exact (eval_jet_scale _ _ _ _ _ _ _ _ _ pos).eqTrans
      (jet_scale_congr _ _ _ (.eqRefl _) (eval_jet_act _ _ _ _ _ _ _ _ _ hq hF hR))

#print axioms subst_yVelocity
#print axioms y_velocity_at
#print axioms y_velocity_initial
#print axioms eval_y_velocity

end LeanProofs.IPRA.Algebra.DividedPowers
