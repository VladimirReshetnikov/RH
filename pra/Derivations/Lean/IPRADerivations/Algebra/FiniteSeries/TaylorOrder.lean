import IPRADerivations.Algebra.FiniteSeries.CoefficientActionSum
import IPRADerivations.Algebra.FiniteSeries.TaylorEvaluation
import IPRADerivations.Algebra.FiniteSeries.VanishingSums
import IPRADerivations.Algebra.FiniteSeries.ZeroSeries

/-! # Order of vanishing after Taylor substitution

If the first b Taylor coefficients vanish, each remaining power of
an argument of order at least a has order at least a*b. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem taylor_at_vanish (f : PTm 2) (q F R S N m Z x a b : PTm n)
    (low : Γ ⊢[PRAAx] jetVanish q F N Z a)
    (rows : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift b) ⟶
      inst2 f (var 0) (Syn.shift x) ≐ coeffZero (Syn.shift q) (Syn.shift F))) :
    Γ ⊢[PRAAx] jetVanish q F N (taylorAt f q F R S N m Z x) (a*b) := by
  refine jet_vanish_sum (taylorBody f) _ _ _ _ _ _ ?_
  ipra_enter [_hi] with [low] using [subst_taylorData,subst_jetVanish]
  ipra_scope i sh Δ shifting [b]
  ipra_rw [taylor_body_at] using [subst_jetVanish]
  ipra_cases (lt_or_le i b') as [early,late] with [low]
  · ipra_rw [rows.allOpen.wk2.impE early,jet_act_coeff_zero] using [subst_jetVanish,subst_jetAct]
    exact jet_vanish_zero _ _ _ _
  · refine jet_vanish_act _ _ _ _ _ _ _ _ ?_
    exact jet_vanish_weaken _ _ _ _ _ _ (jet_vanish_power _ _ _ _ _ _ _ _ low)
      (mul_le_mul_left _ late)

#print axioms taylor_at_vanish

end LeanProofs.IPRA.Algebra.FiniteSeries
