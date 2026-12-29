import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.GeometricSeriesBounds
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.OrderPower

/-! # Fixed points of multiplication by q modulo q^r − 1

Cancelling q − 1 in the cleared congruence characterizes the
fixed exponents by divisibility by the full geometric sum. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 32000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.GeometricResidues

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {q r w : PTm n}

theorem series_factor (r : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] monus (pw q r) one ≐ (pred q)*series q r := by
  have e := Common.pos_of_one_le hq
  have a := pw_one_le hq r
  ipra_lc -natEq (eq_add_of_le a) - natEq (telescoping q r) + 𝔞 (series q r)*natEq e

/-- The sum through degree h, inclusive. -/
def geom (A h : PTm n) := series A (succ h)

ipra_subst geom [subst_series]

theorem geometric (A h : PTm n) (ha : Γ ⊢[PRAAx] le one A) :
    Γ ⊢[PRAAx] le (pred A*geom A h) (A*pw A h) :=
  le_congr (series_factor (succ h) ha) ((pw_succ A h).eqTrans (mul_comm _ _))
    (Common.monus_le_self _ _)

theorem fixed_divisor (hq : Γ ⊢[PRAAx] le two q)
    (fix : Γ ⊢[PRAAx] rem (w*q) (monus (pw q r) one) ≐ rem w (monus (pw q r) one)) :
    Γ ⊢[PRAAx] dvd (series q r) w := by
  let m := monus (pw q r) one
  have pos := le_trans Common.one_le_two hq
  have eq := Division.add_mul_eq_of_rem_eq fix
  have f := series_factor r pos
  refine (Division.rem_eq_of_add_mul_eq (i := quo w m) (j := quo (w*q) m) ?_).eqTrans (rem_zero _)
  refine Common.mul_cancel_eq (Common.pos_of_one_le (Common.one_le_pred hq)) ?_
  ipra_lc [m] natEq eq - 𝔞 w*natEq (Common.pos_of_one_le pos)
    + (𝔞 (quo (w*q) m) - 𝔞 (quo w m))*natEq f

#print axioms geometric
#print axioms series_factor
#print axioms fixed_divisor

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.GeometricResidues
