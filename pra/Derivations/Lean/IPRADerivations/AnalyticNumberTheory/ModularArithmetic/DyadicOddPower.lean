import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.OddPowerPeriod
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Factorization.Valuation

/-! # The dyadic factor of one plus an odd power -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.OddPowerPeriod

open_ipra
open Valuation (val val_dvd val_not_dvd val_lt_of_not_dvd subst_val)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def width (p : PTm n) := pw two (val two (p+one))
ipra_subst width [pw,subst_val,subst_ap2]

theorem positive (p : PTm n) : Γ ⊢[PRAAx] le one (width p) :=
  pw_one_le Common.one_le_two _

private theorem twice (p : PTm n) :
    Γ ⊢[PRAAx] pw two (succ (val two (p+one))) ≐ two*width p :=
  (pw_succ _ _).eqTrans (mul_comm _ _)

theorem divides (p D k : PTm n) (small : Γ ⊢[PRAAx] neg (dvd (pw two k) (p+one)))
    (large : Γ ⊢[PRAAx] dvd (pw two k) D) :
    Γ ⊢[PRAAx] dvd (two*width p) D :=
  dvd_congr_left (twice p) (dvd_trans_all (Common.pw_dvd_of_le two (val_lt_of_not_dvd small)) large)

theorem at_odd_power (p i : PTm n) (odd : Γ ⊢[PRAAx] rem p two ≐ one) :
    Γ ⊢[PRAAx] dvd (width p) (pw p (succ (two*i))+one) ⋏
      neg (dvd (two*width p) (pw p (succ (two*i))+one)) := by
  have pos : Γ ⊢[PRAAx] le one (p+one) := le_add_left _ _
  have miss := val_not_dvd (le_refl two) (Common.pos_of_one_le pos)
  refine exact_divisor p _ i odd val_dvd (.impI ?_)
  exact miss.wk.impE (dvd_congr_left (twice p).eqSymm .hyp0)

#print axioms positive
#print axioms divides
#print axioms at_odd_power

end LeanProofs.IPRA.AnalyticNumberTheory.OddPowerPeriod
