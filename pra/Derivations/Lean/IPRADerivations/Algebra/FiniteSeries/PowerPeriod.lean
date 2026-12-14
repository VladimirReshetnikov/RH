import IPRADerivations.Algebra.FiniteSeries.PowerComposition
import IPRADerivations.Algebra.FiniteSeries.ModulusPeriod

/-! # Reduce a series exponent by a known period

At the only carry in the successor proof, the old power becomes the
unit. For a normalized input, remainder one therefore gives the input. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem jet_power_rem (q F R S N A m a : PTm n)
    (period : Γ ⊢[PRAAx] jetPower q F R S N A m ≐ jetUnit q F R S N) :
    Γ ⊢[PRAAx] jetPower q F R S N A a ≐ jetPower q F R S N A (rem a m) := by
  ipra_induct a using [subst_jetPower,rem]
  · exact jet_power_congr _ _ _ _ _ (.eqRefl _) (rem_zero _).eqSymm
  · ipra_step [ih] with [period] using [subst_jetPower,subst_jetUnit,rem]
    ipra_scope i sh Δ shifting [m]
    refine (jet_power_succ _ _ _ _ _ _ _).eqTrans ((jet_mul_congr _ _ _ _ _ ih (.eqRefl _)).eqTrans ?_)
    refine (jet_power_succ _ _ _ _ _ _ _).eqSymm.eqTrans ?_
    ipra_cases (eq_or_ne (succ (rem i m')) m') as [carry,next] with [period]
    · have reset := (Division.div_mod_succ_carry (eqb_of_eq carry)).andE₂
      ipra_rw [carry,period,reset,jet_power_zero] using [subst_jetPower]
    · exact jet_power_congr _ _ _ _ _ (.eqRefl _)
        (Division.div_mod_succ_no_carry (eqb_of_ne next)).andE₂.eqSymm

theorem jet_power_of_rem_one (q F R S N A m a : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hF : Γ ⊢[PRAAx] le one F)
    (fixed : Γ ⊢[PRAAx] jetMul q F R S N A (jetUnit q F R S N) ≐ A)
    (period : Γ ⊢[PRAAx] jetPower q F R S N A m ≐ jetUnit q F R S N)
    (res : Γ ⊢[PRAAx] rem a m ≐ one) :
    Γ ⊢[PRAAx] jetPower q F R S N A a ≐ A :=
  (jet_power_rem _ _ _ _ _ _ _ _ period).eqTrans
    ((jet_power_congr _ _ _ _ _ (.eqRefl _) res).eqTrans (jet_first_power _ _ _ _ _ _ hq hF fixed))

#print axioms jet_power_rem
#print axioms jet_power_of_rem_one

end LeanProofs.IPRA.Algebra.FiniteSeries
