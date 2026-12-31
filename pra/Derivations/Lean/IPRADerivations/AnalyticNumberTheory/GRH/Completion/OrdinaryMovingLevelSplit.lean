import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Finite.PrincipalLevelModulus
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Products.TerminalGainConductorUnits
import IPRADerivations.Core.PredecessorBounds
import IPRADerivations.Foundations.NumeralDivisors

/-! # Splitting the moving cyclotomic conductor at the principal primes

The ternary place period is at most 3^(s+3), since 3^s exceeds s.
Together with the binary exponent s this fits inside the progression
power 2(s+6), including at s = 0. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 35000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryMovingTrace

open_ipra
open LeanProofs.IPRA.Foundations.DyadicGain (amplitude_reserve)
open LeanProofs.IPRA.Foundations.NumeralPrimes (num_dvd num_le)
open PrimeRemainderAdmissibleConductor (conductor)
open PrimeRemainderAdmissibleRanks (fieldExponent placePeriodExponent place_period_minimal)
open PrincipalLevelModulus (progressionModulus)
open Primes (prime)
open TerminalGainConductorUnits (conductor_divides_power)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem period_exponent_bound (s : PTm n) :
    Γ ⊢[PRAAx] le (placePeriodExponent s) (s+num 3) := by
  have h3 : Γ ⊢[PRAAx] le two (num 3) := le_succ_self two
  have growth : Γ ⊢[PRAAx] lt s (pw (num 3) s) :=
    le_trans (amplitude_reserve s) (pw_le_pw s h3)
  have cover : Γ ⊢[PRAAx] lt (num 27*s) (pw (num 3) (s+num 3)) :=
    lt_congr (.eqRefl _) ((mul_comm _ _).eqTrans (pw_add_numeral 3 3 s).eqSymm)
      (Order.mul_lt_mul_left (Common.one_le_succ (num 26)) growth)
  have bound := place_period_minimal s (s+num 3) cover
  exact .orE (lt_or_le (s+num 3) (placePeriodExponent s))
    (le_lt_absurd _ bound.wk (pw_lt_pw_exp h3.wk Prf.hyp0)) Prf.hyp0

theorem conductor_dvd_progression (q d X : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (six : Γ ⊢[PRAAx] dvd (num 6) q) :
    Γ ⊢[PRAAx] dvd (conductor q X) (progressionModulus q d X) := by
  let s := fieldExponent X
  have room : Γ ⊢[PRAAx] le (succ (succ (placePeriodExponent s)+s)) (two*(s+num 6)) := by
    ipra_le! with [period_exponent_bound s]
  exact dvd_trans_all (conductor_divides_power q X hq six).andE₂
    (dvd_trans_all (Common.pw_dvd_of_le q room)
      (Common.pw_dvd_of_dvd _ (dvd_mul_all d (dvd_refl q))))

theorem level_split {p d X : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (prog : Γ ⊢[PRAAx] rem p (progressionModulus (num 18480) d X) ≐ one) :
    let M := conductor (num 18480) X
    Γ ⊢[PRAAx] le one (quo (pred p) M) ⋏ pred p ≐ quo (pred p) M * M := by
  intro M
  let L := progressionModulus (num 18480) d X
  have eq := (div_mod_eq p L).eqTrans (congrAdd (.eqRefl _) prog)
  have split : Γ ⊢[PRAAx] dvd L (pred p) :=
    dvd_of_multiple (succ_inj ((prime_eq_succ_pred hp).eqSymm.eqTrans
      (eq.eqTrans (succ_eq_add_one _).eqSymm)))
  have div := conductor_dvd_progression (Γ := Γ) (num 18480) d X
    (num_le (a := 1) (b := 18480) (by decide)) (num_dvd (a := 6) (b := 18480) (by decide) (by decide))
  have e := (factor_of_dvd (dvd_trans_all div split)).eqTrans (mul_comm _ _)
  exact .andI (OrderTactics.one_le_of_mul_left
    (le_congr (.eqRefl _) e (Common.one_le_pred hp.andE₁))) e

#print axioms period_exponent_bound
#print axioms conductor_dvd_progression
#print axioms level_split

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryMovingTrace
