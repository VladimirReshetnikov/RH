import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaSlopeInputs
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaSlopeProgram
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.QuadraticPeriod

/-! # The inert projection has no quadratic term

No positive degree through p survives projection onto p+1 modulo
p²−1. In particular the quadratic target vanishes for every input
velocity, including at the prime two.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries (degreeClassWeight)
open LeanProofs.IPRA.Analysis.RationalArithmetic (select subst_select select_zero)
open ModularArithmetic (quadratic_period_gap)
open Primes (prime)
open TerminalRowMultiplicity (digitRows)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem inert_slope_low (q p D R S y j : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le one q)
    (hj : Γ ⊢[PRAAx] le one j) (hd : Γ ⊢[PRAAx] le j p) :
    Γ ⊢[PRAAx] slopeTarget q p D R S (CurveBranch.inert.period p) y j ≐ digitRows q D zero := by
  let m := CurveBranch.inert.period p
  have read : Γ ⊢[PRAAx] inst2 degreeClassWeight j (pairT m (succ p)) ≐
      select (eqb (rem j m) (rem (succ p) m)) zero one := by
    ipra_eval [degreeClassWeight,subst_select,subst_eqb,rem]
  have z := read.eqTrans (select_zero _ _ _ (eqb_of_ne (quadratic_period_gap p j hp.andE₁ hj hd)))
  unfold slopeTarget
  exact scalar_vector_dvd _ _ _ _ hq ((congrAp2 remF z (.eqRefl q)).eqTrans (rem_zero q))

theorem inert_slope_two (q p D R S y : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] slopeTarget q p D R S (CurveBranch.inert.period p) y two ≐ digitRows q D zero :=
  inert_slope_low _ _ _ _ _ _ _ hp hq Common.one_le_two hp.andE₁

#print axioms inert_slope_low
#print axioms inert_slope_two

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
