import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGainArchBranchReserve
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Finite.FinalLevelPlaceCount

/-! The residual term in the branch allowance covers the extra
projection and class factor x^99, two rounding units, and a separate
allowance for the input form and its logarithmic approximations. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateProjectionAllowance

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderHarmonicBound (logNum)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open TerminalGainCofinalSource (data)
open FinalLevelPlaceCount (fullCount full_count_eq)

variable {Δ : List (Fm PTm 1)}

def sourceAllowance (f a A : PTm 1) := num 20*f*a*A

theorem with_rounding (s : Inputs) (x t B P M L : PTm 1)
    (srcF : Δ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Δ ⊢[PRAAx] source s.rightModulus s.twist)
    (six : Δ ⊢[PRAAx] dvd (num 6) s.leftModulus)
    (large : Δ ⊢[PRAAx] le (cutoffWithPlaces s t) x) (hB : Δ ⊢[PRAAx] le one B)
    (hM : Δ ⊢[PRAAx] le one M)
    (fit : let z := data s x t B P
      Δ ⊢[PRAAx] le (M*pw z.base (num 25*z.lifts)) L) :
    let z := data s x t B P
    let A := logNum M (fact L) z.base
    let a := x*z.base
    let F := fact L
    let f := fullCount s.leftModulus x
    Δ ⊢[PRAAx] le (sourceAllowance f a A+F*(pw x (num 99)+two)) (num 32*f*a*A) := by
  intro z A a F f
  ipra_rcases TerminalGainArchBranchReserve.cofinal_bounds s x t B P M L srcF srcG large hB hM fit as
    ⟨hx,hPlaces,x99,logs,_⟩
  have hf : Δ ⊢[PRAAx] le one f :=
    le_congr (.eqRefl _) (full_count_eq s.leftModulus x srcF.andE₁ six).eqSymm hPlaces
  have hx1 := le_trans Common.one_le_two hx
  have hb : Δ ⊢[PRAAx] le one z.base := le_trans (pw_one_le hx1 _) x99
  have cost : Δ ⊢[PRAAx] le (pw x (num 99)+two) (num 3*f*x*z.base) := by
    have count := Common.one_le_mul _ _ hf hx1
    ipra_le sl x99 + 2*sl hb + 3*𝔞 z.base*sl count
  have hA : Δ ⊢[PRAAx] le F A := le_trans (by ipra_le!) logs
  ipra_le [sourceAllowance,a] sl (Common.mul_le_mul hA cost) + 9*𝔞 (f*x*z.base*A)

theorem cofinal (s : Inputs) (x t B P M L : PTm 1)
    (srcF : Δ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Δ ⊢[PRAAx] source s.rightModulus s.twist)
    (six : Δ ⊢[PRAAx] dvd (num 6) s.leftModulus)
    (large : Δ ⊢[PRAAx] le (cutoffWithPlaces s t) x) (hB : Δ ⊢[PRAAx] le one B)
    (hM : Δ ⊢[PRAAx] le one M)
    (fit : let z := data s x t B P
      Δ ⊢[PRAAx] le (M*pw z.base (num 25*z.lifts)) L) :
    let z := data s x t B P
    let A := logNum M (fact L) z.base
    let a := x*z.base
    let F := fact L
    let f := fullCount s.leftModulus x
    Δ ⊢[PRAAx] le (F*pw x (num 99)) (num 32*f*a*A) := by
  intro z A a F f
  exact le_trans (le_trans (mul_le_mul_left F (le_add_right _ two)) (le_add_left _ _))
    (with_rounding s x t B P M L srcF srcG six large hB hM fit)

#print axioms with_rounding
#print axioms cofinal

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateProjectionAllowance
