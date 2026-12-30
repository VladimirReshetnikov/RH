import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryPhaseDefect

/-! # Size of the denominator from the two level primes

The two primes each exceed or equal the tenth power of the base.
The square of the lift count pays for the near cutoff in the exponent. -/

set_option autoImplicit false
set_option maxHeartbeats 5750000
set_option maxRecDepth 62500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra


open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open PrimeRemainderCofinalPlaces (fixed_scale_separation)
open SpreadRamifiedIndex (level_primes)
open TerminalRateHeckeBudget (cofinal_rank_bounds defectFactor)

variable {Γ : List (Fm PTm 1)} (q : Request) (v e : PTm 1)

theorem pair_saving (guard : Γ ⊢[PRAAx] q.supplyGuard q.tailOrder) :
    let z := principalData q q.tailOrder one
    let a := cutoffCoordinate*z.base
    Γ ⊢[PRAAx] le (pw z.base (num 40*num 4000000*e*v*z.placeCount*a))
      (pw (levelPair q) (pairCredit q v e)) := by
  intro z a
  let s := q.movingInputs
  let x := cutoffCoordinate
  let t := movingOrder q.tailOrder
  have src := (q.supply_sources q.tailOrder).impI.ofNil.impE guard
  have large := (q.supply_large q.tailOrder).impI.ofNil.impE guard
  have pair := level_primes s x t (query_modulus q) src guard.andE₂.andE₂ guard.andE₂.andE₁
  have widths : Γ ⊢[PRAAx] le (pw z.base (num 10+num 10)) (levelPair q) :=
    le_congr (pw_add z.base _ _).eqSymm (.eqRefl _)
      (Common.mul_le_mul pair.andE₂.andE₁.andE₁.andE₁ pair.andE₂.andE₁.andE₂.andE₁)
  have sq : Γ ⊢[PRAAx] le cutoffCoordinate (z.lifts*z.lifts) :=
    (cofinal_rank_bounds s x t one (fieldPrime s t) src.andE₁ src.andE₂ large
      (le_refl one)).andE₂.andE₂
  have sep := fixed_scale_separation s x t one src.andE₁ src.andE₂ large (le_refl _)
  have hb : Γ ⊢[PRAAx] le one z.base :=
    le_trans (Common.one_le_succ (num 4)) sep.andE₂.andE₂.andE₂.andE₁
  refine le_trans (pw_le_pw_exp hb ?_) (le_congr (pw_pow _ _ _) (.eqRefl _)
    (pw_le_pw (pairCredit q v e) widths))
  ipra_le [pairCredit,defectFactor,a,z] 𝔞 (num 40*num 4000000*e*v*z.placeCount*z.base)*sl sq

#print axioms pair_saving

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
