import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Factorization.ValuationAdd
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryProjectorCharge
import IPRADerivations.AnalyticNumberTheory.Primes.Counting.PrimeGaps

/-! # The two level primes in the defect

Both primes are beyond the far cutoff, so their product contributes
no valuation below it. Each occurs to at least the base power in
the defect input, with multiplicities counted even for equal primes. -/

set_option autoImplicit false
set_option maxHeartbeats 5700000
set_option maxRecDepth 62300

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra


open LeanProofs.IPRA.Analysis.RationalScaleValuation (val_power)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (val)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open PrimeGaps (prime_no_divisor)
open PrimeRemainderAdmissibleRanks (auxiliaryRank)
open PrimeRemainderCofinalPlaces (fixed_scale_separation)
open Primes (prime)
open SpreadRamifiedIndex (firstLevelPrime secondLevelPrime level_primes)
open TerminalRateHeckeBudget (crystalline)
open ValuationAdd (val_mono)
open ValuationMul (val_mul val_zero_of_not_dvd)

variable {Γ : List (Fm PTm 1)} (q : Request) (p : PTm 1)

def levelPair :=
  let s := q.movingInputs
  let t := movingOrder q.tailOrder
  firstLevelPrime s cutoffCoordinate t * secondLevelPrime s cutoffCoordinate t

theorem level_pair_primes (guard : Γ ⊢[PRAAx] q.supplyGuard q.tailOrder) :
    let s := q.movingInputs
    let t := movingOrder q.tailOrder
    let a := firstLevelPrime s cutoffCoordinate t
    let b := secondLevelPrime s cutoffCoordinate t
    let N := (principalData q q.tailOrder one).far
    Γ ⊢[PRAAx] (prime a ⋏ prime b) ⋏ le N a ⋏ le N b := by
  intro s t a b N
  let x := cutoffCoordinate
  let z := principalData q q.tailOrder one
  have src := (q.supply_sources q.tailOrder).impI.ofNil.impE guard
  have large := (q.supply_large q.tailOrder).impI.ofNil.impE guard
  have pair := level_primes s x t (query_modulus q) src guard.andE₂.andE₂ guard.andE₂.andE₁
  have sep := fixed_scale_separation s x t one src.andE₁ src.andE₂ large (le_refl _)
  have nb : Γ ⊢[PRAAx] le N z.base := le_trans (le_base_pw (Common.one_le_succ (num 999999)))
    sep.andE₂.andE₂.andE₁
  have lo := le_trans nb (le_base_pw (Common.one_le_succ (num 9)))
  exact .andI pair.andE₁ (.andI (le_trans lo pair.andE₂.andE₁.andE₁.andE₁)
    (le_trans lo pair.andE₂.andE₁.andE₂.andE₁))

theorem level_pair_positive (guard : Γ ⊢[PRAAx] q.supplyGuard q.tailOrder) :
    Γ ⊢[PRAAx] le one (levelPair q) := by
  have pair := (level_pair_primes q guard).andE₁
  exact Common.one_le_mul _ _ (le_trans Common.one_le_two pair.andE₁.andE₁)
    (le_trans Common.one_le_two pair.andE₂.andE₁)

theorem level_pair_early (guard : Γ ⊢[PRAAx] q.supplyGuard q.tailOrder)
    (hp : Γ ⊢[PRAAx] prime p) (early : Γ ⊢[PRAAx] lt p (principalData q q.tailOrder one).far) :
    Γ ⊢[PRAAx] val p (levelPair q) ≐ zero := by
  ipra_rcases level_pair_primes q guard as ⟨⟨ha,hb⟩,xa,xb⟩
  have a := Common.pos_of_one_le (le_trans Common.one_le_two ha.andE₁)
  have b := Common.pos_of_one_le (le_trans Common.one_le_two hb.andE₁)
  have va := val_zero_of_not_dvd hp.andE₁ a (prime_no_divisor ha hp.andE₁ (le_trans early xa))
  have vb := val_zero_of_not_dvd hp.andE₁ b (prime_no_divisor hb hp.andE₁ (le_trans early xb))
  exact (val_mul hp a b).eqTrans ((congrAdd va vb).eqTrans (zero_add _))

theorem level_pair_defect (guard : Γ ⊢[PRAAx] q.supplyGuard q.tailOrder)
    (hp : Γ ⊢[PRAAx] prime p) :
    let z := principalData q q.tailOrder one
    Γ ⊢[PRAAx] le (z.base * val p (levelPair q)) (val p (levelDefect q)) := by
  intro z
  have h := level_pair_positive q guard
  have div : Γ ⊢[PRAAx] dvd (pw (levelPair q) z.base) (levelDefect q) :=
    dvd_of_multiple (k := crystalline z.base (auxiliaryRank cutoffCoordinate)) (.eqRefl _)
  exact le_congr (val_power p (levelPair q) z.base hp h) (.eqRefl _)
    (val_mono hp.andE₁ (Common.pos_of_one_le (pw_one_le h _))
      (Common.pos_of_one_le (level_defect_pos q guard)) div)

#print axioms level_pair_primes
#print axioms level_pair_positive
#print axioms level_pair_early
#print axioms level_pair_defect

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
