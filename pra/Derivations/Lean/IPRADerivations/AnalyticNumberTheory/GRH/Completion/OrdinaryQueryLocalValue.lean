import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryPairValue
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryPrimeAllowances

/-! # Local inequality for a Gram factor, lift product and one denominator

The two rational valuations have the same multiplicity. The denominator
contributes its natural valuation, while the unit and threshold terms
retain their signed rows. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 36000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.NormPair

open_ipra
open LeanProofs.IPRA.Analysis
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open PrimeRemainderAdmissibleRanks (auxiliaryRank nearRank)
open Primes (prime)
open RationalPrimeValuation (nonzero value)
open SignedPrimeHeight (two_allowances_at valuationRow valuation_at)
open TerminalDeterminantProduct (DyadicLift thresholdRow)
open TerminalGainPrice (at_variable)
open TerminalIndexTable (row)
open TerminalRateHeckeBudget (unitRow)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (val)

variable {Γ : List (Fm PTm 1)} (w : NormPair) (q : Request) (d l p : PTm 1)

def localAt (i : PTm 1) (T : ZT 1) :=
  let F := w.factors
  let z := principalData q q.tailOrder one
  let h := F.degree*F.power
  let X := ZT.ofNat two*(ZT.ofNat (h*w.rank)*T) -
    ZT.ofNat two*ZT.ofNat (F.degree*i)
  let Y := ZT.ofNat (nearRank cutoffCoordinate*F.power)*(value p w.gram+value p w.lifts)
  let A := ZT.ofNat (w.dimension*(auxiliaryRank cutoffCoordinate+z.rank))*ZT.ofNat (val p d) +
    ZT.ofNat (w.dimension*z.rank*l)*(unitRow z).val p (var 0)
  let e := F.error q
  zle (ZT.ofNat (pw two p)*(X-Y-ZT.ofNat z.lifts*A-
    ZT.ofNat (h*e.copies*e.exponent*val p e.order))) (ZT.ofNat (h*e.remainder))

def localValue :=
  let F := w.factors
  let z := principalData q q.tailOrder (F.precision q)
  let i := row z F.power (F.copies q*one) p (var 0)
  w.localAt q d l p i ((thresholdRow z).val p (var 0))

/-- Decreasing the required threshold and increasing the index
allowance can only help the local inequality. -/
theorem localAt_mono {i I : PTm 1} {T t : ZT 1}
    (credit : Γ ⊢[PRAAx] le i I) (cut : Γ ⊢[PRAAx] zle T t)
    (h : Γ ⊢[PRAAx] w.localAt q d l p i t) :
    Γ ⊢[PRAAx] w.localAt q d l p I T := by
  let F := w.factors
  dsimp only [localAt] at h ⊢
  ipra_zle zsl h + 𝔞 (pw two p*two*F.degree)*sl credit +
    𝔞 (pw two p*two*(F.degree*F.power*w.rank))*zsl cut

theorem local_of_value (hp : Γ ⊢[PRAAx] prime p)
    (gram : Γ ⊢[PRAAx] nonzero w.gram) (lifts : Γ ⊢[PRAAx] nonzero w.lifts)
    (ok : Γ ⊢[PRAAx] w.localValue q d l p) :
    Γ ⊢[PRAAx] w.localTest q (valuationRow d) l p := by
  let z := principalData q q.tailOrder one
  have pair := ZT.toZ_eq (w.power_value p hp gram lifts)
  have cost := ZT.toZ_eq (two_allowances_at (Δ := Γ) (valuationRow d) (unitRow z)
    (w.dimension*(auxiliaryRank cutoffCoordinate+z.rank)) (w.dimension*z.rank*l) p (var 0))
  simp only [ZT.toZ_mul] at pair
  simp only [z,valuation_at,at_variable] at cost
  dsimp only [localValue,localAt] at ok
  dsimp only [localTest,DyadicLift.localBound]
  refine IntOrder.zle_congr ?_ rfl ok
  simp only [ZT.toZ_mul,ZT.toZ_sub,← pair,← cost]
  rfl

#print axioms localAt_mono
#print axioms local_of_value

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.NormPair
