import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryInvolutionQueryRule
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderCofinalPlaces

/-! The cofinal prime-window pair for an ordinary request. Its
left modulus is the original modulus, and its right modulus is one.
The two columns share the selected twist and the Taylor chart. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionQueryRule.Request

open_ipra
open OrdinaryInvolutionLogEulerRows (modulus)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderPairedSourceConfiguration (Inputs)

/-- The cofinal constructor computes the scale, order and coarse
denominator, then inserts the physical weights and source columns. -/
private def pairedSeed : SignedGammaWindowSelection.Grid where
  scale := one
  denominator := one
  order := one
  growth := one
  tolerance := one
  multiplier := one
  place := one
  weight := zero
  fpos := zero
  fneg := zero
  gpos := zero
  gneg := zero

def pairedSource (r : Request) : Inputs where
  geometry := pairedSeed
  exponent := zero
  leftModulus := modulus
  rightModulus := one
  twist := r.d
  length := r.w.J
  externalCutoff := r.N
  coarseMin := one
  logMin := r.p
  rootMin := r.p
  harmonicMin := r.N

def queryPairedSource (r : Request) : Inputs where
  geometry := pairedSeed
  exponent := zero
  leftModulus := RHContourQuery.lift modulus
  rightModulus := one
  twist := RHContourQuery.lift r.d
  length := RHContourQuery.lift r.w.J
  externalCutoff := RHContourQuery.lift r.N
  coarseMin := one
  logMin := RHContourQuery.lift r.p
  rootMin := RHContourQuery.lift r.p
  harmonicMin := RHContourQuery.lift r.N

def cofinalFloor (r : Request) (t : PTm 1) := cutoffWithPlaces r.pairedSource (two*t)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionQueryRule.Request
