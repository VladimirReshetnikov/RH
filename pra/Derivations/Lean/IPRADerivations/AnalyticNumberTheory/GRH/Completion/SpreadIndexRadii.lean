import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateRadiiProduct
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexQuoteRemainder

/-! # Install two rational radii on a regular projection

The matrix margins and their two prices do not change the orbit,
coefficient addresses or either scalar multiplier. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 29000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex.RegularWitness

open_ipra
open NearRowsCofinal (cutoffCoordinate)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open TerminalRateAccount (Radii)
open TerminalRateClearing (denominator)

variable {Γ : List (Fm PTm 1)} (w : RegularWitness) (S : Inputs) (t D : PTm 1) (b : Radii) (K : PTm 1)

def withRadii : RegularWitness :=
  let e := w.frame
  let m := { e.margin with selected := b.selected, short := b.short }
  let a := b.install K e.arch (denominator S cutoffCoordinate t w.M)
  { w with frame := { e with margin := m, arch := a } }

theorem radii_orbit :
    (w.withRadii S t b K).orbit.orbitData S t D = w.orbit.orbitData S t D := rfl

theorem radii_strict (hd : Γ ⊢[PRAAx] le one (denominator S cutoffCoordinate t w.M))
    (hb : Γ ⊢[PRAAx] b.positive) :
    Γ ⊢[PRAAx] (w.withRadii S t b K).quoteStrict S t D K := by
  let a := (w.withRadii S t b K).quotedSelection S t D K
  exact b.strict_pair K a.frame.trace.columns w.frame.arch (w.gammaAmount S t D)
    (w.uniformVolumeAmount S t D) hd hb

def radiiOrder :=
  b.order (w.gammaAmount S t D) (w.uniformVolumeAmount S t D) (denominator S cutoffCoordinate t w.M)

def pricedSelection :=
  let k := w.radiiOrder S t D b
  (w.withRadii S t b k).quotedSelection S t D k

theorem priced_arch :
    (w.pricedSelection S t D b).frame.arch =
      b.account (w.gammaAmount S t D) (w.uniformVolumeAmount S t D) w.frame.arch
        (denominator S cutoffCoordinate t w.M) := rfl

#print axioms radii_orbit
#print axioms radii_strict
#print axioms priced_arch

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex.RegularWitness
