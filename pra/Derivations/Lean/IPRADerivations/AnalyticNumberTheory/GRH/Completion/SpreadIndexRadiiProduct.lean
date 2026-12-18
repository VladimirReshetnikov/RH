import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexRadii
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateGeometryProduct

/-! # The natural product test for the selected regular frame

Use the computed scalar corrections in the same chart as the orbit.
The logarithm order is determined by the four actual fractions. -/

set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 42000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex.RegularWitness

open_ipra
open LeanProofs.IPRA.Analysis.RationalPolynomialDiagonal (amount_nonzero)
open LeanProofs.IPRA.Analysis.RationalPrimeValuation (prescribed_nonzero)
open FinalLevelPlaceCount (fullCount)
open NearRowsCofinal (cutoffCoordinate)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open TerminalGainArchCofinal (level)
open TerminalGainCofinalSource (data)
open TerminalIndexStack.BasisExponents (gamma_nonzero)
open TerminalRateAccount (Radii chart geometryAllowance geometry_of_product)
open TerminalRateClearing (denominator)

variable {Γ : List (Fm PTm 1)} (w : RegularWitness) (S : Inputs) (t D : PTm 1) (b : Radii)

def productEstimate :=
  let a := w.pricedSelection S t D b
  let e := a.frame
  let r := a.selectedRank S t D
  let o := data S cutoffCoordinate t a.M (level S cutoffCoordinate t D)
  let C := chart e.trace e.cut r o e.power (a.scheduledSteps S t D) a.maps.width a.maps.width
    e.gamma e.volume
  let d := denominator S cutoffCoordinate t w.M
  let p := b.enclosure (w.gammaAmount S t D) (w.uniformVolumeAmount S t D) d C.auxiliary
  (geometryAllowance S t a.M D r e.trace.columns C).productTest p d

theorem priced_geometry (hf : Γ ⊢[PRAAx] le one (fullCount S.leftModulus cutoffCoordinate))
    (hd : Γ ⊢[PRAAx] le one (denominator S cutoffCoordinate t w.M))
    (hb : Γ ⊢[PRAAx] b.positive) (h : Γ ⊢[PRAAx] w.productEstimate S t D b) :
    Γ ⊢[PRAAx] archGeometry S t D (w.pricedSelection S t D b) := by
  let a := w.pricedSelection S t D b
  let e := a.frame
  let r := a.selectedRank S t D
  let o := data S cutoffCoordinate t a.M (level S cutoffCoordinate t D)
  let C := chart e.trace e.cut r o e.power (a.scheduledSteps S t D) a.maps.width a.maps.width
    e.gamma e.volume
  exact geometry_of_product S t a.M D r e.trace.columns C b w.frame.arch
    (w.gammaAmount S t D) (w.uniformVolumeAmount S t D) hf hd hb
    (gamma_nonzero w.orbit.profile w.orbit.frame.cut (w.orbit.selectedRank S t D))
    (amount_nonzero _ (prescribed_nonzero _ _ _) (prescribed_nonzero _ _ _)) h

theorem remainder_of_product (hf : Γ ⊢[PRAAx] le one (fullCount S.leftModulus cutoffCoordinate))
    (hd : Γ ⊢[PRAAx] le one (denominator S cutoffCoordinate t w.M))
    (hb : Γ ⊢[PRAAx] b.positive) (h : Γ ⊢[PRAAx] w.productEstimate S t D b) :
    let k := w.radiiOrder S t D b
    let v := w.withRadii S t b k
    (Γ ⊢[PRAAx] v.quoteSides S t D k) → (Γ ⊢[PRAAx] v.quoteRemainder S t D k) := by
  intro k v sides
  exact .andI (w.radii_strict S t D b k hd hb) (.andI sides (w.priced_geometry S t D b hf hd hb h))

#print axioms priced_geometry
#print axioms remainder_of_product

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex.RegularWitness
