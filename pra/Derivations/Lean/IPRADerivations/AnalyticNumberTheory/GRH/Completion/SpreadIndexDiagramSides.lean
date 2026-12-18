import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalLogarithmBoxScale
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexComputedSides
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexTwistPrice

/-! # One column before multiplying the diagram budget by the rank

Evaluate the initial polynomial tables at the original precision. The
comparison for the response and the initial box uses the unscaled
diagram numerator and a fixed two-unit rounding allowance. -/

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 30000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex.OrbitWitness

open_ipra
open LeanProofs.IPRA.Analysis
open NearRowsCofinal (cutoffCoordinate)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open RationalLogarithmRate (boxCost box_prices box_scale singleRate single_fits)
open TerminalLocalHeight (Chart)
open TerminalRateClearing (denominator)
open TerminalSourceProjectedCoordinates (projectionFactor)

variable {Γ : List (Fm PTm 1)} (w : OrbitWitness) (S : Inputs) (t D u : PTm 1) (z : Chart)

def diagramRate :=
  let K := denominator S cutoffCoordinate t w.M
  let r := w.selectedRank S t D
  singleRate (w.poolBox S t D) w.projectionSize K (orbitDivisor S t w.M D r z)
    (orbitNumerator S t w.M D r z)

theorem initial_of_diagram (h : ZT 1)
    (left : S.leftModulus = num 18480)
    (src : Γ ⊢[PRAAx] source S.leftModulus S.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces S t) cutoffCoordinate)
    (orbit : Γ ⊢[PRAAx] w.orbitData S t D)
    (rank : Γ ⊢[PRAAx] le one (w.selectedRank S t D) ⋏ le (w.selectedRank S t D) w.profile.columns)
    (hc : Γ ⊢[PRAAx] le one w.profile.classes) (hg : Γ ⊢[PRAAx] le one w.profile.group) :
    let K := denominator S cutoffCoordinate t w.M
    let r := w.selectedRank S t D
    let v := shortAllowance S t w.M D
    let d := orbitDivisor S t w.M D r z
    let a := orbitNumerator S t w.M D r z
    (Γ ⊢[PRAAx] le one K) →
    (Γ ⊢[PRAAx] zle (ZT.ofNat d * (boxCost (w.poolBox S t D) w.projectionSize K + h + ZT.ofNat two))
      (ZT.ofNat K * a)) →
    (Γ ⊢[PRAAx] w.polynomialSides S t D u K v h) →
    (Γ ⊢[PRAAx] w.initialSides S t D u K (orbitAllowance S t w.M D r z) v) := by
  intro K r v d a hK fit sides
  have hd := divisor_positive S t w.M D r z left src large
  have hm := w.support_positive S t D orbit rank.andE₁
  have hq : Γ ⊢[PRAAx] le one w.projectionSize := by
    ipra_pos [hc,hg,hm] using [projectionSize,projectionFactor]
  let x := w.poolBox S t D
  have p := RationalSquareCover.radius x hK
  have e := box_prices x hK hq
  exact w.initial_of_polynomial S t D u hK orbit rank (RationalSquareCover.cap x hK)
    p.andE₂.andE₂ p.andE₂.andE₁ e.andE₁.andE₁ e.andE₂.andE₁
    (box_scale x w.projectionSize K a h hd rank.andE₁ fit) sides

theorem initial_of_single
    (left : S.leftModulus = num 18480)
    (src : Γ ⊢[PRAAx] source S.leftModulus S.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces S t) cutoffCoordinate)
    (orbit : Γ ⊢[PRAAx] w.orbitData S t D)
    (rank : Γ ⊢[PRAAx] le one (w.selectedRank S t D) ⋏ le (w.selectedRank S t D) w.profile.columns)
    (hc : Γ ⊢[PRAAx] le one w.profile.classes) (hg : Γ ⊢[PRAAx] le one w.profile.group) :
    let K := denominator S cutoffCoordinate t w.M
    let r := w.selectedRank S t D
    let v := shortAllowance S t w.M D
    (Γ ⊢[PRAAx] le one K) →
    (Γ ⊢[PRAAx] w.polynomialSides S t D u K v (w.diagramRate S t D z)) →
    (Γ ⊢[PRAAx] w.initialSides S t D u K (orbitAllowance S t w.M D r z) v) := by
  intro K r v hK sides
  exact w.initial_of_diagram S t D u z _ left src large orbit rank hc hg hK
    (single_fits _ _ _ _ (divisor_positive S t w.M D r z left src large)) sides

#print axioms initial_of_diagram
#print axioms initial_of_single

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex.OrbitWitness
