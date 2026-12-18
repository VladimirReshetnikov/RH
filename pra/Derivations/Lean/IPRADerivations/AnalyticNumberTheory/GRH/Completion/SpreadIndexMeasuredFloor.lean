import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMeasuredCap
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexMeasuredPrice

/-! # A necessary price bound for a measured packet

The largest possible contribution of the measured Gram determinant
towards the volume charge is the square of the graph divisor. This
applies to both the actual product and the source-only sufficient test.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 32000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex

open_ipra
open LeanProofs.IPRA.Analysis
open NearRowsCofinal (cutoffCoordinate)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open RationalGraphColumns (divisor)
open RationalLocalClearing (indexQuotient measured_cap)
open RationalPolynomialDiagonal (amount_nonzero)
open RationalPrimeValuation (nonzero prescribed_nonzero)
open TerminalRateClearing (denominator)

variable {Γ : List (Fm PTm 1)}

namespace OrbitWitness

variable (w : OrbitWitness) (S : Inputs) (t D : PTm 1)

def indexVolume (v : PTm 1) :=
  indexQuotient v (divisor (w.selectedW S t D) w.maps.rows (w.selectedRank S t D))

def measuredFloor (v : PTm 1) :=
  let d := denominator S cutoffCoordinate t w.M
  (w.directGeometry S t D).unitTest d (w.directChart S t D).auxiliary one one (w.indexVolume S t D v)

end OrbitWitness

namespace RegularWitness

variable (w : RegularWitness) (S : Inputs) (t D : PTm 1)

theorem measured_floor {v : PTm 1} (orbit : Γ ⊢[PRAAx] w.orbit.orbitData S t D)
    (hv : Γ ⊢[PRAAx] nonzero v) (h : Γ ⊢[PRAAx] w.orbit.directVolumeTest S t D v) :
    Γ ⊢[PRAAx] w.orbit.measuredFloor S t D v :=
  measured_cap (w.measured_full S t D orbit) hv h

theorem source_floor (orbit : Γ ⊢[PRAAx] w.orbit.orbitData S t D)
    (h : Γ ⊢[PRAAx] w.orbit.directVolumeTest S t D (w.orbit.sourceVolume S t D)) :
    Γ ⊢[PRAAx] w.orbit.measuredFloor S t D (w.orbit.sourceVolume S t D) :=
  w.measured_floor S t D orbit
    (amount_nonzero _ (prescribed_nonzero _ _ _) (prescribed_nonzero _ _ _)) h

theorem direct_floor (orbit : Γ ⊢[PRAAx] w.orbit.orbitData S t D)
    (hr : Γ ⊢[PRAAx] le one (w.orbit.selectedRank S t D) ⋏
      le (w.orbit.selectedRank S t D) w.orbit.frame.trace.columns)
    (h : Γ ⊢[PRAAx] w.orbit.directProduct S t D) :
    Γ ⊢[PRAAx] w.orbit.measuredFloor S t D (w.orbit.directVolume S t D) :=
  w.measured_floor S t D orbit
    (amount_nonzero _ (prescribed_nonzero _ _ _) (prescribed_nonzero _ _ _))
    ((w.orbit.direct_product_iff S t D hr).mp h)

#print axioms measured_floor
#print axioms source_floor
#print axioms direct_floor

end RegularWitness
end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex
