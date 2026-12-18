import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalAbsoluteRatio
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryPaddedPrice
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexSelectedGram

/-! # Signed determinant test using the input pool

Charge the original squared column bound on the selected dimensions
and the spectral upper bound on the others. Divide by the metric
determinant in the very same comparison as the volume correction. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 42000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex.RegularWitness

open_ipra
open LeanProofs.IPRA.Analysis
open NearRowsCofinal (cutoffCoordinate)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open RationalArgmin (rationalLE)
open RationalArithmetic (multiply)
open RationalIndependentColumns (columnCap)
open RationalLocalInversion (scaleMat)
open RationalLoewnerAndFischer (positive_determinant_of_positivePivots)
open RationalMatrixAlgebra (identityMat)
open RationalMatrixTraceAndProjectors (matTrace)
open RationalPositiveDefiniteEquivalence (loewnerLe)
open RationalPrimeValuation (absCross covered_cap_of_scaled)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalScalarPowerGaussianEmbedding (power)
open TerminalRateAccount (geometryAllowance)
open TerminalRateClearing (denominator)

variable {Γ : List (Fm PTm 1)} (w : RegularWitness) (S : Inputs) (t D : PTm 1)

def scaledVolumeTest (B v : PTm 1) :=
  let z := w.padded S t D
  let a := z.linearBasis S t D
  let C := z.fixedChart S t D
  let d := denominator S cutoffCoordinate t z.M
  let g := geometryAllowance S t a.M D (a.selectedRank S t D) a.frame.trace.columns C
  let c := determinant w.orbit.maps.G w.orbit.maps.target
  g.unitTest d C.auxiliary (absCross B c) (absCross c B) v

def gramTest (T a v : PTm 1) :=
  let r := w.orbit.selectedRank S t D
  w.scaledVolumeTest S t D (multiply (power T (monus w.orbit.maps.target r)) (power a r)) v

def gramTraceTest (v : PTm 1) :=
  w.gramTest S t D (matTrace w.orbit.maps.G w.orbit.maps.target) (w.poolPeak S t D) v

theorem volume_of_scaled {B v : PTm 1} (h : Γ ⊢[PRAAx] w.orbit.orbitData S t D)
    (bound : Γ ⊢[PRAAx] rationalLE (multiply (determinant w.orbit.maps.G w.orbit.maps.target)
      (w.selectedGram S t D)) B)
    (test : Γ ⊢[PRAAx] w.scaledVolumeTest S t D B v) :
    Γ ⊢[PRAAx] w.volumeTest S t D v := by
  have p := h.andE₁.andE₂.andE₂
  have pos := positive_determinant_of_positivePivots _ _ p.andE₁ p.andE₂.andE₁
  exact covered_cap_of_scaled (w.selected_positive S t D h) pos bound test

theorem volume_of_gram {a T v : PTm 1} (h : Γ ⊢[PRAAx] w.orbit.orbitData S t D)
    (cap : Γ ⊢[PRAAx] columnCap w.orbit.maps.G (w.orbit.inputPool S t D) w.orbit.maps.target
      w.orbit.maps.width a)
    (ht : Γ ⊢[PRAAx] RationalDivision.positive T)
    (bound : Γ ⊢[PRAAx] loewnerLe w.orbit.maps.G
      (scaleMat T (identityMat w.orbit.maps.target) w.orbit.maps.target w.orbit.maps.target)
      w.orbit.maps.target)
    (test : Γ ⊢[PRAAx] w.gramTest S t D T a v) :
    Γ ⊢[PRAAx] w.volumeTest S t D v :=
  w.volume_of_scaled S t D h (w.gram_bound S t D h cap ht bound) test

theorem volume_of_trace {v : PTm 1} (h : Γ ⊢[PRAAx] w.orbit.orbitData S t D)
    (hr : Γ ⊢[PRAAx] le one (w.orbit.selectedRank S t D))
    (test : Γ ⊢[PRAAx] w.gramTraceTest S t D v) :
    Γ ⊢[PRAAx] w.volumeTest S t D v :=
  w.volume_of_scaled S t D h (w.gram_trace_bound S t D h hr) test

#print axioms volume_of_scaled
#print axioms volume_of_gram
#print axioms volume_of_trace

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex.RegularWitness
