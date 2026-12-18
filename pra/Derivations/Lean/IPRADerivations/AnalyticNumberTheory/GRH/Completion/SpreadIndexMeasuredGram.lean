import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalMeasuredGramBound
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalPowerCap
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexMeasuredPrice
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexSelectedGram

/-! # A direct Gram determinant bound for measured packets

The regular span uses the Gram metric of the measurement map itself.
Each selected column therefore costs at most the largest original
squared length. This test needs no inverse metric estimate. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 42000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open GaussianRationalMetric (bounded)
open NearRowsCofinal (cutoffCoordinate)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open RationalArgmin (rationalLE denominator_positive)
open RationalGaussianEmbedding (embed exact_bound)
open RationalIndependentColumns (columnCap euclidean_positive peak_cap readout_greedy)
open RationalMatrixAlgebra (matEq_refl)
open RationalPrimeValuation (covered_cap_of_power)
open RationalRepresentations (represents_self)
open RationalScalarPowerGaussianEmbedding (power)
open RationalSupMetric (numeratorOf denominatorOf)
open TerminalRateClearing (denominator)

def OrbitWitness.measuredPowerTest (w : OrbitWitness) (S : Inputs) (t D A B v : PTm 1) :=
  let r := w.selectedRank S t D
  let d := denominator S cutoffCoordinate t w.M
  (w.directGeometry S t D).unitTest d (w.directChart S t D).auxiliary (pw A r) (pw B r) v

namespace RegularWitness

variable {Γ : List (Fm PTm 1)} (w : RegularWitness) (S : Inputs) (t D : PTm 1)
variable {a A B v : PTm 1}

theorem measured_positive (h : Γ ⊢[PRAAx] w.orbit.orbitData S t D) :
    Γ ⊢[PRAAx] RationalDivision.positive (w.orbit.measuredGram S t D) :=
  euclidean_positive (w.measured_full S t D h)

theorem measured_bound (h : Γ ⊢[PRAAx] w.orbit.orbitData S t D)
    (cap : Γ ⊢[PRAAx] columnCap w.orbit.maps.G (w.orbit.inputPool S t D) w.orbit.maps.target
      w.orbit.maps.width a) :
    Γ ⊢[PRAAx] rationalLE (w.orbit.measuredGram S t D) (power a (w.orbit.selectedRank S t D)) := by
  have p := h.andE₁.andE₂.andE₂
  have iso := h.andE₂.andE₂.andE₁.andE₂.andE₂.andE₂.andE₂.andE₁
  exact (readout_greedy (L := w.orbit.maps.rows) (R := w.orbit.maps.measurement)
    (w.orbit.scheduledSteps S t D) p.andE₁ p.andE₂.andE₁ p.andE₂.andE₂.andE₁ iso cap
    (matEq_refl _ _ _)).andE₂

theorem measured_peak (h : Γ ⊢[PRAAx] w.orbit.orbitData S t D) :
    Γ ⊢[PRAAx] rationalLE (w.orbit.measuredGram S t D)
      (power (w.poolPeak S t D) (w.orbit.selectedRank S t D)) :=
  w.measured_bound S t D h (peak_cap _ _ _ _)

theorem direct_of_bound (h : Γ ⊢[PRAAx] w.orbit.orbitData S t D)
    (cap : Γ ⊢[PRAAx] columnCap w.orbit.maps.G (w.orbit.inputPool S t D) w.orbit.maps.target
      w.orbit.maps.width a)
    (hb : Γ ⊢[PRAAx] le one B) (ha : Γ ⊢[PRAAx] bounded (embed a) A B)
    (test : Γ ⊢[PRAAx] w.orbit.measuredPowerTest S t D A B v) :
    Γ ⊢[PRAAx] w.orbit.directVolumeTest S t D v :=
  covered_cap_of_power (w.measured_positive S t D h) (w.measured_bound S t D h cap) hb ha test

theorem direct_of_cap (h : Γ ⊢[PRAAx] w.orbit.orbitData S t D)
    (cap : Γ ⊢[PRAAx] columnCap w.orbit.maps.G (w.orbit.inputPool S t D) w.orbit.maps.target
      w.orbit.maps.width a)
    (test : Γ ⊢[PRAAx] w.orbit.measuredPowerTest S t D (zabs (numeratorOf a)) (denominatorOf a) v) :
    Γ ⊢[PRAAx] w.orbit.directVolumeTest S t D v :=
  w.direct_of_bound S t D h cap (denominator_positive a)
    (exact_bound (denominator_positive a) (represents_self a)) test

theorem direct_of_peak (h : Γ ⊢[PRAAx] w.orbit.orbitData S t D)
    (test : Γ ⊢[PRAAx] w.orbit.measuredPowerTest S t D
      (zabs (numeratorOf (w.poolPeak S t D))) (denominatorOf (w.poolPeak S t D)) v) :
    Γ ⊢[PRAAx] w.orbit.directVolumeTest S t D v :=
  w.direct_of_cap S t D h (peak_cap _ _ _ _) test

#print axioms measured_positive
#print axioms measured_bound
#print axioms measured_peak
#print axioms direct_of_bound
#print axioms direct_of_cap
#print axioms direct_of_peak

end RegularWitness

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex
