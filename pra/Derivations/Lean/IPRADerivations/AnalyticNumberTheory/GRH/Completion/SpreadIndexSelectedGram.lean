import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalGreedyGram
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalColumnPeak
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexPaddedRadii
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexUniformPool

/-! # Estimate the selected Gram determinant before greedy selection

The orbit supplies the isometries. The squared lengths and the upper
metric scale can be supplied separately or computed directly from
the original pool and the metric. The determinant of the metric stays
on the left in the signed volume comparison. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 42000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex.RegularWitness

open_ipra
open LeanProofs.IPRA.Analysis
open PrimeRemainderPairedSourceConfiguration (Inputs)
open RationalArgmin (rationalLE)
open RationalArithmetic (multiply)
open RationalDivision (positive_nonzero)
open RationalIndependentColumns (columnCap columnPeak euclidean_positive greedy_gram greedy_trace
  isometries peak_cap)
open RationalLocalInversion (scaleMat)
open RationalMatrixAlgebra (identityMat)
open RationalMatrixTraceAndProjectors (matTrace)
open RationalPositiveCover (top bottom positive_parts)
open RationalPositiveDefiniteEquivalence (loewnerLe)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalScalarPowerGaussianEmbedding (power)
open RationalSupMetric (denominatorOf numeratorOf)
open LeanProofs.IPRA.Foundations.GapDecision (zabs)

variable {Γ : List (Fm PTm 1)} (w : RegularWitness) (S : Inputs) (t D : PTm 1)

def poolPeak :=
  let b := w.orbit.maps
  columnPeak b.G (w.orbit.inputPool S t D) b.target b.width

theorem selected_positive (h : Γ ⊢[PRAAx] w.orbit.orbitData S t D) :
    Γ ⊢[PRAAx] RationalDivision.positive (w.selectedGram S t D) :=
  euclidean_positive (w.selected_full S t D h)

theorem selected_parts (h : Γ ⊢[PRAAx] w.orbit.orbitData S t D) :
    let q := w.selectedGram S t D
    Γ ⊢[PRAAx] top q ≐ zabs (numeratorOf q) ⋏ bottom q ≐ denominatorOf q :=
  positive_parts (positive_nonzero (w.selected_positive S t D h))

private theorem actions (h : Γ ⊢[PRAAx] w.orbit.orbitData S t D) :
    let b := w.orbit.maps
    Γ ⊢[PRAAx] isometries b.translations b.G b.order b.target b.actionCode :=
  h.andE₂.andE₂.andE₁.andE₂.andE₂.andE₂.andE₂.andE₁

theorem gram_bound {a T : PTm 1} (h : Γ ⊢[PRAAx] w.orbit.orbitData S t D)
    (cap : Γ ⊢[PRAAx] columnCap w.orbit.maps.G (w.orbit.inputPool S t D) w.orbit.maps.target
      w.orbit.maps.width a)
    (ht : Γ ⊢[PRAAx] RationalDivision.positive T)
    (bound : Γ ⊢[PRAAx] loewnerLe w.orbit.maps.G
      (scaleMat T (identityMat w.orbit.maps.target) w.orbit.maps.target w.orbit.maps.target)
      w.orbit.maps.target) :
    let b := w.orbit.maps
    let r := w.orbit.selectedRank S t D
    Γ ⊢[PRAAx] rationalLE (multiply (determinant b.G b.target) (w.selectedGram S t D))
      (multiply (power T (monus b.target r)) (power a r)) := by
  have p := h.andE₁.andE₂.andE₂
  exact greedy_gram (w.orbit.scheduledSteps S t D) p.andE₁ p.andE₂.andE₁ p.andE₂.andE₂.andE₁
    (w.actions S t D h) cap ht bound

theorem gram_trace_bound (h : Γ ⊢[PRAAx] w.orbit.orbitData S t D)
    (hr : Γ ⊢[PRAAx] le one (w.orbit.selectedRank S t D)) :
    let b := w.orbit.maps
    let r := w.orbit.selectedRank S t D
    Γ ⊢[PRAAx] rationalLE (multiply (determinant b.G b.target) (w.selectedGram S t D))
      (multiply (power (matTrace b.G b.target) (monus b.target r)) (power (w.poolPeak S t D) r)) := by
  let b := w.orbit.maps
  have p := h.andE₁.andE₂.andE₂
  exact greedy_trace (w.orbit.scheduledSteps S t D) p.andE₁ p.andE₂.andE₁ p.andE₂.andE₂.andE₁
    (w.actions S t D h) (peak_cap b.G (w.orbit.inputPool S t D) b.target b.width) hr

#print axioms selected_positive
#print axioms selected_parts
#print axioms gram_bound
#print axioms gram_trace_bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex.RegularWitness
