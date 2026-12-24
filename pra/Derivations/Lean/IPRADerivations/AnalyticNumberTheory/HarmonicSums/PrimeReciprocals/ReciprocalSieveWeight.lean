import IPRADerivations.Analysis.RationalArithmetic.FiniteProducts.Estimates.WeightedStrip
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.Elementary.HarmonicReciprocalSum
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.LabeledEulerWeight

/-! # A lower bound on the complete Euler product

Ordinary reciprocals give the reverse estimate to the damped
determinant bound. Every factor is used, and no comparison between
labels is required. The initial sum runs over the occupied rows. -/

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations
open GaussianEuclideanDistanceName (fraction)
open GeneratedModels (theory)
open HarmonicSieve (survivors survivors_list)
open ModelCompleteness (PRAModel)
open RationalArgmin (rationalLE)
open RationalFiniteProduct (weighted_strip)
open WeightedSelection (weight denominator)

theorem labelAction.weight_lower {M : PRAModel} {x : M.V} {g W u stop : PTm 2} {A : PTm 3}
    {N J r E X : PTm 1} (h : labelAction M x g W u stop A N J r E X)
    (size : ∀ l, lt l E ∈ theory M x → le one (inst2 u l (var 0)) ∈ theory M x) :
    let y := (var 0 : PTm 1)
    rationalLE (inst2 (survivors u stop E) zero y)
      (fraction (weight g zero J y) (denominator g J y)) ∈ theory M x := by
  intro y
  refine weighted_strip _ _ _ _ ?_ ?_
  · intro t ht
    obtain ⟨_,_,_,_,_,_,step,_⟩ := h.factors t ht
    exact (survivors_list u stop E t).step (survivors_list u stop E (succ t))
      (by ipra_derive []; exact Common.one_le_succ _) size step.maps step.size step.divides step.first
  · obtain ⟨_,unit⟩ := h.unit
    exact (survivors_list u stop E J).last unit.index unit.size unit.survivor

#print axioms labelAction.weight_lower

end LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge
