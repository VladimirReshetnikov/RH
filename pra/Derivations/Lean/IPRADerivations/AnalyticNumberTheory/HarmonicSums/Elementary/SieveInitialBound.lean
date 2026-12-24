import IPRADerivations.AnalyticNumberTheory.HarmonicSums.Elementary.HarmonicEulerApproximation

/-! # The original sum in a reindexing bounds the source matrix -/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.AnalyticNumberTheory.HarmonicUpper

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open GaussianEuclideanDistanceName (fraction)
open RationalAbsoluteProduct (interval_difference)
open RationalArgmin (rationalLE reflexive transitive)
open RationalDivision (subtract_zero_right rationalEq_of_eq rationalEq_recode rationalEq_trans)
open RationalEmbeddedLength (entries)
open RationalFiniteSum (sum sum_interval)
open RationalMatrixMagnitude (entries_of_cells)

variable {M : PRAModel} {x : M.V} {N m V q S T r z K : PTm 1} {H W p : PTm 2}

theorem sieveStep.start (data : sieveStep M x N m V q H W S T r p z)
    (weight : rationalLE (sum W N (var 0)) (fraction K one) ∈ theory M x) :
    entries S r r K ∈ theory M x := by
  apply entries_of_cells
  intro i j hi hj
  obtain ⟨F,_,_,major,_,hs,_,_⟩ := data.2 i j hi hj
  ipra_derive [hs, hf := sum_interval weight major]
  exact interval_difference hf (.andI (reflexive _) (transitive hf.andE₁ hf.andE₂))
    (rationalEq_trans hs (rationalEq_trans (rationalEq_of_eq (subtract_zero_right _))
      (rationalEq_recode _)).eqSymm)

#print axioms sieveStep.start

end LeanProofs.IPRA.AnalyticNumberTheory.HarmonicUpper
