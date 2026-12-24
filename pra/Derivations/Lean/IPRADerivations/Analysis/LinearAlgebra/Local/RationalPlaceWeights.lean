import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPlaceRows
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalImageHeightProduct

/-! # Weighted row pairs and the height of a transformed column -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1500000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open GaussianL1 (norm1)
open RationalIntegralBlocks (integerRect)
open RationalRowEvaluation (evaluate)

/-- All inputs use the same weight for a given pair of rows. -/
def PlaceRows.weighs (g : PlaceRows) (M : PRAModel) (x : M.V) (F d t i j : PTm 1) : Prop :=
  ∀ {v}, integerRect v d one ∈ theory M x →
    le (t * norm1 (evaluate (g.real i j) (g.imag i j) d v))
      (two * imageHeight F d d v) ∈ theory M x

/-- Each evaluation is controlled without a weight. At least one
weighted evaluation bounds the height from below. Its weight must
also give an upper bound for every integral input. -/
structure WeightedPlaces (M : PRAModel) (x : M.V) (g : PlaceRows) (n q F d s : PTm 1) : Prop where
  read : ∀ i j, lt i n ∈ theory M x → lt j q ∈ theory M x → g.weighs M x F d one i j
  hit : ∀ {v}, integerRect v d one ∈ theory M x →
    ∃ i j t, lt i n ∈ theory M x ∧ lt j q ∈ theory M x ∧ le t s ∈ theory M x ∧
      g.weighs M x F d t i j ∧ le (imageHeight F d d v)
        (t * norm1 (evaluate (g.real i j) (g.imag i j) d v)) ∈ theory M x

variable {M : PRAModel} {x : M.V} {g : PlaceRows} {F d t i j : PTm 1}

theorem PlaceRows.weighs.forget (h : g.weighs M x F d t i j) (ht : le one t ∈ theory M x) :
    g.weighs M x F d one i j := by
  intro v iv
  exact ipra_fact [ht,cap := h iv] => le_trans (mul_le_mul_right _ ht) cap

#print axioms PlaceRows.weighs.forget

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
