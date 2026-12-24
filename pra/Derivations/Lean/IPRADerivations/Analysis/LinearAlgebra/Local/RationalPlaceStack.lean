import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPlaceCoverage
import IPRADerivations.Foundations.GeneratedModels.PairDecoding

/-! # A single matrix containing all the evaluation pairs -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1800000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory decode_rectangle decode_pair)
open RationalBlockMatrices (subMat subst_subMat)
open RationalMatrixAlgebra (matEq subst_matEq)

/-- Real and imaginary rows occupy consecutive positions, with
the column index of the place varying fastest. -/
def PlaceRows.stacked (g : PlaceRows) (M : PRAModel) (x : M.V) (n q G d : PTm 1) : Prop :=
  ∀ i j, lt i n ∈ theory M x → lt j q ∈ theory M x →
    matEq (subMat G ((i*q+j)*two+zero) zero one d) (g.real i j) one d ∈ theory M x ∧
    matEq (subMat G ((i*q+j)*two+one) zero one d) (g.imag i j) one d ∈ theory M x

variable {M : PRAModel} {x : M.V} {g : PlaceRows} {n q G d s b t i j k l : PTm 1}

theorem PlaceRows.stacked.covers (h : g.stacked M x n q G d)
    (dim : (d ≐ two*(n*q)) ∈ theory M x) (hq : le one q ∈ theory M x) :
    g.covers M x n q G d d := by
  intro a ha
  obtain ⟨b,hb,which⟩ := decode_pair dim ha
  obtain ⟨i,j,hi,hj,eq⟩ := decode_rectangle hb hq
  obtain ⟨re,im⟩ := h i j hi hj
  refine ⟨i,j,hi,hj,?_⟩
  rcases which with e | e
  · left
    ipra_derive [e,eq,re]
    ipra_rw [e,eq] using [subst_matEq,subst_subMat]
    exact re
  · right
    ipra_derive [e,eq,im]
    ipra_rw [e,eq] using [subst_matEq,subst_subMat]
    exact im

#print axioms PlaceRows.stacked.covers

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
