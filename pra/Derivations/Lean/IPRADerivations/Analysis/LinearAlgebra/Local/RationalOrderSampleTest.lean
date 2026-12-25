import IPRADerivations.Analysis.LinearAlgebra.Local.RationalBasisMapSamples
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalSampleRowTest

/-! # Rounded Gaussian tests from unrounded samples in the original order

The two constants are fixed before the scale is chosen. The successors
make both constants positive even for zero input bounds. -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2600000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open RationalEmbeddedLength (entries)
open RationalFunctionalPairing (SampleBounds productCost)
open RationalIntegerRounding (rounded_integer)
open RationalMatrixAlgebra (matMul)
open RationalMatrixScaling (scaleMat)
open RationalMatrixTraceAndProjectors (matSub)
open RationalSignedInteger (natCode)

variable {M : PRAModel} {x : M.V} {p : OrderProgram} {R S Q A H : PTm 1}

def OrderProgram.sampleSize (p : OrderProgram) (A : PTm 1) :=
  succ (two * (p.d*(A*p.mapBound) + one))

def OrderProgram.sampleCost (p : OrderProgram) (A H : PTm 1) :=
  succ (two * productCost p.d p.enlarged.D (p.d*(A*p.mapBound))
    (p.d*(p.mapBound*(p.d*(H*p.mapBound)))) one)

theorem OrderProgram.sample_test (op : orderData p.E p.e p.d p.D ∈ theory M x)
    (hq : le one Q ∈ theory M x) (b : SampleBounds M x p.E p.d R S Q A H) :
    RoundedPlaceTest M x p R S Q (p.sampleSize A * Q) (Q * p.sampleCost A H) := by
  have ord := ipra_fact [op] => OrderProgram.enlarged_data (p := p) op
  have table := ipra_fact [ord] => ord.andE₂.andE₂.andE₂.andE₁
  have err (X : PTm 1) : entries (matSub
      (scaleMat (natCode Q) (matMul X p.basisMap one p.d p.d) one p.d)
      (p.roundAt Q X) one p.d) one p.d one ∈ theory M x := by
    ipra_derive []
    exact p.roundAt_error X Q
  have r := (OrderProgram.enlarged_samples (p := p) op b).rounded hq table (err R) (err S)
  suffices t : GaussianRowTest M x p.enlarged (p.roundAt Q R) (p.roundAt Q S)
      Q (p.sampleSize A * Q) (Q * p.sampleCost A H) from ⟨t.bound,t.error⟩
  refine GaussianRowTest.of_bounds (ipra_fact [ord] => ord.andE₂.andE₁) ?_ ?_ r ?_ ?_
  · ipra_derive []
    exact rounded_integer _ _ _ _ _
  · ipra_derive []
    exact rounded_integer _ _ _ _ _
  · unfold OrderProgram.sampleSize
    ipra_derive []
    refine le_congr ?_ (.eqRefl _) (mul_le_mul_right Q (le_succ_self _))
    ipra_ring
  · unfold OrderProgram.sampleCost
    ipra_derive []
    refine le_congr ?_ (.eqRefl _) (mul_le_mul_left Q (le_succ_self _))
    ipra_ring

#print axioms OrderProgram.sample_test

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
