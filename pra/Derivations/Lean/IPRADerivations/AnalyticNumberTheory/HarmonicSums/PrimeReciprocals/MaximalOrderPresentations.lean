import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.ClassTablePresentations
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.MaximalOrderSymmetricUpper

/-! # Uniform presentations for all classes in the computed maximal overorder -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1700000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open ClassTable
open LeanProofs.IPRA.Foundations
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)

variable {M : PRAModel} {x : M.V} {p : OrderProgram}

theorem OrderProgram.enlarged_presentations_at
    (ord : orderData p.E p.e p.d p.D ∈ theory M x) {k : PTm 1} :
    let q := p.enlarged
    ClassModulus M x q.E q.e q.d q.D k → ClassPresentations M x q.E q.e q.d q.D k := by
  intro q c
  have h := OrderProgram.enlarged_maximal (p := p) ord
  let b := upperTable q.E q.e q.d q.D one one
  let A := RationalMatrixAlgebra.identityMat q.d
  let C := classSurfaceCost q.e q.d q.D
  have pos : le one (one : PTm 1) ∈ theory M x := by
    ipra_derive []
    exact le_refl _
  have cap := (euler_capacity (M := M) (x := x) q.E q.e q.d q.D A one one C).1
  have wide := ipra_fact [o := h.data,cap,width := euler_width h.data pos pos A C] =>
    le_trans (class_seed_bound o) (le_trans cap width)
  have a := ipra_fact [o := h.data] => order_ideal o
  have max := maximal_of_all (b := b) h.test
  have valid := (ordered_valid (b := b) h.data a cap max one).prefix (ordered_length b one)
  exact valid.presentations (ordered_predecessors (b := b) h.data a cap max one)
    (euler_positive h.data A one one C) wide c

theorem OrderProgram.enlarged_presentations
    (ord : orderData p.E p.e p.d p.D ∈ theory M x) :
    let q := p.enlarged
    ClassPresentations M x q.E q.e q.d q.D (classDenominator q.d q.D) :=
  OrderProgram.enlarged_presentations_at (p := p) ord
    (class_modulus (OrderProgram.enlarged_maximal (p := p) ord).data)

#print axioms OrderProgram.enlarged_presentations_at
#print axioms OrderProgram.enlarged_presentations

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
