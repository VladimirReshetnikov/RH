import IPRADerivations.Analysis.LinearAlgebra.Local.RationalClassSeedBound
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.ClassTableEulerWidth
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.ClassTableOrderedBalance
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.MaximalOrderEulerUpper

/-! # Euler upper estimate from a symmetric action on its image

The same cutoff supplies the label representatives and the Euler
factors. Multiplicities need no separate balance hypothesis. -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1300000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open ClassTable
open LeanProofs.IPRA.Foundations
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)

variable {M : PRAModel} {x : M.V} {p : OrderProgram}
variable {L r : PTm 1} {W : PTm 2} {act : PTm 3}

theorem OrderProgram.euler_symmetric (ord : orderData p.E p.e p.d p.D ∈ theory M x)
    (size : le one L ∈ theory M x) (rank : le one r ∈ theory M x) :
    let q := p.enlarged
    let b := upperTable q.E q.e q.d q.D r L
    let H := pw two L
    let g := (b.orderedRows H).degreeTail
    let N := b.orderedCount H one
    b.SymmetricLabels M x act → b.OntoLabels M x r act →
    (b.orderedRows H).withPartners.LabelAction M x W N (b.orderedCount H two) r act →
    le (pw (WeightedSelection.weight g W N (var 0)) r)
      (upperCoefficient q.e q.d q.D r * L *
        pw (WeightedSelection.denominator g N (var 0)) r) ∈ theory M x := by
  intro q b H g N sym onto action
  have h := OrderProgram.enlarged_maximal (p := p) ord
  let A := RationalMatrixAlgebra.identityMat q.d
  let C := classSurfaceCost q.e q.d q.D
  have cap := (euler_capacity (M := M) (x := x) q.E q.e q.d q.D A r L C).1
  have wide := ipra_fact [o := h.data,cap,width := euler_width h.data size rank A C] =>
    le_trans (class_seed_bound o) (le_trans cap width)
  refine OrderProgram.euler_upper (p := p) ord size rank ?_ action
  exact ordered_balance (b := b) (B := H) h.data (ipra_fact [o := h.data] => order_ideal o)
    cap (maximal_of_all (b := b) h.test) (euler_positive h.data A r L C) wide rank sym onto action

#print axioms OrderProgram.euler_symmetric

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
