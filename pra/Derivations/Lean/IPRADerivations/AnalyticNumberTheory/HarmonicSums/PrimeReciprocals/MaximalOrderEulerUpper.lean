import IPRADerivations.Analysis.LinearAlgebra.Local.RationalMaximalOrder
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.ClassTableSingleLabel

/-! # Euler upper estimates on the computed order

The enlarged order supplies all local tests at the sieve cutoff.
Several labels still require balance and the action on the
selected factors. A single label works for any selection. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open ClassTable
open LeanProofs.IPRA.Foundations
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)

variable {M : PRAModel} {x : M.V} {p : OrderProgram}
variable {L r B : PTm 1} {V W : PTm 2} {act : PTm 3}

theorem OrderProgram.euler_upper (ord : orderData p.E p.e p.d p.D ∈ theory M x)
    (size : le one L ∈ theory M x) (rank : le one r ∈ theory M x) :
    let q := p.enlarged
    let b := upperTable q.E q.e q.d q.D r L
    let H := pw two L
    let g := (b.orderedRows H).degreeTail
    let N := b.orderedCount H one
    ClassMask.balanced M x q.E q.e q.d q.D r act →
    (b.orderedRows H).withPartners.LabelAction M x W N (b.orderedCount H two) r act →
    le (pw (WeightedSelection.weight g W N (var 0)) r)
      (upperCoefficient q.e q.d q.D r * L *
        pw (WeightedSelection.denominator g N (var 0)) r) ∈ theory M x := by
  intro q b H g N balance action
  have h := OrderProgram.enlarged_maximal (p := p) ord
  exact balanced_upper h.data size rank balance (maximal_of_all (b := b) h.test) action

theorem OrderProgram.euler_single (ord : orderData p.E p.e p.d p.D ∈ theory M x)
    (size : le one L ∈ theory M x) (W : PTm 2) :
    let q := p.enlarged
    let b := upperTable q.E q.e q.d q.D one L
    let H := pw two L
    let g := (b.orderedRows H).degreeTail
    let N := b.orderedCount H one
    le (WeightedSelection.weight g W N (var 0))
      (upperCoefficient q.e q.d q.D one * L * WeightedSelection.denominator g N (var 0)) ∈ theory M x := by
  intro q b H g N
  have h := OrderProgram.enlarged_maximal (p := p) ord
  exact single_upper h.data size W (maximal_of_all (b := b) h.test)

#print axioms OrderProgram.euler_upper
#print axioms OrderProgram.euler_single

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
