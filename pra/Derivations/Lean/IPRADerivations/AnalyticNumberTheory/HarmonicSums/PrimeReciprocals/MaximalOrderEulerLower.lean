import IPRADerivations.Analysis.LinearAlgebra.Local.RationalMaximalOrder
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.ClassTableDyadicLower

/-! # Euler growth on the computed order

Start with any order. The class search chooses the same enlarged
order for every exponent L and every exceptional bound B. -/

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

theorem OrderProgram.euler_lower (ord : orderData p.E p.e p.d p.D ∈ theory M x) :
    let q := p.enlarged
    let b := lowerTable q.E q.e q.d q.D (pw two L)
    let g := (b.orderedRows b.v).degreeTail
    let N := b.orderedCount b.v one
    (∀ t, lt t N ∈ theory M x →
      le (two + B) ((b.orderedRows b.v).modulus t) ∈ theory M x →
      WeightedSelection.selected M x V t (var 0)) →
    le (L * WeightedSelection.denominator g N (var 0))
      (lowerCoefficient q.e q.d q.D B * WeightedSelection.weight g V N (var 0)) ∈ theory M x := by
  intro q b g N keep
  have h := OrderProgram.enlarged_maximal (p := p) ord
  exact dyadic_lower h.data (maximal_of_all (b := b) h.test) keep

#print axioms OrderProgram.euler_lower

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
