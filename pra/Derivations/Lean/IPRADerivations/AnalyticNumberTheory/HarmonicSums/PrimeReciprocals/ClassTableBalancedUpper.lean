import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.ClassTableEulerUpper
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.ClassTableBalancedLabels
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalOrderIdeal

/-! # Euler upper estimate for a balanced action

Compute the surface cost and take the order as reference ideal.
All threshold and lattice estimates follow from balance on the
active class list. The coefficient is independent of L. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassTable

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Foundations
open LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge
open RationalMatrixAlgebra (identityMat)
open RationalFiniteSum (dyadicCost)

variable {M : PRAModel} {x : M.V} {E e d D r L : PTm 1}
variable {W : PTm 2} {act : PTm 3}

def upperTable (E e d D r L : PTm 1) :=
  eulerTable E e d D (identityMat d) r L (classSurfaceCost e d D)

def upperCoefficient (e d D r : PTm 1) :=
  coefficient d r (dyadicCost (classSurfaceCost e d D) d + num 3 * (tableFactor e d D + d))

theorem balanced_upper (ord : orderData E e d D ∈ theory M x)
    (size : le one L ∈ theory M x) (rank : le one r ∈ theory M x)
    (balance : ClassMask.balanced M x E e d D r act) :
    let b := upperTable E e d D r L
    let B := pw two L
    let g := (b.orderedRows B).degreeTail
    let N := b.orderedCount B one
    b.MaximalBelow M x →
    (b.orderedRows B).withPartners.LabelAction M x W N (b.orderedCount B two) r act →
    le (pw (WeightedSelection.weight g W N (var 0)) r)
      (upperCoefficient e d D r * L *
        pw (WeightedSelection.denominator g N (var 0)) r) ∈ theory M x := by
  intro b B g N h action
  have a := ipra_fact [ord] => order_ideal ord
  have cost : le one (classSurfaceCost e d D) ∈ theory M x := by
    ipra_derive []
    exact class_surface_pos _ _ _
  exact euler_weight_upper ord a size rank cost h action (balance.lattices ord b.v)

#print axioms balanced_upper

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassTable
