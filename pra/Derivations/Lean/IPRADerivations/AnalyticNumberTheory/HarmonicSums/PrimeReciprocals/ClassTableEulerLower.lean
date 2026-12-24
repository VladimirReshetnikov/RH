import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.ClassTableOrderedGrowth
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPrincipalDensity

/-! # A lower Euler estimate from the order and local maximality

Use the order itself as the reference ideal. The computed density
factor supplies both the row count and the early size bounds.
The selection test may omit the small exceptional primes. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassTable

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Foundations
open RationalMatrixAlgebra (identityMat)

def lowerTable (E e d D v : PTm 1) : ClassTable :=
  ⟨E,e,d,D,identityMat d,tableFactor e d D,v,zero,zero,zero⟩

variable {M : PRAModel} {x : M.V} {E e d D v k B : PTm 1} {V : PTm 2}

theorem euler_weight_lower (ord : orderData E e d D ∈ theory M x)
    (fit : le (densityFactor e d D * pw two k) v ∈ theory M x) :
    let b := lowerTable E e d D v
    let g := (b.orderedRows v).degreeTail
    let N := b.orderedCount v one
    b.MaximalBelow M x →
    (∀ t, lt t N ∈ theory M x →
      le (two + B) ((b.orderedRows v).modulus t) ∈ theory M x →
      WeightedSelection.selected M x V t (var 0)) →
    le ((two + k) * WeightedSelection.denominator g N (var 0))
      (two * densityFactor e d D * pw (succ (succ B)) d *
        WeightedSelection.weight g V N (var 0)) ∈ theory M x := by
  intro b g N h keep
  have hv := ipra_fact [fit] => le_trans
    (Common.one_le_mul _ _ (densityFactor_pos e d D) (pw_one_le Common.one_le_two k)) fit
  have a := ipra_fact [ord] => order_ideal ord
  have cap : le (tableFactor e d D) b.C ∈ theory M x := by
    ipra_derive []
    exact le_refl _
  exact ordered_growth (b := b) ord a cap h hv (principal_density ord) fit keep

#print axioms euler_weight_lower

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassTable
