import IPRADerivations.Analysis.LinearAlgebra.Local.RationalOrderedPrimeList
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SieveCutoffRange
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SurfaceScaledLabelEstimate

/-! # A table at the determinant sieve cutoff

Take the surface exponent to be the dimension of the order.
The capacity covers both the row count and the degree. The
ordered enumeration replaces all three initial row programs. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassTable

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge
open RationalFiniteSum (dyadicCost)

def eulerTable (E e d D A r L H : PTm 1) : ClassTable :=
  let C := tableFactor e d D + d
  let Z := dyadicCost H d + num 3 * C
  ⟨E,e,d,D,A,C,sieveCutoff r d L C Z,zero,zero,zero⟩

variable {M : PRAModel} {x : M.V} {E e d D A r L H : PTm 1}

theorem euler_capacity (E e d D A r L H : PTm 1) :
    let b := eulerTable E e d D A r L H
    le (tableFactor e d D) b.C ∈ theory M x ∧ le d b.C ∈ theory M x := by
  constructor
  · ipra_derive []
    exact le_add_right _ _
  · ipra_derive []
    exact le_add_left _ _

theorem euler_range (ord : orderData E e d D ∈ theory M x) (A r L H : PTm 1) :
    le (pw two L) (eulerTable E e d D A r L H).v ∈ theory M x := by
  ipra_derive [ord]
  exact dyadic_le_sieveCutoff ord.andE₂.andE₂.andE₂.andE₂

theorem euler_positive (ord : orderData E e d D ∈ theory M x) (A r L H : PTm 1) :
    le one (eulerTable E e d D A r L H).v ∈ theory M x :=
  ipra_fact [fit := euler_range ord A r L H] => le_trans (pw_one_le Common.one_le_two L) fit

#print axioms euler_capacity
#print axioms euler_range
#print axioms euler_positive

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassTable
