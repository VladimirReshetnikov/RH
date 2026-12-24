import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.ClassTableEulerLower
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.EulerDensityCutoff

/-! # Dyadic lower estimate with a cutoff-independent coefficient

If L is below the density factor, the selected Euler product
already exceeds or equals one. Otherwise use the remaining exponent
after reserving the density factor. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassTable

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory mem_or_iff of_derivation)
open LeanProofs.IPRA.Foundations
open LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge

variable {M : PRAModel} {x : M.V} {E e d D L r B : PTm 1} {V W : PTm 2} {act : PTm 3}

def lowerCoefficient (e d D B : PTm 1) :=
  let C := densityFactor e d D
  C + two * C * pw (succ (succ B)) d

theorem dyadic_lower (ord : orderData E e d D ∈ theory M x) :
    let b := lowerTable E e d D (pw two L)
    let g := (b.orderedRows b.v).degreeTail
    let N := b.orderedCount b.v one
    b.MaximalBelow M x →
    (∀ t, lt t N ∈ theory M x →
      le (two + B) ((b.orderedRows b.v).modulus t) ∈ theory M x →
      WeightedSelection.selected M x V t (var 0)) →
    le (L * WeightedSelection.denominator g N (var 0))
      (lowerCoefficient e d D B * WeightedSelection.weight g V N (var 0)) ∈ theory M x := by
  intro b g N maximal keep
  have den := WeightedSelection.denominator_le (D := M) (x := x) g V N (var 0)
  rcases mem_or_iff.mp (of_derivation (M := M) (x := x) .nil
    (lt_or_le L (densityFactor e d D))) with small | large
  · ipra_derive [small,den]
    exact Common.mul_le_mul (le_trans (le_of_lt small) (le_add_right _ _)) den
  · have fit := ipra_fact [large] => density_fit large
    have h := euler_weight_lower ord fit maximal keep
    exact ipra_fact [large,den,h] => density_absorb large den h

#print axioms dyadic_lower

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassTable
