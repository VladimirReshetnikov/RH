import IPRADerivations.Analysis.LinearAlgebra.Local.RationalClassPresentationKernel

/-! # Common presentations at multiples of the class denominator -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1500000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (factorial_quotient)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open RationalCosetCode (latticeMem)
open RationalIntegralAdjugate (weight)
open RationalMatrixScaling (scaleMat)
open RationalSignedInteger (natCode)

variable {M : PRAModel} {x : M.V} {E e d D A r : PTm 1}

theorem class_modulus_mul (ord : orderData E e d D ∈ theory M x) (hr : le one r ∈ theory M x) :
    ClassModulus M x E e d D (r * classDenominator d D) := by
  refine ⟨ipra_fact [hr] => Common.one_le_mul _ _ hr (classDenominator_pos d D),?_⟩
  intro j on
  ipra_derive [ord,on]
  ipra_rcases class_entry ord on as ⟨_,a,bound⟩
  exact ideal_denominator ord a (dvd_congr (mul_comm (classDenominator d D) r)
    (dvd_mul_all r (dvd_of_multiple (factorial_quotient _ _ a.andE₂.andE₁ bound).eqSymm)))

theorem ClassPresentations.ideal (c : ClassPresentations M x E e d D (r * classDenominator d D))
    (ord : orderData E e d D ∈ theory M x) (a : fullIdeal E A d ∈ theory M x)
    (dvd : dvd (weight A d) r ∈ theory M x) :
    latticeMem A d (scaleMat (natCode (r * classDenominator d D)) e d one) ∈ theory M x ∧
    ∃ X Y, IdealPresentation M x E e d A (r * classDenominator d D) (r * classDenominator d D) X Y := by
  have mem := ipra_fact [ord,a,dvd] =>
    ideal_denominator ord a (dvd_mul_all (classDenominator d D) dvd)
  have on := ipra_fact [ord,a] => (class_list ord a).andE₂.andE₁
  have b := ipra_fact [ord,on] => (class_entry ord on).andE₂.andE₁
  have hit := ipra_fact [ord,b,a] => equivalent_of_classIndex ord b a (classIndex_fixed ord a)
  exact ⟨mem,(c.read on).transfer ord b a c.modulus.positive mem hit⟩

#print axioms class_modulus_mul
#print axioms ClassPresentations.ideal

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
