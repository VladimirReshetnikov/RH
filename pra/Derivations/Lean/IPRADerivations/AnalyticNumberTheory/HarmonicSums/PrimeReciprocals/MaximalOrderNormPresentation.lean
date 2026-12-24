import IPRADerivations.Analysis.LinearAlgebra.Local.RationalClassModulusMultiple
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.MaximalOrderPresentations

/-! # Presenting arbitrary full ideals of the computed maximal order

Multiplying the class denominator by the index of an ideal gives
a common modulus that also works on that ideal itself. -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1500000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open RationalCosetCode (latticeMem)
open RationalIntegralAdjugate (weight)
open RationalMatrixScaling (scaleMat)
open RationalSignedInteger (natCode)

variable {M : PRAModel} {x : M.V} {p : OrderProgram} {r A : PTm 1}

theorem OrderProgram.enlarged_multiple (ord : orderData p.E p.e p.d p.D ∈ theory M x)
    (hr : le one r ∈ theory M x) :
    let q := p.enlarged
    ClassPresentations M x q.E q.e q.d q.D (r * classDenominator q.d q.D) :=
  OrderProgram.enlarged_presentations_at (p := p) ord
    (class_modulus_mul (OrderProgram.enlarged_maximal (p := p) ord).data hr)

theorem OrderProgram.enlarged_ideal (ord : orderData p.E p.e p.d p.D ∈ theory M x)
    (a : fullIdeal p.enlarged.E A p.enlarged.d ∈ theory M x) :
    let q := p.enlarged
    let m := weight A q.d * classDenominator q.d q.D
    latticeMem A q.d (scaleMat (natCode m) q.e q.d one) ∈ theory M x ∧
      ∃ X Y, IdealPresentation M x q.E q.e q.d A m m X Y := by
  have hw := ipra_fact [a] => a.andE₂.andE₁
  have c := OrderProgram.enlarged_multiple (p := p) ord hw
  exact c.ideal (OrderProgram.enlarged_maximal (p := p) ord).data a
    (by ipra_derive []; exact dvd_refl _)

#print axioms OrderProgram.enlarged_multiple
#print axioms OrderProgram.enlarged_ideal

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
