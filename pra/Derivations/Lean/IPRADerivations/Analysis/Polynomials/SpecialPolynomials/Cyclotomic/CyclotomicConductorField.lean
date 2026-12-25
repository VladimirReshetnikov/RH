import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalConductorField
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicFieldFamily

/-! # The computed cyclotomic field for a factored conductor

In a generated model take one finite context in which the same trace
order and row program work at every prime. The power-basis comparison
then gives the field law for the computed table at that point. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.DescendingPrimeFactors

open_ipra
open LeanProofs.IPRA.Analysis
open CyclotomicPowerColumn (baseTable base_field_of_family)
open RationalBlockAlgebraDeterminant (isRatField)
open RationalStarAlgebraTraceForm (stdCol)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory of_derivation)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open Totient (phi)

variable {D : PRAModel} {x : D.V} {M limit : PTm 1}

theorem Chain.base_field (c : Chain D x M limit) :
    isRatField (baseTable M) (stdCol (phi M) zero) (phi M) ∈ theory D x := by
  obtain ⟨A,G,build⟩ := c.split_tower
  obtain ⟨Γ,uses,make⟩ := build.obtain_context
  exact of_derivation uses (base_field_of_family (A := A) (G := G) fun q hq => (make q hq).split)

theorem Conductor.base_field (c : Conductor D x M) :
    isRatField (baseTable M) (stdCol (phi M) zero) (phi M) ∈ theory D x := by
  obtain ⟨_,_,build⟩ := c.split_field
  obtain ⟨_,uses,_,make⟩ := build.obtain_context
  exact of_derivation uses (base_field_of_family make)

#print axioms Chain.base_field
#print axioms Conductor.base_field

end LeanProofs.IPRA.AnalyticNumberTheory.DescendingPrimeFactors
