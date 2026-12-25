import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicConductorField
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.RadicalIntegralOrder

/-! # Order data for the computed cyclotomic base

The field law for the computed table completes the arithmetic data
of the first block used in the radical order program. -/

set_option autoImplicit false
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.AnalyticNumberTheory.DescendingPrimeFactors

open_ipra
open LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open Totient (phi)

variable {D : PRAModel} {x : D.V} {M limit : PTm 1}

theorem Chain.cyclotomic_order (c : Chain D x M limit) :
    orderData (cyclotomicOrder M).E (cyclotomicOrder M).e (phi M) (cyclotomicOrder M).D ∈ theory D x := by
  ipra_derive [hM := c.positive,fld := c.base_field]
  exact cyclotomicOrder_data hM fld

theorem Conductor.cyclotomic_order (c : Conductor D x M) :
    orderData (cyclotomicOrder M).E (cyclotomicOrder M).e (phi M) (cyclotomicOrder M).D ∈ theory D x := by
  ipra_derive [hM := c.two_le,fld := c.base_field]
  exact cyclotomicOrder_data (le_trans Common.one_le_two hM) fld

#print axioms Chain.cyclotomic_order
#print axioms Conductor.cyclotomic_order

end LeanProofs.IPRA.AnalyticNumberTheory.DescendingPrimeFactors
