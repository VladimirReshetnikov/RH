import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicConductorField
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicEulerRank

/-! # Monic generator data at a factored conductor

The same scalar coefficient list passes the Euler test before
normalization and the quotient domain test after normalization. -/

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.DescendingPrimeFactors

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open GRH.CyclotomicRowsIntegerScalars (integerEntries)
open CyclotomicPowerColumn (coefficientList coefficient_integers euler_rank normalized_domain)
open RationalMonicDomain (domain)
open RationalMonicEulerRows (element)
open RationalMonicRepresentation (regular)
open RationalMonicScalarNorm (multiplicationMatrix)
open RationalPolynomialBuffersGaussianEmbedding (normalized)
open RationalScalarRows (rows)
open Totient (phi)

variable {D : PRAModel} {x : D.V} {P t : PTm 1}

def monicGenerator (P : PTm 1) :=
  let m := phi P
  let F := coefficientList P
  le one m ⋏ integerEntries F m ⋏
    regular (multiplicationMatrix (rows F m) (element F m) m) m ⋏
    domain (rows (normalized F m) m) m

theorem Chain.monic_generator (c : Chain D x P t) :
    monicGenerator P ∈ theory D x := by
  ipra_derive [hp := c.positive,field := c.base_field]
  exact .andI (Order.phi_positive hp) (.andI (coefficient_integers hp)
    (.andI (euler_rank hp) (normalized_domain hp field)))

theorem Conductor.monic_generator (c : Conductor D x P) :
    monicGenerator P ∈ theory D x := by
  ipra_derive [h2 := c.two_le,field := c.base_field]
  have hp := le_trans Common.one_le_two h2
  exact .andI (Order.phi_positive hp) (.andI (coefficient_integers hp)
    (.andI (euler_rank hp) (normalized_domain hp field)))

#print axioms Chain.monic_generator
#print axioms Conductor.monic_generator

end LeanProofs.IPRA.AnalyticNumberTheory.DescendingPrimeFactors
