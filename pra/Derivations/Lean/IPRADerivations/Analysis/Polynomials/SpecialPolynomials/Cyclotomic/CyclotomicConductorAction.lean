import IPRADerivations.Analysis.LinearAlgebra.Local.RationalFieldCycle
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicConductorField
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicPrimitiveAction

/-! # The integral cyclic action on the computed base

Every divisor of a factored conductor gives a single action on its
power basis. The integer matrix, the period and the determinant
condition at all intermediate powers are certified together. -/

set_option autoImplicit false
set_option maxHeartbeats 940000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.Analysis.CyclotomicPowerColumn

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open Primes (prime)
open Totient (phi)
open RationalCyclicAction (exactOrder exact_stride integralCycle cycle_of_field)
open RationalIntegralBlocks (integer_power)
open RationalMetricGraph (TraceOrder)
open RationalMetricGraph.TraceOrder (RowGenerator SplitField)
open RationalStarAlgebraTraceForm (stdCol)

theorem primitive_cycle {n : ℕ} {Γ : List (Fm PTm n)} {P N : PTm n}
    {A : TraceOrder n} {G : RowGenerator n}
    (hd : Γ ⊢[PRAAx] lt one (phi P))
    (family : ∀ q, (Γ ⊢[PRAAx] prime q) → SplitField Γ q P A G)
    (d : Γ ⊢[PRAAx] dvd N P) :
    Γ ⊢[PRAAx] integralCycle (baseTable P) (stdCol (phi P) zero)
      (primitiveAction P N) (phi P) N := by
  have hP := (family two PhiLower.prime_two).positive
  have ord : Γ ⊢[PRAAx] exactOrder (entry (baseTable P) one) (phi P) P :=
    base_order_all hd family
  have level := factor_of_dvd d
  have hs := OrderTactics.one_le_of_mul_right (le_congr (.eqRefl _) level hP)
  exact cycle_of_field (base_field_of_family family) (primitive_regular N hP hd)
    (integer_power _ (base_generator_integer hP hd)) (exact_stride hs level ord)

#print axioms primitive_cycle

end LeanProofs.IPRA.Analysis.CyclotomicPowerColumn

namespace LeanProofs.IPRA.AnalyticNumberTheory.DescendingPrimeFactors

open_ipra
open LeanProofs.IPRA.Analysis
open CyclotomicPowerColumn (baseTable primitiveAction primitive_cycle)
open RationalCyclicAction (integralCycle)
open RationalStarAlgebraTraceForm (stdCol)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory of_derivation)
open LeanProofs.IPRA.Foundations.MaximalContexts (Supported)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open Totient (phi)

theorem Conductor.primitive_cycle {D : PRAModel} {x : D.V} {P N : PTm 1}
    (c : Conductor D x P) (d : dvd N P ∈ theory D x) :
    integralCycle (baseTable P) (stdCol (phi P) zero) (primitiveAction P N) (phi P) N ∈
      theory D x := by
  obtain ⟨_,_,build⟩ := c.split_field
  obtain ⟨_,uses,⟨data,make⟩,div⟩ := (build.and (Supported.fact d)).obtain_context
  have hd := le_congr (.eqRefl _) (make two PhiLower.prime_two).degree data.dimension
  exact of_derivation uses (CyclotomicPowerColumn.primitive_cycle hd make div)

#print axioms Conductor.primitive_cycle

end LeanProofs.IPRA.AnalyticNumberTheory.DescendingPrimeFactors
