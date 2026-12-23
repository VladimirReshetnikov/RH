import IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalPrimeProductCoefficient
import IPRADerivations.Analysis.Exponential.FiniteSeries.Graded.CollisionCredit
import IPRADerivations.Foundations.CeilingDivision

/-! # One prime power for all collision credits in a product -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalPrimeMatrixReplay

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Foundations.CeilingDivision (ceilDiv ceilDiv_mul)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open GradedExponential (collisionCredit collision_credit_total)
open RationalArgmin (rationalEq)
open RationalArithmetic (multiply)
open RationalDeterminantPrimeIntegral (integral)
open RationalFiniteProduct (product)
open RationalPrimeSumFloor (atLeast)
open RationalPrimeValuation (ratio)

variable {M : PRAModel} {x : M.V}

theorem weighted_collision (f : PTm 2) (p L y z c U : PTm 1) (k : ZT 1)
    (hp : prime p ∈ theory M x) (hc : integral p c ∈ theory M x) :
    let J := ceilDiv (two*L*U) p
    let w := collisionCredit p U
    rationalEq y (multiply (multiply c (ratio p J zero)) (product f L z)) ∈ theory M x →
    (∀ j : PTm 1, lt j L ∈ theory M x →
      atLeast p (k - ZT.ofNat w) (inst2 f j z) ∈ theory M x) →
    weightedProduct (theory M x) p L y k := by
  intro J w eq terms
  refine weighted_prime_power f p L y z c J w k hp eq hc ?_ terms
  ipra_derive [hp]
  have pos := le_trans Common.one_le_two hp.andE₁
  exact collision_credit_total pos (ceilDiv_mul (two*L*U) p pos)

#print axioms weighted_collision

end LeanProofs.IPRA.Analysis.RationalPrimeMatrixReplay
