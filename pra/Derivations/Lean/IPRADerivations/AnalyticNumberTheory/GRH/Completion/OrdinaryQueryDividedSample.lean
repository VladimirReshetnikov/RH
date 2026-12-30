import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.RationalPrescribedDivisor
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryOutsideDivisor
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryShortProduct

/-! # A product of the prescribed primes divided by the level factors

Choose equal rank and dimension. There are no auxiliary columns.
The lower bound at each prime follows from the definition of the
prescribed product and the support of the divisor. -/

set_option autoImplicit false
set_option maxHeartbeats 6380000
set_option maxRecDepth 62500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra

open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GeneratedModels (theory mem_and_iff of_derivation)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open GaussianRationalMetric (bounded)
open OrdinaryInvolutionQueryRule (Request)
open Primes (prime)
open RationalArithmetic (multiply)
open RationalDivision (divide rationalEq_refl)
open RationalGaussianEmbedding (embed)
open RationalPrimeValuation (nonzero nonzero_multiply prescribed_divisor divisorReciprocal
  divisor_reciprocal_bound)
open TerminalJoinNearBound (rankFraction)

variable {Γ : List (Fm PTm 1)} (q : Request) (r e M : PTm 1)

def dividedPrice :=
  let X := sampleProduct q r r e M (principalData q q.tailOrder one).far
  let T := outsideDivisor q r r e M
  le one (frameDen q r r e) ⋏
    bounded (embed (divide X (chosenLift q r e))) (T*frameNum q r r e) (frameDen q r r e)

theorem divided_orders {p : PTm 1}
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) q.N)
    (guard : Γ ⊢[PRAAx] q.supplyGuard q.tailOrder) (hp : Γ ⊢[PRAAx] prime p) :
    let X := sampleProduct q r r e M (principalData q q.tailOrder one).far
    let g := divisorReciprocal (outsideDivisor q r r e M)
    Γ ⊢[PRAAx] nonzero g ⋏ localSplit q r r e M p g X := by
  have support := outside_orders q r r e M hN guard hp
  exact prescribed_divisor (sampleOrders q r r e M) (var 0) _ hp
    (outside_size q r r e M hN guard).andE₁ support.andE₁ support.andE₂

theorem divided_product {D : PRAModel} {x : D.V}
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) q.N)
    (guard : q.supplyGuard q.tailOrder ∈ theory D x)
    (hr : le one r ∈ theory D x) (he : le one e ∈ theory D x) (hm : le one M ∈ theory D x)
    (price : dividedPrice q r e M ∈ theory D x) :
    let X := sampleProduct q r r e M (principalData q q.tailOrder one).far
    let g := divisorReciprocal (outsideDivisor q r r e M)
    productComparison q r r e M (multiply g X) (theory D x) := by
  intro X g
  have bound : (nonzero (multiply g X) ⋏ shortProductBound q r r e (multiply g X))
      ∈ theory D x := by
    ipra_derive [guard,price]
    have nz := (divided_orders q r e M hN guard PhiLower.prime_two).andE₁
    exact .andI (nonzero_multiply nz (sample_product_nonzero q r r e M _))
      (divisor_reciprocal_bound (outside_size q r r e M hN guard).andE₁ price.andE₁ price.andE₂)
  obtain ⟨nz,cap⟩ := mem_and_iff.mp bound
  refine ⟨⟨hr,of_derivation .nil (le_refl r),of_derivation .nil ?_,he,hm⟩,nz,cap,?_⟩
  · unfold rankFraction
    exact mul_le_mul_right r (le_add_right _ _)
  intro p hp _
  refine ⟨g,X,of_derivation .nil (rationalEq_refl _),?_⟩
  ipra_derive [guard,hp]
  exact (divided_orders q r e M hN guard hp).andE₂

#print axioms divided_orders
#print axioms divided_product

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
