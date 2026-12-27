import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryProductSamples
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQuerySampleProduct

/-! # Choosing the arithmetic product before the real estimates

Use the least orders up to any bound covering the far cutoff.
Even unit rank and unit degree give a nonzero product satisfying
all prime tests. The real estimates may need other dimensions and
a different split of the product. -/

set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 54000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GeneratedModels (theory of_derivation)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open Primes (prime)
open RationalArgmin (rationalEq)
open RationalArithmetic (multiply)
open RationalGaussianEmbedding (scalarOne)
open RationalPrimeValuation (nonzero)
open TerminalJoinNearBound (rankFraction)

variable {Γ : List (Fm PTm 1)} {D : PRAModel} {x : D.V}
  (q : Request) (r v e M N : PTm 1)

theorem sample_product_at {p : PTm 1} (hp : Γ ⊢[PRAAx] prime p)
    (far : Γ ⊢[PRAAx] le (principalData q q.tailOrder one).far N) :
    let z := principalData q q.tailOrder one
    let w := clearingPair q r v e (sampleProduct q r v e M N) scalarOne
    Γ ⊢[PRAAx] w.sampledValue q M (pw p (enlargedCharge q e p)) (e*z.lifts*z.rank) p := by
  intro z w
  ipra_rcases lt_or_le p N as early | late with [hp,far]
  · exact sample_product_below q r v e M N hp early
  exact sample_product_above q r v e M N hp far late

theorem finite_sample_product (hr : le one r ∈ theory D x) (rv : le r v ∈ theory D x)
    (rank : rankFraction q.movingInputs cutoffCoordinate (movingOrder q.tailOrder) r v ∈ theory D x)
    (he : le one e ∈ theory D x) (hm : le one M ∈ theory D x)
    (far : le (principalData q q.tailOrder one).far N ∈ theory D x) :
    finiteSamples q r v e (sampleProduct q r v e M N) scalarOne M (theory D x) := by
  refine ⟨hr,rv,rank,he,hm,?_⟩
  intro p hp _ _
  ipra_derive [hp,far]
  exact sample_product_at q r v e M N hp far

theorem represented_of_sample_split {g y : PTm 1}
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) q.N)
    (hr : le one r ∈ theory D x) (rv : le r v ∈ theory D x)
    (rank : rankFraction q.movingInputs cutoffCoordinate (movingOrder q.tailOrder) r v ∈ theory D x)
    (he : le one e ∈ theory D x) (hm : le one M ∈ theory D x)
    (far : le (principalData q q.tailOrder one).far N ∈ theory D x)
    (eq : rationalEq (multiply g y) (sampleProduct q r v e M N) ∈ theory D x) :
    representedTests q r v e g y M D x :=
  represented_of_product q hN (of_derivation .nil (sample_product_nonzero q r v e M N))
    (finite_sample_product q r v e M N hr rv rank he hm far) eq

theorem unit_sample_product (D : PRAModel) (x : D.V)
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) q.N) :
    let Q := sampleProduct q one one one one (principalData q q.tailOrder one).far
    nonzero Q ∈ theory D x ∧ representedTests q one one one Q scalarOne one D x := by
  have pos : le one one ∈ theory D x := of_derivation .nil (le_refl _)
  refine ⟨of_derivation .nil (sample_product_nonzero _ _ _ _ _ _),represented_of_finite q hN ?_⟩
  exact finite_sample_product q _ _ _ _ _ pos pos
    (of_derivation .nil (mul_le_mul_right one (le_add_right _ _))) pos pos
    (of_derivation .nil (le_refl _))

#print axioms sample_product_at
#print axioms finite_sample_product
#print axioms represented_of_sample_split
#print axioms unit_sample_product

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
