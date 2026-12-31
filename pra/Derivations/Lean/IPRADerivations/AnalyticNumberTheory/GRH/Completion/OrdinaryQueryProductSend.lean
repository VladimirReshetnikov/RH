import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryDefectSupport
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryFactorStabilizer

/-! # Multiplication at the three marked places

The identity sends the pointwise product to the assigned representative
of the product index. The last array of rows is arbitrary because
the field prime lies outside the support of both points. -/

set_option autoImplicit false
set_option maxHeartbeats 6700000
set_option maxRecDepth 82000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GeneratedModels (theory of_derivation pull pull_bounds)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open Fermat (subst_prime)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open OrdinaryMovingTrace (atLevel trace_basis_at_level)
open PrimeRemainderAdmissibleRanks (auxiliaryRank)
open Primes (prime)
open RationalDoubleCoset (markedSend threeMarks threeData twoPrimeRows two_prime_send
  point two_prime_product_at)
open RationalMatrixAlgebra (identityMat matMul matEq)
open RationalStarAlgebraTraceForm (basisTraceGram blockMetric)
open TerminalLiftLevel (selected_factors)

namespace PrincipalSlots

def third := fieldPrime rankRequest.movingInputs (movingOrder rankRequest.tailOrder)

def productRow (x i k : PTm 1) :=
  let d := dimension x
  row x (matMul (leftMatrix x i) (leftMatrix x k) d d d)
    (matMul (rightMatrix x i) (rightMatrix x k) d d d)

def productSend (x i k J : PTm 1) :=
  let X := inst1 cutoffCoordinate x
  let T := atLevel (inst1 rankRequest.movingInputs.twist x) X
  let U := auxiliaryRank X
  let h := degree x
  let W := blockMetric (inst1 conjugate x) U h
  let marks := threeData (inst1 first x) (inst1 second x) (inst1 third x) (U*h) h W J
  markedSend twoPrimeRows threeMarks T.E T.a (basisTraceGram T.E T.C h) U h (inst1 second x)
    marks (identityMat (U*h)) (groupRow x (productIndex x i k)) (productRow x i k)

theorem third_prime :
    [rankRequest.supplyGuard rankRequest.tailOrder] ⊢[PRAAx]
      prime third ⋏ lt first third ⋏ lt second third := by
  let q := rankRequest
  let s := q.movingInputs
  let t := q.tailOrder
  have hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) q.N := le_add_left _ _
  have cert := prime_of_supply q t one hN
  have f := selected_factors s cutoffCoordinate (movingOrder t) one (fieldDiscriminant s)
    (query_twist_residue q hN).wk cert
  exact .andI f.andE₂.andE₂.andE₂.andE₁ (level_pair_below_third q hN .hyp0)

end PrincipalSlots

open PrincipalSlots (first second third groupSize productSend)

variable {M : PRAModel} {z : M.V} {x i k : PTm 1}

theorem dominatesAt.third_prime (hi : dominatesAt M z x) :
    (prime (inst1 third x) ⋏ lt (inst1 first x) (inst1 third x) ⋏
      lt (inst1 second x) (inst1 third x)) ∈ theory M z := by
  have dom : dominates M (M.tm.eval x ![z]) := (pull_bounds M z x cutoffCoordinate queryBound).mp hi
  have supply := (pull M z x (rankRequest.supplyGuard rankRequest.tailOrder)).mpr
    (dom.ordinary_supply RHEndpointUnit.cutoff)
  have f := of_derivation (ipra_uses [supply]) (PrincipalSlots.third_prime.subst ![x])
  simp only [Fm.subst_and,subst_prime,subst_lt] at f
  exact f

theorem dominatesAt.product_row_at (hi : dominatesAt M z x) (r i k : PTm 1) :
    let d := PrincipalSlots.dimension x
    let atRow := fun t => point twoPrimeRows r (inst1 second x) d t
    matEq (atRow (PrincipalSlots.productRow x i k))
      (matMul (atRow (PrincipalSlots.groupRow x i)) (atRow (PrincipalSlots.groupRow x k)) d d d) d d
      ∈ theory M z := by
  have pq := hi.principal_parameters.2.1
  dsimp only
  ipra_derive [pq]
  exact two_prime_product_at r _ (PrincipalSlots.leftMatrix x i) (PrincipalSlots.rightMatrix x i)
    (PrincipalSlots.leftMatrix x k) (PrincipalSlots.rightMatrix x k) pq

theorem dominatesAt.group_product_send (hi : dominatesAt M z x) (J : PTm 1)
    (g : lt i (groupSize x) ∈ theory M z) (h : lt k (groupSize x) ∈ theory M z) :
    productSend x i k J ∈ theory M z := by
  have bd := hi.principal_parameters.1
  have pq := hi.principal_parameters.2.1
  have n := hi.third_prime
  have f := hi.group_stabilizers g h
  ipra_derive [bd,pq,n,f]
  have tr := trace_basis_at_level _ (inst1 cutoffCoordinate x) (rank_twist_at x)
  exact two_prime_send (J := J) (tr.weaken (List.nil_subset _)) bd.andE₁ bd.andE₂.andE₁ n.andE₁ pq
    (Order.ne_symm (Common.ne_of_lt n.andE₂.andE₁)) (Order.ne_symm (Common.ne_of_lt n.andE₂.andE₂))
    f.andE₁ f.andE₂

#print axioms PrincipalSlots.third_prime
#print axioms dominatesAt.third_prime
#print axioms dominatesAt.product_row_at
#print axioms dominatesAt.group_product_send

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
