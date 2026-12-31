import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPointTwoPrimes
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryBorderObservation
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryCayleyFactors

/-! # The two primes of the principal level as one auxiliary point

Each pair of isometries gives one point, supported at the selected
primes. Its two matrices have the width used in the finite group.
The dimension equality lets the border construction use the same point
at the auxiliary rank. -/

set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 74000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis.RationalDoubleCoset (isometry subst_isometry point
  twoPrimeRows twoPrimeArgs two_prime_isometric two_prime_left two_prime_right)
open LeanProofs.IPRA.Analysis.RationalStarAlgebraTraceForm (basisTraceGram)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open FinalLevelPlaceCount (fullCount)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryMovingTrace (atLevel trace_basis_at_level)
open PrimeRemainderAdmissibleRanks (auxiliaryRank)

variable {M : PRAModel} {z : M.V} {x A B D F b i : PTm 1}

namespace PrincipalSlots

def matrix (x A : PTm 1) :=
  let W := inst1 cutoffCoordinate x
  let T := atLevel (inst1 rankRequest.movingInputs.twist x) W
  let h := two*fullCount (num 18480) W
  isometry T.E T.a (basisTraceGram T.E T.C h) (inst1 width x) h A

def dimension (x : PTm 1) :=
  let W := inst1 cutoffCoordinate x
  auxiliaryRank W*(two*fullCount (num 18480) W)

def row (x A B : PTm 1) :=
  twoPrimeArgs (dimension x) (inst1 first x) (inst1 second x) A B

end PrincipalSlots

open PrincipalSlots (first second width matrix dimension row)

theorem dominatesAt.principal_point (hi : dominatesAt M z x)
    (l : matrix x A ∈ theory M z) (r : matrix x B ∈ theory M z) :
    auxiliaryPoint twoPrimeRows x (inst1 second x) (row x A B) ∈ theory M z := by
  have dim := hi.principal_parameters.2.2
  dsimp only [matrix] at l r
  ipra_derive [dim,l,r]
  have alg := (trace_basis_at_level _ (inst1 cutoffCoordinate x)
    (rank_twist_at x)).andE₂.andE₁.andE₁
  ipra_rw [dim] at l using [subst_isometry]
  ipra_rw [dim] at r using [subst_isometry]
  exact two_prime_isometric (inst1 first x) (inst1 second x) (alg.weaken (List.nil_subset _)) l r

theorem dominatesAt.principal_read (hi : dominatesAt M z x) (A B : PTm 1) :
    let atPrime := fun p => point twoPrimeRows p (inst1 second x) (dimension x) (row x A B)
    (atPrime (inst1 first x) ≐ A ⋏ atPrime (inst1 second x) ≐ B) ∈ theory M z := by
  have pq := hi.principal_parameters.2.1
  ipra_derive [pq]
  exact .andI (two_prime_left _ _ _ pq) (two_prime_right _ _ _ pq)

theorem dominatesAt.principal_observation (hi : dominatesAt M z x)
    (hr : lt i (rowCount b x) ∈ theory M z)
    (hl : matrix x A ∈ theory M z) (hr' : matrix x B ∈ theory M z)
    (gl : matrix x D ∈ theory M z) (gr : matrix x F ∈ theory M z) :
    observationEntries M z .lift b x (translatedEntry twoPrimeRows twoPrimeRows b x i
      (inst1 second x) (inst1 second x) (row x A B) (row x D F)) :=
  hi.translated_observation hr (hi.principal_point hl hr') (hi.principal_point gl gr)

#print axioms dominatesAt.principal_point
#print axioms dominatesAt.principal_read
#print axioms dominatesAt.principal_observation

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
