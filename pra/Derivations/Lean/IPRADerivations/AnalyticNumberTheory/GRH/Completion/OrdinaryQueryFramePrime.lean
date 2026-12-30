import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryFrameAction
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryShortProduct
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalFrameVolume
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalModularFrame

/-! # Prime tests for the ordinary frame operator

Use the Gram matrix of the analysis columns WᵀV for the real
estimate. At each comparison prime, choose a shift j and bound the
cost of clearing W divided by p^j. A modular factorization through s
columns gives cost at most sj when W is integral. Different terms of
W can also be cleared separately. -/

set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 62500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra

open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open OrdinaryInvolutionQueryRule (Request)
open Primes (prime)
open RationalDeterminantGramMatrix (gramMatrix)
open RationalFrameRestriction (volume_bound)
open RationalLocalClearing (clearCost frame_order_of_cost)
open RationalLocalModuleLength (pInvPow)
open RationalMatrixScaling (scaleMat)
open RationalMatrixAlgebra (matMul)
open RationalMeasuredLattice (gram)
open RationalPrimeValuation (nonzero value)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open SpreadRamifiedIndex (RegularWitness)

variable {D : PRAModel} {t : D.V} (q : Request) (w : RegularWitness) (r v e M Y y p : PTm 1)

def frameMetric :=
  let a := markedProjection q w
  let u := a.span
  gram (matMul (frameResponse q w) (ambientInclusion q w) u.cols u.rows a.columns)
    u.cols a.columns

def frameAllowance :=
  let a := markedProjection q w
  let H := gram (ambientInclusion q w) a.span.rows a.columns
  value p (determinant H a.columns) + ZT.ofNat two * value p (determinant Y (e*v)) + value p y

def framePrime (Ω : Set (Fm PTm 1)) : Prop :=
  let a := markedProjection q w
  let u := a.span
  let W := u.table
  let goal := requiredOrder q r v e M p
  let base := frameAllowance q w v e Y y p
  ∃ j c, le (clearCost p (scaleMat (pInvPow p j) W u.rows u.cols) u.rows u.cols) c ∈ Ω ∧
    zle (goal + ZT.ofNat (two*c)) (base + ZT.ofNat (two*a.columns*j)) ∈ Ω

theorem split_of_frame_prime
    (guard : q.supplyGuard q.tailOrder ∈ theory D t)
    (dim : ((markedProjection q w).columns ≐ e*v) ∈ theory D t)
    (hy : nonzero (determinant Y (e*v)) ∈ theory D t)
    (hp : prime p ∈ theory D t)
    (test : framePrime q w r v e M Y y p (theory D t)) :
    let m := e*v
    let g := determinant (gramMatrix (frameMetric q w) Y m) m
    localSplit q r v e M p g y ∈ theory D t := by
  intro m g
  obtain ⟨j,c,pay,bound⟩ := test
  ipra_derive [guard,dim,hy,hp,pay,bound]
  have a := response_action q w (frameResponse q w) guard (frame_response q w guard)
  have nz := frame_nonzero q w guard
  have low := frame_order_of_cost j hp a.andE₁ a.andE₂.andE₂ nz pay
  exact volume_bound (target := requiredOrder q r v e M p) (y := y) hp a.andE₁
    a.andE₂.andE₂ nz dim hy low bound

#print axioms split_of_frame_prime

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
