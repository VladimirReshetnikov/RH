import IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalDeterminantGramMatrix
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryValuationNorms
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalDeterminantValuationNet

/-! Use one rational Gram determinant for the finite and archimedean estimates.
The metric and basis are chosen before any of the primewise stack witnesses. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7600

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open RHEndpointUnit (cutoff)
open TerminalContext (Uses close)
open TerminalModelGuard (theory maximal)
open TerminalModelNumerals (Generated)
open TerminalRateAccount (prepend)
open TerminalDeterminantProduct (clearing valuationClearing stackEstimates principal_net_of_stacks)
open TerminalJoinNearBound (rankFraction)
open RationalPrimeValuation (nonzero)
open RationalSupMetric (numeratorOf denominatorOf)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalDeterminantGramMatrix (gramMatrix gram_matrix_value)
open TerminalRateCeiling (under)
open TerminalRateClearing (denominator)

def gramNorms (y : PTm 1) : Prop :=
  let a := (ordinary y).actual cutoff y
  let t := a.tailOrder
  let s := a.movingInputs
  let T := movingOrder t
  ∀ (M : PRAModel) (x : M.V), Generated M x → dominates M x →
    M.tm.Holds (a.cofinalGuard t) ![x] →
    ∃ (B H Y h r v : PTm 1) (arch : ZT 1),
      let m := h*v
      let Q := determinant (gramMatrix H Y m) m
      let z := principalData a t B
      let A := valuationClearing z h
      let Ω := theory M x
      le one B ∈ Ω ∧ le one (clearing z A*h*r) ∈ Ω ∧
      nonzero (determinant H m) ∈ Ω ∧ nonzero (determinant Y m) ∈ Ω ∧
      rankFraction s cutoffCoordinate T r v ∈ Ω ∧
      under (zabs (numeratorOf Q)) (denominatorOf Q) (denominator s cutoffCoordinate T B)
        (ZT.ofNat h*arch) ∈ Ω ∧
      stackEstimates s T B (fieldDiscriminant s) Q h r v arch Ω

theorem valuation_of_gram_norms (y : PTm 1) (bound : gramNorms y) : valuationNorms y := by
  intro M x gen dom guard
  obtain ⟨B,H,Y,h,r,v,arch,pos,rep,hH,hY,fit,rate,prices⟩ := bound M x gen dom guard
  let a := (ordinary y).actual cutoff y
  let s := a.movingInputs
  let T := movingOrder a.tailOrder
  let m := h*v
  let Q := determinant (gramMatrix H Y m) m
  have use := prepend hH (prepend hY (by simp [Uses] : Uses (theory M x) []))
  have nz : nonzero Q ∈ theory M x := close (maximal M x) use
    (gram_matrix_value two H Y m PhiLower.prime_two Prf.hyp0 Prf.hyp1).andE₁
  exact ⟨B,Q,h,r,v,arch,pos,rep,nz,fit,rate,
    principal_net_of_stacks s T B (fieldDiscriminant s) Q h r v arch gen prices⟩

theorem local_of_gram_norms (y : PTm 1) (bound : gramNorms y) : localNorms y :=
  local_of_valuation_norms y (valuation_of_gram_norms y bound)

theorem rh_of_gram_norms_at_cutoff (h : gramNorms cutoff) : RHDerivable :=
  rh_of_valuation_norms_at_cutoff (valuation_of_gram_norms _ h)

theorem rh_of_gram_norms (first : gramNorms cutoff) (_second : gramNorms (two*cutoff)) :
    RHDerivable := rh_of_gram_norms_at_cutoff first

#print axioms valuation_of_gram_norms
#print axioms local_of_gram_norms
#print axioms rh_of_gram_norms_at_cutoff
#print axioms rh_of_gram_norms

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
