import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryPrincipalEstimates
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalDeterminantLocalFactors

/-! A model may choose its norm and numerical parameters after seeing the query. At a prime it is enough to establish one instance of the principal valuation inequality, possibly using a different decomposition there. -/

set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open RHEndpointUnit (cutoff)
open TerminalContext (Uses close)
open TerminalModelGuard (theory maximal)
open TerminalModelNumerals (Generated)
open Primes (prime)
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open TerminalDeterminantProduct (clearing principalAt principalNet principal_iff absolute_cap)
open TerminalGainCofinalSource (data)
open TerminalJoinNearBound (rankFraction)
open TerminalSourceCredit (count)
open RationalPrimeValuation (nonzero)
open RationalSupMetric (numeratorOf denominatorOf)
open GaussianRationalMetric (bounded)
open RationalGaussianEmbedding (embed)
open TerminalRateCeiling (under)
open TerminalRateClearing (denominator exact_scale)

variable {Γ : List (Fm PTm 1)}

def localNorms (y : PTm 1) : Prop :=
  let a := (ordinary y).actual cutoff y
  let t := a.tailOrder
  let s := a.movingInputs
  let T := movingOrder t
  ∀ (M : PRAModel) (x : M.V), Generated M x → dominates M x →
    M.tm.Holds (a.cofinalGuard t) ![x] →
    ∃ (B : PTm 1) (R : ZB) (Q A h r v : PTm 1) (arch : ZT 1),
      let z := principalData a t B
      let extra := succ (denominatorOf Q)
      let Ω := theory M x
      le one B ∈ Ω ∧ le one (clearing z A*h*r) ∈ Ω ∧
      nonzero Q ∈ Ω ∧ rankFraction s cutoffCoordinate T r v ∈ Ω ∧
      (∀ p : PTm 1, lt p (count z+extra) ∈ Ω → prime p ∈ Ω →
        principalAt z R A h r p Q (var 0) ∈ Ω) ∧
      under (zabs (numeratorOf Q)) (denominatorOf Q) (denominator s cutoffCoordinate T B)
        (ZT.ofNat h*arch) ∈ Ω ∧
      principalNet s T B (fieldDiscriminant s) A h r R extra v arch ∈ Ω

theorem principal_of_local_norms (y : PTm 1) (h : localNorms y) : principalNorms y := by
  intro M x gen dom guard
  let a := (ordinary y).actual cutoff y
  obtain ⟨B,R,Q,A,d,r,v,arch,pos,rep,nz,fit,rows,rate,net⟩ := h M x gen dom guard
  let z := principalData a a.tailOrder B
  have loc := (principal_iff gen z R A d r Q (count z+succ (denominatorOf Q))).mpr rows
  have cap := close (maximal M x) (by simp [Uses] : Uses (theory M x) []) (absolute_cap Q)
  refine ⟨B,R,Q,A,d,r,v,zabs (numeratorOf Q),denominatorOf Q,arch,pos,rep,?_⟩
  exact ⟨nz,fit,loc,cap,rate,net⟩

theorem rh_of_local_norms_at_cutoff (h : localNorms cutoff) : RHDerivable :=
  rh_of_principal_norms_at_cutoff (principal_of_local_norms _ h)

theorem rh_of_local_norms (first : localNorms cutoff) (_second : localNorms (two*cutoff)) :
    RHDerivable := rh_of_local_norms_at_cutoff first

#print axioms principal_of_local_norms
#print axioms rh_of_local_norms_at_cutoff
#print axioms rh_of_local_norms

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
