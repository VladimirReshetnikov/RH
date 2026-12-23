import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.MonicTraceSamples
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCofinalTrace

/-! # Choosing rational coefficients for the lifted Fourier frame

Use the ordinary samples of the cleared trace. They only have to
model the local coefficient to the precision used by the projection.
The final determinant comparison is a separate assertion. -/

set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 17000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainCofinalSource.LiftRoute

open_ipra
open LeanProofs.IPRA.Analysis.RationalPrimeDivisibility (traceSamples trace_samples_at)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open Primes (prime)
open TerminalNullFrame (FamilyNetwork)
open TerminalNullFrame.MinorSubst (volume)
open TerminalNullFrame.LiftSubst.Theta

variable {M : PRAModel} {x : M.V}

def frameSamples (a : FamilyNetwork 1) (b d D c u H k Cr r h B : PTm 1) : PTm 2 :=
  let F := D*c
  let N := succ (succ F)
  let U := towerScalarUnit a d F u
  let V := towerScalarUnit a d F (ModularArithmetic.primePowerInverse a.p (d+d) u)
  let f := fieldSequence a.p c N
  let R := towerRelation a d F N f D U
  let X := towerParameter a d F N f D c zero U
  let q := pw a.p (d+d)
  traceSamples a.p d D q F R zero B (degreeFactor q F R zero X V D d)
    (volume a.Q b a.m) (frameProduct a b d D c u H k Cr r h)

theorem projected_samples (s : CurveBranch) (a : FamilyNetwork 1)
    (b d c u H k Cr r h B : PTm 1)
    (hp : prime a.p ∈ theory M x) (odd : (rem a.p two ≐ one) ∈ theory M x)
    (hd : le one d ∈ theory M x) (hc : le one c ∈ theory M x) :
    let D := s.denominator a.p
    projectedWords (theory M x) a b d D c u H k Cr r h
      (frameSamples a b d D c u H k Cr r h B) := by
  intro D
  refine projected_of_trace s a b d c u H k Cr r h B _ hp odd hd hc ?_
  intro j _
  ipra_derive [hp]
  have hD := (s.scale_laws a.p hp).andE₂.andE₁
  exact trace_samples_at a.p d D _ _ _ zero B _ (volume a.Q b a.m)
    (frameProduct a b d D c u H k Cr r h) j hp hD

#print axioms projected_samples

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainCofinalSource.LiftRoute
