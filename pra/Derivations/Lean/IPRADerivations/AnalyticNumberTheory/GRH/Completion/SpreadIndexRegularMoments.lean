import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalKernelMoments
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexRegularProjection

/-! # Computing both projection matrices from coefficient families

Use the same coefficients for the regular matrices, the action on
the selected space and the model tests. The reference rows do not
depend on which regular matrix was originally supplied. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 15000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex.RegularProjection

open_ipra
open LeanProofs.IPRA.Analysis
open NearRowsCofinal (cutoffCoordinate)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open RationalProjectedEnergy.Regular (Span)
open RationalSymmetricFactorization (symmetric positivePivots)
open TerminalJoinNearBound (base)

variable {Γ : List (Fm PTm 1)} (a : RegularProjection) (S : Inputs) (t : PTm 1)

def fromKernels : RegularProjection :=
  let e := a.span
  { a with
    first := a.first.withKernel e.N e.args
    second := a.second.withKernel e.N e.args
    E := a.first.goodProjection Span.actions e.target e.N e.actionCode
    F := a.second.goodProjection Span.actions e.target e.N e.actionCode }

def coefficients :=
  let e := a.span
  let b := base S cutoffCoordinate t
  a.first.coefficientTests e.N e.args b ⋏ a.second.coefficientTests e.N e.args b

def models :=
  let e := a.span
  let b := base S cutoffCoordinate t
  symmetric a.H a.width ⋏ positivePivots a.H a.width ⋏
    a.first.modelTests Span.actions e.metric a.H a.normalized e.target a.width b e.N e.args e.actionCode ⋏
    a.second.modelTests Span.actions e.metric a.H a.normalized e.target a.width b e.N e.args e.actionCode ⋏
    a.first.reference Span.actions e.metric a.H a.normalized e.target a.width e.actionCode

theorem moments_of_coefficients
    (hq : Γ ⊢[PRAAx] le two a.span.q) (hp : Γ ⊢[PRAAx] le two a.span.p)
    (c : Γ ⊢[PRAAx] a.coefficients S t) (h : Γ ⊢[PRAAx] a.models S t) :
    Γ ⊢[PRAAx] a.fromKernels.moments S t := by
  ipra_rcases a.span.laws hq hp as ⟨_,gs,_,iso,act⟩
  dsimp only [models] at h
  ipra_rcases h as ⟨hs,hpiv,m₁,m₂,ref⟩
  have first := a.first.kernel_estimates hq hp hs hpiv iso act c.andE₁ m₁
  have second := a.second.kernel_estimates hq hp hs hpiv iso act c.andE₂ m₂
  have near := RationalProjectedEnergy.ProjectionData.near_of_model gs hs hpiv m₁ ref
  exact .andI hs (.andI hpiv (.andI first.andE₁ (.andI second.andE₁
    (.andI first.andE₂ (.andI second.andE₂ near)))))

#print axioms moments_of_coefficients

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex.RegularProjection
