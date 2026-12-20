import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullBlendAdjusted
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorLiftTarget

/-! A nonzero real source factor suffices for the retained congruence on the computed grid. -/

set_option autoImplicit false
set_option maxHeartbeats 2900000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.Blend

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory of_derivation)
open Primes (prime)
open MinorAxis (factors)
open RationalPrimeValuation (nonzero)
open MinorLift (transform adjust adjust_mul target_expansion)

variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)

def side := succ (MinorLift.horizon a)
def size := pw (side a) a.Q
def nodes := grid (side a) a.Q
def mass (T : PTm 1) := fstT (factors T a.records a.Q)
def coefficients (T P b l c : PTm 1) :=
  adjusted (transform a (succ P) b l) a.degree a.Q (adjust c (mass a T))

theorem grid_accuracy (T P b l c : PTm 1)
    (hp : prime a.p ∈ theory M x) (hl : lt l a.degree ∈ theory M x)
    (nz : nonzero (mass a T) ∈ theory M x) :
    liveTest a T (size a) P b l c (nodes a) (coefficients a T P b l c) (theory M x) := by
  intro v _hv fit
  have norm := of_derivation (ipra_uses [nz]) (adjust_mul c (mass a T) Prf.hyp0)
  have e := adjusted_sum a T (transform a (succ P) b l) (side a)
    (adjust c (mass a T)) c v norm fit
  refine of_derivation (ipra_uses [e, hp, hl]) ?_
  exact agree_congr (.eqRefl _) Prf.hyp0.eqSymm (scale_agreement _ _ _ _ c Prf.hyp1
    (target_expansion a P b l v Prf.hyp1 Prf.hyp2))

#print axioms grid_accuracy

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.Blend
