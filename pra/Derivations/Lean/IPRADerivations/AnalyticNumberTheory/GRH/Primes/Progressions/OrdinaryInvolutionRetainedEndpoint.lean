import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryInvolutionRetainedReport
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryInvolutionWindowEndpoint

/-! Two-cutoff ordinary RH reduction with the high-stage schedule
supplied here. The remaining estimates concern nonprincipal interior
rows and the weighted finite-window approximation at the contour. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 1800

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionRetainedEndpoint

open_ipra
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open OrdinaryInvolutionContourEndpoint (lengthFloor)
open OrdinaryInvolutionRetainedReport (estimates selected_at_high_stage)
open OrdinaryInvolutionTowerContour (chart)
open OrdinaryInvolutionWindowEndpoint (WeightedInputs window weighted rh_of_selected_and_weighted_nodes)
open RHContourTowerContext (context)
open RHEndpointUnit (cutoff unitContext)

/-- Fix the length and root-splitting stage before choosing the
window. The selected prime does not use the split stage. -/
structure Schedule where
  y : PTm 1
  extraLength : PTm 1
  extraSplit : PTm 2

namespace Schedule

variable (a : Schedule)

def L := lengthFloor cutoff a.y+a.extraLength
def k := (chart cutoff a.y a.L zero).r.split+a.extraSplit
def c := chart cutoff a.y a.L a.k
def Γ := context unitContext cutoff a.y a.L

theorem selected (s z : PTm 2) (rows : a.Γ ⊢[PRAAx] estimates a.c s z) :
    a.Γ ⊢[PRAAx] a.c.r.selected :=
  selected_at_high_stage cutoff a.y a.L a.k s z (le_add_left _ _) rows

end Schedule

structure Inputs (y : PTm 1) where
  extraLength : PTm 1
  extraSplit : PTm 2
  s : PTm 2
  z : PTm 2
  K : PTm 2
  κ : PTm 2
  Pw : PTm 2
  d : PTm 2
  rows : let a : Schedule := ⟨y, extraLength, extraSplit⟩
         a.Γ ⊢[PRAAx] estimates a.c s z
  table : let a : Schedule := ⟨y, extraLength, extraSplit⟩
          a.Γ ⊢[PRAAx] length Pw ≐ succ d
  approx : let a : Schedule := ⟨y, extraLength, extraSplit⟩
           a.Γ ⊢[PRAAx] weighted (window a.c K κ Pw d)

def Inputs.toWeighted {y : PTm 1} (u : Inputs y) : WeightedInputs y :=
  let a : Schedule := ⟨y, u.extraLength, u.extraSplit⟩
  ⟨a.L, a.k, u.K, u.κ, u.Pw, u.d, le_add_right _ _, le_add_right _ _,
    a.selected u.s u.z u.rows, u.table, u.approx⟩

theorem rh_of_retained_and_weighted_nodes
    (a : Inputs cutoff) (b : Inputs (two*cutoff)) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.RH :=
  rh_of_selected_and_weighted_nodes a.toWeighted b.toWeighted

#print axioms Schedule.selected
#print axioms rh_of_retained_and_weighted_nodes

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionRetainedEndpoint
