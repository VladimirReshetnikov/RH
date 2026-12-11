import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryInvolutionWindowEndpoint
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourContinuation

/-! Ordinary RH from the selected prime and estimates on a single
starting disk and along the contour. All clocks and meshes are
computed internally. The window degree has one explicit lower bound. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 2500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionSweepEndpoint

open_ipra
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open OrdinaryInvolutionContourEndpoint (lengthFloor)
open OrdinaryInvolutionTowerContour (Chart chart chart_length at_high_stage_selected)
open OrdinaryInvolutionWindowEndpoint (window window_geometry WeightedInputs
  rh_of_selected_and_weighted_nodes)
open RHContourChartPoles (exterior)
open RHContourContinuation (estimates uniform_of_estimates)
open RHContourTowerContext (context)
open RHEndpointUnit (cutoff unitContext)
open RHRootGuardEndpoint (cutoff_le_double)

structure Inputs (y : PTm 1) where
  L : PTm 1
  k : PTm 2
  K : PTm 2
  κ : PTm 2
  Pw : PTm 2
  d : PTm 2
  B : PTm 2
  lengthPaid : unitContext ⊢[PRAAx] le (lengthFloor cutoff y) L
  late : context unitContext cutoff y L ⊢[PRAAx] le (chart cutoff y L k).r.split k
  selected : context unitContext cutoff y L ⊢[PRAAx] (chart cutoff y L k).r.selected
  table : context unitContext cutoff y L ⊢[PRAAx] length Pw ≐ succ d
  analytic : context unitContext cutoff y L ⊢[PRAAx]
    estimates (window (chart cutoff y L k) K κ Pw d) B

def Inputs.toWeightedInputs {y : PTm 1} (a : Inputs y)
    (hy : unitContext ⊢[PRAAx] le (num 100) y) : WeightedInputs y := by
  refine ⟨a.L,a.k,a.K,a.κ,a.Pw,a.d,a.lengthPaid,a.late,a.selected,a.table,?_⟩
  let c := chart cutoff y a.L a.k
  have hn : unitContext ⊢[PRAAx] le (num 100) cutoff := le_add_left (num 100) (var 0)
  have facts := at_high_stage_selected cutoff y a.L a.k hn hy a.lengthPaid a.late a.selected
  unfold Chart.facts at facts
  ipra_rcases facts as ⟨_,_,_,_,_,_,_,_,offU,offT,_⟩
  ipra_rcases window_geometry c (chart_length _ _ _ _ hn) as ⟨hS,_,ltX,low,high,hE,strict,_,_⟩
  have hX : context unitContext cutoff y a.L ⊢[PRAAx] le c.X (two*c.S) := by ipra_le! with [ltX]
  exact uniform_of_estimates (window c a.K a.κ a.Pw a.d) a.B hS
      hX (le_trans hS low) high offU offT
      (exterior _ _ _ _ _ _ hE strict) a.analytic

theorem rh_of_selected_and_sweeps (a : Inputs cutoff) (b : Inputs (two*cutoff)) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.RH :=
  let hn : unitContext ⊢[PRAAx] le (num 100) cutoff := le_add_left (num 100) (var 0)
  rh_of_selected_and_weighted_nodes (a.toWeightedInputs hn)
    (b.toWeightedInputs (le_trans hn cutoff_le_double))

#print axioms Inputs.toWeightedInputs
#print axioms rh_of_selected_and_sweeps

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionSweepEndpoint
