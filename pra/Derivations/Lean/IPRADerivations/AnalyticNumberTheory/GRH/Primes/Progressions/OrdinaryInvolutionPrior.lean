import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryInvolutionRealChoice

/-! Fix the complex approximation before taking a real projection of
the anchor. Changing the centre and the two observation clocks leaves
the split stage, vertex mesh, cutoff exponent and accuracy unchanged. -/

set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 3400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionQueryRule.Request

open_ipra
open OrdinaryInvolutionFixedScale (window)
open OrdinaryInvolutionSchedule (Plan)
open OrdinaryInvolutionTowerContour (Chart)
open RHContourShiftContinuation (degree seedPrecision first last sized)
open RHContourWindow (Window)

variable (r : Request) (κ e p : PTm 1)

def retime : Request := { r with κ := κ, extra := e, p := p }

private theorem update_window (a : Chart 1) (K u v : PTm 1) :
    window a K v zero = { window a K u zero with κ := v } := rfl

private theorem update_stage (a : Plan 1) (v : PTm 1) :
    ({a with κ := v} : Plan 1).k = a.k := by
  simp only [Plan.k,Plan.reserve,Plan.frame,Plan.J,Plan.width,window,
    OrdinaryInvolutionCompactEndpoint.window,OrdinaryInvolutionTubeEndpoint.model,
    RHContourTubeContradiction.window,Window.Bc,Window.rb,Window.r0,Window.D,Window.Mw,Window.R,
    RHContourTubeContinuation.T]

theorem retime_plan : (r.retime κ e p).plan = { r.plan with κ := κ } := by
  simp only [plan,initial,frame,d,retime]

theorem retime_window : (r.retime κ e p).w = { r.w with κ := κ } := by
  have chart (a : Plan 1) (v : PTm 1) :
      ({a with κ := v} : Plan 1).chart = a.chart := by
    simp only [Plan.chart,Plan.J,Plan.width,Plan.L,update_stage]
  simp only [w,retime_plan,Plan.model,chart]
  exact update_window _ _ _ _

private theorem same_seed (a : Window 1) (B v : PTm 1) :
    seedPrecision {a with κ := v} B = seedPrecision a B := by
  simp only [seedPrecision,degree,first,last,sized,RHContourContinuation.N,
    RHContourTubeContinuation.T,Window.Bc,Window.rb,Window.r0,Window.D,Window.Mw,Window.R]

theorem retime_mesh :
    let s := r.retime κ e p
    s.b = r.b ∧ s.m = r.m := by
  simp only [b,m,retime_window,RHContourQueryMesh.mesh,same_seed,retime_plan,
    Window.Bc,Window.rb,Window.r0]
  exact ⟨trivial,rfl⟩

theorem retime_length : (r.retime κ e p).l = r.l := by
  rw [l,l,(r.retime_mesh κ e p).1,(r.retime_mesh κ e p).2]

theorem retime_accuracy : (r.retime κ e p).accuracy = r.accuracy := by
  simp only [accuracy,retime_length,retime_plan,retime_window,RHContourShortReady.digits,same_seed]
  rfl

#print axioms retime_window
#print axioms retime_length
#print axioms retime_accuracy

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionQueryRule.Request
