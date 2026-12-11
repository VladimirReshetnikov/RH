import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryInvolutionSweepEndpoint
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourSweepOrder

/-! Ordinary RH from a local approximation at the computed degree.
The cap B is chosen before the degree and the window coefficients. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 2600

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionOrderEndpoint

open_ipra
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open OrdinaryInvolutionContourEndpoint (lengthFloor)
open OrdinaryInvolutionTowerContour (Chart chart)
open OrdinaryInvolutionWindowEndpoint (window)
open OrdinaryInvolutionSweepEndpoint (rh_of_selected_and_sweeps)
open RHContourContinuation (P F T first)
open RHContourControl (caps)
open RHContourSeed (seed)
open RHContourSweepOrder (order pays)
open RHContourThreeSides (base)
open RHContourTowerContext (context)
open RHEndpointUnit (cutoff unitContext)

variable {n : ℕ}

def degree (c : Chart n) (K κ B : PTm n) :=
  let w := window c K κ zero zero
  order w.Ru w.Rt (F w) w.Bc (RHContourContinuation.L w) B (T w) w.D

def estimates (c : Chart n) (K κ B Pw : PTm n) :=
  let w := window c K κ Pw (degree c K κ B)
  caps w.J w.S w.X w.U (P w) (F w) B ⋏
  seed (P w) w.K w.rb w.κ w.f w.r0 w.Ru w.Rt (base w.J) (F w) (first w B)

theorem complete {Γ : List (Fm PTm n)} (c : Chart n) (K κ B Pw : PTm n)
    (h : Γ ⊢[PRAAx] estimates c K κ B Pw) :
    Γ ⊢[PRAAx] RHContourContinuation.estimates (window c K κ Pw (degree c K κ B)) B :=
  let w := window c K κ zero zero
  .andI h.andE₁ (.andI (pays w.Ru w.Rt (F w) w.Bc (RHContourContinuation.L w) B (T w) w.D) h.andE₂)

structure Inputs (y : PTm 1) where
  L : PTm 1
  k : PTm 2
  K : PTm 2
  κ : PTm 2
  B : PTm 2
  Pw : PTm 2
  lengthPaid : unitContext ⊢[PRAAx] le (lengthFloor cutoff y) L
  late : context unitContext cutoff y L ⊢[PRAAx] le (chart cutoff y L k).r.split k
  selected : context unitContext cutoff y L ⊢[PRAAx] (chart cutoff y L k).r.selected
  table : context unitContext cutoff y L ⊢[PRAAx] length Pw ≐ succ (degree (chart cutoff y L k) K κ B)
  analytic : context unitContext cutoff y L ⊢[PRAAx] estimates (chart cutoff y L k) K κ B Pw

def Inputs.toSweep {y : PTm 1} (a : Inputs y) : OrdinaryInvolutionSweepEndpoint.Inputs y :=
  let c := chart cutoff y a.L a.k
  ⟨a.L,a.k,a.K,a.κ,a.Pw,degree c a.K a.κ a.B,a.B,a.lengthPaid,a.late,a.selected,a.table,
    complete c a.K a.κ a.B a.Pw a.analytic⟩

theorem rh_of_selected_and_estimates (a : Inputs cutoff) (b : Inputs (two*cutoff)) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.RH :=
  rh_of_selected_and_sweeps a.toSweep b.toSweep

#print axioms complete
#print axioms rh_of_selected_and_estimates

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionOrderEndpoint
