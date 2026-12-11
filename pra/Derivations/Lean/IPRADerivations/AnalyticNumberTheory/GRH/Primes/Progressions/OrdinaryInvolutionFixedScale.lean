import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryInvolutionCompactEndpoint
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourCompactCount

/-! Fix the contour scale from the chart and the selected report.
The choice is now independent of the lengths and denominators
of all three returned root lists. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 2600

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionFixedScale

open_ipra
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open OrdinaryInvolutionCompactEndpoint (rh_of_selected_and_compact_count)
open OrdinaryInvolutionContourEndpoint (lengthFloor)
open OrdinaryInvolutionLogEulerRows (modulus)
open OrdinaryInvolutionTowerContour (Chart chart)
open RHContourCompact (size)
open RHContourCompactCount (bound all_roots)
open RHContourTowerContext (context)
open RHContourTubeContinuation (degree estimates)
open RHEndpointUnit (cutoff unitContext)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def window (c : Chart n) (K κ Pw : PTm n) :=
  OrdinaryInvolutionCompactEndpoint.window c (bound modulus c.J) K κ Pw

theorem compact_count (c : Chart n)
    (hL : Γ ⊢[PRAAx] le (num 8) c.L) (late : Γ ⊢[PRAAx] le c.r.split c.k) :
    Γ ⊢[PRAAx] le (size c.J c.Ru) (bound modulus c.J) := by
  have hk : Γ ⊢[PRAAx] le (num 550) c.k :=
    le_trans (le_trans (le_add_left _ c.r.ks) (le_add_right _ _)) late
  exact all_roots modulus c.J c.k c.L (by ipra_le! using [modulus]) hk hL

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
  table : let c := chart cutoff y L k
    context unitContext cutoff y L ⊢[PRAAx] length Pw ≐ succ (degree (window c K κ Pw) B)
  analytic : let c := chart cutoff y L k
    context unitContext cutoff y L ⊢[PRAAx] estimates (window c K κ Pw) B

def Inputs.toCompact {y : PTm 1} (a : Inputs y) : OrdinaryInvolutionCompactEndpoint.Inputs y := by
  let c := chart cutoff y a.L a.k
  have h8 : unitContext ⊢[PRAAx] le (num 8) a.L :=
    le_trans (le_trans (le_add_left _ _) (le_add_right _ _)) a.lengthPaid
  have hL : context unitContext cutoff y a.L ⊢[PRAAx] le (num 8) c.L :=
    (HighStageRootsCut.shifted_length a.L h8).wk.wk.wk.wk.wk.wk.wk
  exact ⟨a.L,a.k,bound modulus c.J,a.K,a.κ,a.B,a.Pw,a.lengthPaid,a.late,a.selected,
    compact_count c hL a.late,a.table,a.analytic⟩

theorem rh_of_selected_and_estimates (a : Inputs cutoff) (b : Inputs (two*cutoff)) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.RH :=
  rh_of_selected_and_compact_count a.toCompact b.toCompact

#print axioms compact_count
#print axioms rh_of_selected_and_estimates

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionFixedScale
