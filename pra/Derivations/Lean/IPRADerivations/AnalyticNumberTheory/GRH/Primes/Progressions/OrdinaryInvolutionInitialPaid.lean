import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryInvolutionInitialGrid
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryInvolutionRealSchedule
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourInitialPaid
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourInitialLevel

/-! Read the signed initial window and the rounded determinant on
the actual real path. The real grid and the extended arithmetic
source have exactly the same panel denominator. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 4200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionQueryRule.Request

open_ipra
open LeanProofs.IPRA.Analysis
open ActualScheduleAssembly (initialDemand)
open ChartRecentringGuard (constantCap)
open DecayGridConcrete (scalarAt_var)
open GaussianRationalMetric (bounded)
open OrdinaryInvolutionLogEulerRows (modulus)
open PrimeRemainderDyadicLaplaceQuadrature (nodeDen)
open RHContourInitialCosts (mesh kernel)
open RHContourInitialPaid (guards)
open RHContourRealBound (path)
open RHContourRealHorizon (tall)
open RHContourRealLength (level)
open RHContourRowBound (size big)
open SignedGammaWindowSelection.Grid (scalarAt)

variable {Γ : List (Fm PTm 1)} (r : Request) (W D c P : PTm 1)

def initialLevel := level (r.realGrid W D c P) c (r.duration W D) P (var 0)
def initialDigits := initialDemand (constantCap c) (RHContourRealClocks.extra (r.realGrid W D c P) c)
  (r.duration W D) P (var 0)

theorem initialPath (hN : Γ ⊢[PRAAx] le (num 100) r.N)
    (hw : Γ ⊢[PRAAx] le two W) (hd : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] path (r.realGrid W D c P) (var 0) W r.w.C r.w.E D := by
  have bounds := r.rule.geometry r.N r.y hN
  exact RHContourRealProgram.route W r.w.E D c (r.duration W D) P (scalarAt r.grid.gridClock x)
    r.p r.w.C (le_trans Common.one_le_two hw) bounds.andE₁ hd bounds.andE₂.andE₂.andE₁

theorem initialGuardsOfBounds (L m A H : PTm 1)
    (hK : Γ ⊢[PRAAx] bounded r.K A one) (hκ : Γ ⊢[PRAAx] bounded r.κ H one)
    (route : Γ ⊢[PRAAx] path (r.realGrid W D c P) (var 0) W r.w.C r.w.E D)
    (hw : Γ ⊢[PRAAx] le two W) (room : Γ ⊢[PRAAx] le (num 128) (r.w.E*D)) :
    let g := r.realGrid W D c P
    let k := r.initialLevel W D c P
    (Γ ⊢[PRAAx] le (succ k) L) →
    (Γ ⊢[PRAAx] le (succ (m+m)) k) →
    (Γ ⊢[PRAAx] le (RHContourInitialTransfer.extra k L m) r.extra) →
    (Γ ⊢[PRAAx] le (mesh k m r.K r.κ) r.extra) →
    (Γ ⊢[PRAAx] le (kernel k m r.K r.κ) r.p) →
    (Γ ⊢[PRAAx] guards g (r.longGrid L) r.payload (var 0) x k L m r.p W r.w.C r.w.E D
      r.K r.κ r.w.f A H) := by
  intro g k lower large cost refineGrid observe
  ipra_rcases r.long_read (Γ := Γ) L as ⟨_,_,_,hv,hp⟩
  have src := r.initialSource k L m lower cost
  unfold guards
  ipra_split!
  · exact route
  · exact hw
  · exact room
  · unfold nodeDen
    rw [scalarAt_var]
    exact .eqRefl _
  · rw [scalarAt_var]
    exact .eqRefl _
  · rw [scalarAt_var]
    exact .eqRefl _
  · exact hK
  · exact hκ
  · exact FarRightLinks.natural_reciprocal_bound (GeneratedExponentTables.count modulus)
  · exact src
  · unfold tall
    rw [scalarAt_var]
    exact le_refl _
  · exact large
  · exact le_trans refineGrid hv
  · exact hp
  · exact observe
  · rw [scalarAt_var]
    exact .eqRefl _
  · rw [scalarAt_var,scalarAt_var]
    exact add_le_add₂ (le_add_right _ _) observe

theorem initialGuards (L m : PTm 1)
    (route : Γ ⊢[PRAAx] path (r.realGrid W D c P) (var 0) W r.w.C r.w.E D)
    (hw : Γ ⊢[PRAAx] le two W) (room : Γ ⊢[PRAAx] le (num 128) (r.w.E*D)) :
    let g := r.realGrid W D c P
    let k := r.initialLevel W D c P
    (Γ ⊢[PRAAx] le (succ k) L) →
    (Γ ⊢[PRAAx] le (succ (m+m)) k) →
    (Γ ⊢[PRAAx] le (RHContourInitialTransfer.extra k L m) r.extra) →
    (Γ ⊢[PRAAx] le (mesh k m r.K r.κ) r.extra) →
    (Γ ⊢[PRAAx] le (kernel k m r.K r.κ) r.p) →
    (Γ ⊢[PRAAx] guards g (r.longGrid L) r.payload (var 0) x k L m r.p W r.w.C r.w.E D
      r.K r.κ r.w.f (size r.K) (size r.κ)) := by
  exact r.initialGuardsOfBounds W D c P L m _ _ (big _) (big _) route hw room

#print axioms initialPath
#print axioms initialGuardsOfBounds
#print axioms initialGuards

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionQueryRule.Request
