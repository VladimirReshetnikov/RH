import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourInitialTails
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourRealLength
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ScheduleGuardsHorizon

/-! The initial real window is long enough to compare the prime
transform. Its exponent carries a factor of twice the scale of the
real path, which absorbs the rounded denominator and both tails. -/

set_option autoImplicit false
set_option maxHeartbeats 640000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourInitialLevel

open_ipra
open LeanProofs.IPRA.Analysis
open ActualScheduleAssembly (initialDemand)
open ActualScheduleFamily (baseDoublings)
open BlockCoverFloor (scheduleFloor)
open ChartRecentringGuard (constantCap)
open GaussianRootSchedule (binaryLength)
open GeneratedExponentTables (count)
open PrimeRemainderDyadicLaplaceQuadrature (Grid)
open RHContourInitialTails (accuracy threshold)
open RHContourRealBound (path)
open RHContourRealClocks (extra)
open RHContourRealLength (level)
open RHContourRealPath (scale)
open ScheduleGuardsHorizon (final_le_horizon)
open SignedGammaWindowSelection.Grid (scalarAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def floor (q A : PTm n) := binaryLength A+binaryLength (succ (count q))+num 41

ipra_subst floor

private theorem doublings (g : Grid) (H x W C E D : PTm n)
    (route : Γ ⊢[PRAAx] path g x W C E D)
    (hw : Γ ⊢[PRAAx] le two W) (room : Γ ⊢[PRAAx] le (num 128) (E*D)) :
    Γ ⊢[PRAAx] le (num 4*num 128*H) (baseDoublings g H x) := by
  unfold path at route
  ipra_rcases route as ⟨_,_,_,_,_,_,oneStep,step⟩
  unfold baseDoublings
  ipra_rw [oneStep,step,pred_succ]
  have bound : Γ ⊢[PRAAx] le (num 4*num 128*H) (two*H*scale W E D) := by
    ipra_le! with [mul_le_mul_left (two*H) (Common.mul_le_mul hw room)] using [scale]
  have h : Γ ⊢[PRAAx] lt (two*H*scale W E D) (one*succ (quo (two*H*scale W E D) one)) :=
    Division.lt_mul_succ_quo (.eqRefl _)
  ipra_le! with [bound,h]

private theorem budget (q k l p P m A : PTm n)
    (hp : Γ ⊢[PRAAx] le P p) (hk : Γ ⊢[PRAAx] le (num 4*num 128*p) k)
    (hl : Γ ⊢[PRAAx] le l P) (hf : Γ ⊢[PRAAx] le (floor q A) (num 4*p))
    (hm : Γ ⊢[PRAAx] le m (num 12*p)) :
    Γ ⊢[PRAAx] le l k ⋏ le (threshold q (accuracy m A)) k ⋏ le (succ (succ m+succ m)) k := by
  have positive : Γ ⊢[PRAAx] le (num 41) (num 4*p) := le_trans (le_add_left _ _) hf
  refine .andI (le_trans hl (le_trans hp (le_trans (by ipra_le!) hk))) (.andI ?_ ?_)
  · refine le_trans ?_ hk
    ipra_le! with [hm,hf] using [floor,accuracy,threshold]
  · exact le_trans (by ipra_le! with [hm,positive]) hk

theorem paid (g : Grid) (c : PTm 1) (q T P x W C E D l m A : PTm n)
    (route : Γ ⊢[PRAAx] path g x W C E D)
    (hw : Γ ⊢[PRAAx] le two W) (room : Γ ⊢[PRAAx] le (num 128) (E*D))
    (hl : Γ ⊢[PRAAx] le l P) (hf : Γ ⊢[PRAAx] le (floor q A) (num 4*initialDemand (constantCap c) (extra g c) T P x))
    (hm : Γ ⊢[PRAAx] le m (num 12*initialDemand (constantCap c) (extra g c) T P x)) :
    let k := level g c T P x
    Γ ⊢[PRAAx] le l k ⋏ le (threshold q (accuracy m A)) k ⋏ le (succ (succ m+succ m)) k := by
  let H := scheduleFloor (constantCap c) (extra g c) T P zero x
  let p := initialDemand (constantCap c) (extra g c) T P x
  have hp : Γ ⊢[PRAAx] le p H := le_add_left _ _
  exact budget q _ l p P m A (final_le_horizon _ _ _ _ _ _)
    (le_trans (mul_le_mul_left _ hp) (doublings g H x W C E D route hw room)) hl hf hm

#print axioms paid

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourInitialLevel
