import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryInvolutionMovingSource
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.NearRowsMeshInterval

/-! Discharge the cofinal guard throughout a dyadic interval with a
single comparison at the lower endpoint. A scalar estimate proved
under the guard can then be specialized to the same interval. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4800

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open_ipra
open LeanProofs.IPRA.Analysis
open DecayGridConcrete (scalarAt_var)
open GaussianCoefficientNameBounds (unit subst_unit)
open NearRowsMeshTransfer (interval)
open OrdinaryInvolutionLogEulerRows (modulus)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open PrimeRemainderCenterName (source)
open RHContourTailGrid (x)
open ScalarElevenCofinal (scalarAtCutoff11)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)

variable {Γ : List (Fm PTm 1)}

namespace OrdinaryInvolutionQueryRule.Request

theorem interval_guards (r : Request) (t j L : PTm 1)
    (hN : Γ ⊢[PRAAx] le (num 100) r.N)
    (floor : Γ ⊢[PRAAx] le (r.cofinalFloor t) (unit j)) :
    Γ ⊢[PRAAx] interval (r.cofinalGuard t) j L x := by
  have actual : Γ ⊢[PRAAx] source (scalarAt modulus (var 0)) (scalarAt r.d (var 0)) := by
    simpa only [scalarAt_var] using r.selected hN
  have room : Γ ⊢[PRAAx] le (scalarAt (r.cofinalFloor t) (var 0)) (unit j) := by
    rwa [scalarAt_var]
  ipra_enter [lo,_hi] with [actual,room] using [BlockNodesLift.subst_source,subst_scalarAt,subst_unit]
  simp only [Request.x,RHContourQuery.base,RHContourQuery.atPoint,subst_pairT,Syn.subst_var,PTm.subst_zero]
  exact r.cofinal_guard_query t (var 0) (var 1) zero zero actual (le_trans room lo)

end OrdinaryInvolutionQueryRule.Request

theorem NearRowsMeshTransfer.from_guard (G P : Fm PTm 1) (j L y : PTm 1)
    (guards : Γ ⊢[PRAAx] interval G j L y) (row : [G] ⊢[PRAAx] P) :
    Γ ⊢[PRAAx] interval P j L y := by
  ipra_enter [lo,hi]
  have here := (guards.allOpen.wk.wk.impE lo).impE hi
  exact ((Prf.impI row).subst (fun _ => pairT (var 0) (Syn.shift y))).ofNil.impE here

#print axioms OrdinaryInvolutionQueryRule.Request.interval_guards
#print axioms NearRowsMeshTransfer.from_guard

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
