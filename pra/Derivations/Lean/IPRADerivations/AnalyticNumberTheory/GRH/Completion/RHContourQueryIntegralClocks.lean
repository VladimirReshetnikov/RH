import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourQueryRead
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourQueryReserve

/-! Transfer the fixed reserve to the clocks read at the actual query.
The barrier is sampled independently, so it only needs to dominate
the uniformly prescribed number of digits. -/

set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 2300

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourQueryIntegralClocks

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit)
open GaussianRootSchedule (binaryLength)
open RHContourMellinLogCell (cellCost)
open RHContourMellinPrimitiveUnit (meshCost)
open RHContourQuery (fixed atPoint)
open RHContourQueryReserve (reserve paid)
open RHContourShortGrid (cutoff)
open RHContourShortCutoff (bits)
open SignedGammaWindowSelection.Grid (scalarAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def barrier (q b m : PTm n) := m+binaryLength (cutoff q b (succ m)*num 14)

def profile (T L v P m l : PTm n) :=
  let D := unit v
  let t := monus P v
  le (num 10) D ⋏ le (v+v) P ⋏ le (v+v) t ⋏ le m t ⋏ le T (unit P) ⋏ le m P ⋏
    le (unit m) T ⋏ le (L*unit m) T ⋏ le (meshCost (num 8) T*unit m) D ⋏
    le (meshCost (num 9) T*unit m) D ⋏ le ((T*cellCost (num 8) T L)*unit m) D ⋏
    le (T*num 14*unit m) (unit l) ⋏ le l P

ipra_subst barrier
ipra_subst profile

theorem at_vertex (qF dF bF rF extraF : PTm 1) (x a j m : PTm n) :
    let q := scalarAt qF x
    let b := scalarAt bF x
    let r := scalarAt rF x
    let e := scalarAt extraF x
    let g := fixed qF dF bF rF extraF
    let y := atPoint x a j
    (Γ ⊢[PRAAx] r ≐ succ m) →
    (Γ ⊢[PRAAx] le (reserve q b m) e) →
    (Γ ⊢[PRAAx] profile (cutoff q b r) (bits q b r)
      (scalarAt g.gridClock y) (scalarAt g.logClock y) m (barrier q b m)) := by
  intro q b r e g y hr he
  let d := scalarAt dF x
  have h := RHContourQueryRead.clocks qF dF bF rF extraF x a j m hr
  have ev := h.andE₂.andE₁
  have ep := h.andE₂.andE₂.andE₁
  have paidAt := paid q d b m e he
  have read : Γ ⊢[PRAAx] profile (cutoff q b (succ m)) (bits q b (succ m))
      (RHContourShortGrid.gridClock q b (succ m) e)
      (RHContourShortGrid.logClock q d b (succ m) e) m (barrier q b m) := paidAt
  have cut : Γ ⊢[PRAAx] cutoff q b (succ m) ≐ cutoff q b r := by ipra_congr! with [hr.eqSymm]
  have len : Γ ⊢[PRAAx] bits q b (succ m) ≐ bits q b r := by ipra_congr! with [hr.eqSymm]
  ipra_transport read with [cut,len,ev.eqSymm,ep.eqSymm]

#print axioms at_vertex

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourQueryIntegralClocks
