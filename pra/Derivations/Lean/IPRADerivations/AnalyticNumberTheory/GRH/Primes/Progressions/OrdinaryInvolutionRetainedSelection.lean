import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaRetainedShellSelection
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryInvolutionRetainedReport

/-! The actual prime selector from one retained interior row theorem.
The largest width fixes the detector precision once for the entire
report. The initial Gaussian observation index can be zero. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 1800

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionRetainedSelection

open_ipra
open OrdinaryInvolutionLogEulerRows (modulus residue)
open OrdinaryInvolutionRetainedReport (estimates)
open OrdinaryInvolutionTowerContour (Chart chart chart_length)
open RHContourTowerContext (context)
open TwistChoiceCount (width)
open TwistThetaEulerSchedule (shellCount)
open TwistThetaOrdinaryReportSchedule (startingWidth)
open TwistThetaRetainedCompactSchedule (detectorBits)
open TwistThetaRetainedShellSelection (shells_of_vertex)
open TwistThetaRetainedVertexSelection (Vertex)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def precision (c : Chart n) : PTm n := detectorBits (pw (modulus*c.r.U) c.r.k)

theorem estimates_of_vertex (vertex : Vertex) (c : Chart n) (hT : Γ ⊢[PRAAx] le one c.T) :
    Γ ⊢[PRAAx] estimates c (precision c) zero := by
  let r := c.r
  have hm : Γ ⊢[PRAAx] le one (modulus : PTm n) := by ipra_le! using [modulus]
  have len : Γ ⊢[PRAAx] le one r.L :=
    Common.one_le_mul _ _ Common.one_le_two (Common.one_le_mul _ _ Common.one_le_two hT)
  have hk : Γ ⊢[PRAAx] le (num 16) r.k := by
    change Γ ⊢[PRAAx] le (num 16) (num 144*r.L)
    ipra_le! with [len]
  have widthPaid : Γ ⊢[PRAAx] le (width modulus r.k r.h) r.W := le_add_left _ _
  have start : Γ ⊢[PRAAx] le (startingWidth modulus r.k r.H) r.W := le_add_right _ _
  have height : Γ ⊢[PRAAx] le (c.J+num 5) (c.J+num 8) := by ipra_le!
  exact (shells_of_vertex vertex modulus residue r.k r.W (shellCount r.Z) (precision c) zero
    r.H r.J r.ks r.Q r.L r.R hm hk start (le_refl _) (r.positive_cover widthPaid) len
    (Common.one_le_succ _) height) (le_refl _) (le_trans (le_add_right _ _) (le_succ_self _))

theorem select (vertex : Vertex) (c : Chart n) (hT : Γ ⊢[PRAAx] le one c.T) :
    Γ ⊢[PRAAx] c.r.selected :=
  OrdinaryInvolutionRetainedReport.select c (precision c) zero hT (estimates_of_vertex vertex c hT)

theorem selected_at_high_stage (vertex : Vertex) (N y L : PTm n) (k : PTm (n+1))
    (hN : Γ ⊢[PRAAx] le (num 100) N) :
    context Γ N y L ⊢[PRAAx] (chart N y L k).r.selected :=
  select vertex (chart N y L k) (chart_length _ _ _ k hN)

#print axioms estimates_of_vertex
#print axioms selected_at_high_stage

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionRetainedSelection
