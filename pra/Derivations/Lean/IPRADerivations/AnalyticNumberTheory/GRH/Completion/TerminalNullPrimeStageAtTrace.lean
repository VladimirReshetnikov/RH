import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPrimeStageDegreeFloor

/-! # Choosing the prime stage cutoff from the trace

The trace of the filling is independent of the old cutoff. Choosing
the last digit at this expression makes the network use exactly the
gaps of the curve and preserves the bound on the far endpoint. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 10000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.PrimeStage

open_ipra
open LiftSubst.Theta (curveLast)
open SiteRead (tableBounds exactCounts)
open Totient (phi)

variable {n : ℕ} {Γ : List (Fm PTm n)} (a : PrimeStage n)

def atTrace (r V G Z : PTm n) : PrimeStage n :=
  { a with t := curveLast a.p (a.traceDegree r V a.rank G Z) }

theorem valid_at_trace (r V G Z : PTm n) (ok : Γ ⊢[PRAAx] a.valid)
    (hD : Γ ⊢[PRAAx] le two a.D)
    (columns : Γ ⊢[PRAAx] tableBounds V r (phi a.D) a.rank)
    (hist : Γ ⊢[PRAAx] exactCounts V a.counts (phi a.D) a.rank) :
    Γ ⊢[PRAAx] (a.atTrace r V G Z).valid := by
  have far := a.trace_last_far r V G Z ok hD columns hist
  unfold valid at ok ⊢
  ipra_rcases ok as ⟨hp,away,degree,hx,near,hb,div,hm,hh,room,_,side⟩
  ipra_split! <;> assumption

#print axioms valid_at_trace

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.PrimeStage
