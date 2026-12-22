import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingUniformDegree
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplayLinearGuardCommon

/-! The same adaptive lift covers the common column order and the
degree bound for the loss in the scaled polynomial. -/

set_option autoImplicit false
set_option maxHeartbeats 820000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open ReplayLinear (commonOrder)
open TerminalFillingTraceLabelCounts (degreeCounts)
open TerminalFillingKronecker (totalDegree)

theorem common_order_degree {Δ : List (Fm PTm 1)} (p d U N i J H P : PTm 1) (T : PTm 2)
    (hp : Δ ⊢[PRAAx] prime p)
    (degree : Δ ⊢[PRAAx] totalDegree (degreeCounts (succ d) i N) N ≐ d)
    (wide : Δ ⊢[PRAAx] lt (pw (succ d) U * d * N) J)
    (enough : Δ ⊢[PRAAx] le (H + VectorGrid.depth (succ H + guardDigits p T J) J zero) P) :
    Δ ⊢[PRAAx] le (commonOrder p d J T + d) P :=
  le_trans (factorial_degree_room p d (guardDigits p T J) H J hp
    (degree_lt_width d N U i J degree wide)) enough

#print axioms common_order_degree

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
