import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryMixedRows
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalAdjointCut

/-! # The ordinary marked comparison through an auxiliary cut

The two marked actions may have different dimensions. After transport,
the hypotheses on the common space are the line relation, the two
mark laws and the stated metric conditions. Only the forward action
occurs in the radical row tests in the adjoint case. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 28000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis
open OrdinaryInvolutionQueryRule (Request)
open RationalEqualizerTrace (cutSystem cutMark cutComparison cutDepth_le
  cutComparison_of_mixed cutComparison_of_adjoint)
open RationalMetricTraceInequalities (selfAdjoint scaledAdjoint)
open SpreadRamifiedIndex (RegularWitness)

variable {Γ : List (Fm PTm 1)} (q : Request) (w w' : RegularWitness)
  {G A T S e c C D E F m δ : PTm 1}

theorem query_cut_of_radical_rows
    (guard : Γ ⊢[PRAAx] q.supplyGuard q.tailOrder)
    (h : Γ ⊢[PRAAx] cutSystem G A T S e c m)
    (p : Γ ⊢[PRAAx] cutMark A T S (transportedMark q w C D m) m)
    (r : Γ ⊢[PRAAx] cutMark A T S (transportedMark q w' E F m) m)
    (t : Γ ⊢[PRAAx] mixedRadicalRows q w w' A T C D E F m (succ (((m*m)*(m*m))*two)) (m*m))
    (s : Γ ⊢[PRAAx] mixedRadicalRows q w w' A S C D E F m (succ (((m*m)*(m*m))*two)) (m*m)) :
    Γ ⊢[PRAAx] cutComparison G A T S e c (transportedMark q w C D m)
      (transportedMark q w' E F m) m (succ (((m*m)*(m*m))*two)) :=
  cutComparison_of_mixed h p r (query_mixed_of_radical_rows q w w' guard t)
    (query_mixed_of_radical_rows q w w' guard s)

theorem query_cut_of_adjoint_rows
    (guard : Γ ⊢[PRAAx] q.supplyGuard q.tailOrder)
    (h : Γ ⊢[PRAAx] cutSystem G A T S e c m)
    (p : Γ ⊢[PRAAx] cutMark A T S (transportedMark q w C D m) m)
    (r : Γ ⊢[PRAAx] cutMark A T S (transportedMark q w' E F m) m)
    (hp : Γ ⊢[PRAAx] selfAdjoint G (transportedMark q w C D m) m)
    (hr : Γ ⊢[PRAAx] selfAdjoint G (transportedMark q w' E F m) m)
    (adj : Γ ⊢[PRAAx] scaledAdjoint G T S δ m)
    (t : Γ ⊢[PRAAx] mixedRadicalRows q w w' A T C D E F m (succ (((m*m)*(m*m))*two)) (m*m)) :
    Γ ⊢[PRAAx] cutComparison G A T S e c (transportedMark q w C D m)
      (transportedMark q w' E F m) m (succ (((m*m)*(m*m))*two)) :=
  cutComparison_of_adjoint h p r hp hr adj (cutDepth_le A m) (query_mixed_of_radical_rows q w w' guard t)

#print axioms query_cut_of_radical_rows
#print axioms query_cut_of_adjoint_rows

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
