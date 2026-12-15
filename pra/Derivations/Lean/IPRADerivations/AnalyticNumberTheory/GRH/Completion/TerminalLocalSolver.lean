import IPRADerivations.Core.EvalTactics
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLocalLattice
import IPRADerivations.Analysis.RationalArithmetic.Spans.RankAndAnnihilators.GaussianRationalOriginalSpanRank
import IPRADerivations.Analysis.RationalArithmetic.Spans.RankAndAnnihilators.GaussianRationalRowIndependence
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalFullRankSolver

/-! Re-export RationalFullRankSolver for the determinant argument. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLocalSolver

export LeanProofs.IPRA.Analysis.RationalFullRankSolver
  (full column body solve subst_full subst_column subst_solve solve_at coordinates
   equation)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLocalSolver
