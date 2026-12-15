import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianRationalTransposeRank
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexedReadback
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexedCompanion
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLocalSolver
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicRepresentation

/-! Re-export RationalMonicRepresentation for the determinant argument. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalInverseColumn

export LeanProofs.IPRA.Analysis.RationalMonicRepresentation
  (body read inverse regular subst_read subst_inverse subst_regular read_at first_column
   represented solved)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalInverseColumn
