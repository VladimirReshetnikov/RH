import IPRADerivations.Analysis.LinearAlgebra.Matrices.IntegerHankelRecovery
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalInverseColumn

/-! Re-export the shared Hankel results for the determinant argument. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalTraceRecovery

export LeanProofs.IPRA.Analysis.IntegerHankel
  (signed trace hankelBody hankel tailBody tail subst_trace subst_hankel subst_tail
   targetBody target subst_target)
export LeanProofs.IPRA.Analysis.RationalFirstColumnSolver
  (vectorBody vector subst_vector at_vector reverse)
export LeanProofs.IPRA.Analysis.IntegerHankelRecovery
  (nonsingular recover polynomial modulus matrix moments subst_nonsingular subst_recover
   subst_polynomial subst_modulus subst_matrix subst_moments at_matrix solution at_polynomial at_modulus)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalTraceRecovery
