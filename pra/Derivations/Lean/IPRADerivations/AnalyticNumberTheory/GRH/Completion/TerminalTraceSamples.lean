import IPRADerivations.Analysis.RationalArithmetic.Grids.GaussianRationalMomentSamples
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalTraceRecovery

/-! Shared moment sampling results used by the determinant argument. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalTraceRounding

export LeanProofs.IPRA.Analysis.GaussianRationalNearestInteger
  (rounded nearest subst_rounded subst_nearest half exact_integer quarter)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalTraceRounding

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalTraceSamples

export LeanProofs.IPRA.Analysis.GaussianRationalMomentSamples
  (term body total packed sampleBody samples near close cost mesh
   subst_term subst_total subst_packed subst_samples subst_near subst_close subst_cost subst_mesh
   body_at term_bound total_bound at_sample exact_trace)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalTraceSamples
