import IPRADerivations.Analysis.LinearAlgebra.Matrices.IntegerHankelSampling
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalTraceSamples
import IPRADerivations.Analysis.Geometry.GeometricBounds.GaussianGeometricProduct
import IPRADerivations.Analysis.Polynomials.RootFinding.Deflation.FactorTransport.GaussianFactorBudget

/-! Shared moment sampling results used by the determinant argument. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalTraceClock

export LeanProofs.IPRA.Analysis.IntegerHankelSampling
  (denominator observed comparison subst_denominator subst_observed subst_comparison
   sufficient read at_hankel at_modulus at_polynomial)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalTraceClock
