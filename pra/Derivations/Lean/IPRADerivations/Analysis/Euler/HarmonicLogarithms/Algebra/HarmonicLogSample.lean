import IPRADerivations.Analysis.Gamma.EulerProducts.RationalLogarithm.GammaMeshRobinLogBridge
import IPRADerivations.Analysis.RationalArithmetic.Embeddings.RationalGaussianEmbedding
import IPRADerivations.Analysis.Gamma.EulerProducts.GammaEulerConstantName

/-! The same rational harmonic sum encodes an integer logarithm in phase and power estimates. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.HarmonicLogSample

open_ipra

variable {n : ℕ}

/-- Decode the exact harmonic mesh observation used by the original logarithm program. -/
def logSample (p N : PTm n) : PTm n :=
  RationalGaussianEmbedding.embed (GammaMeshRobinLogBridge.harmonicLog N (GammaEulerConstantName.mesh p))

ipra_subst logSample

end LeanProofs.IPRA.Analysis.HarmonicLogSample
