import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.FiniteAlgebra.TerminalIntegralCoefficientCertificate
import IPRADerivations.Analysis.RationalArithmetic.Embeddings.GaussianSignedScalar

/-! # Reading a signed Gaussian scalar from a certificate cell -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionSignedScalar

open_ipra
open TerminalIntegralCoefficientCertificate (integerScalar)

variable {n : ℕ}

/-- The scalar read by the certificate from a cell is the scalar of its two parts. -/
theorem integer_scalar_eq (z : PTm n) : integerScalar z = signed (fstT z) (sndT z) := rfl

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionSignedScalar
