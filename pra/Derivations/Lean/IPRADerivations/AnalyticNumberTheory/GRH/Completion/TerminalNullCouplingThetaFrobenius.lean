import IPRADerivations.Algebra.FiniteAlgebra.ResidueScalarLaws
import IPRADerivations.Algebra.FiniteSeries.Frobenius
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaCoefficients
import IPRADerivations.DiophantineNumberTheory.Coprime

/-! The packed monic residue representation admits the finite series Frobenius law. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries (ModularCoefficients)
export LeanProofs.IPRA.Algebra.FiniteAlgebra (scalar_vector_dvd)

scoped instance residueModularCoefficients : ModularCoefficients where
  coeff_scale_dvd := @scalar_vector_dvd

#print axioms scalar_vector_dvd
#print axioms residueModularCoefficients

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
