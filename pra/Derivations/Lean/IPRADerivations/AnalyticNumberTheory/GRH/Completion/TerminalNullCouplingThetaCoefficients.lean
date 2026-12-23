import IPRADerivations.Algebra.FiniteAlgebra.ResidueScalarLaws
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplayScaleSum
import IPRADerivations.Algebra.FiniteSeries.CoordinateCoefficients
import IPRADerivations.Algebra.FiniteAlgebra.ResidueBasis
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaDistribute
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaWeightedFold
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaZeroProduct

/-! Interpret finite series in the packed monic residue quotient.
Opening the Theta scope selects this coefficient representation. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra

-- Keep the coordinate laws available with the packed coefficient instance.
export LeanProofs.IPRA.Algebra.FiniteAlgebra
  (add_assoc_vec add_comm_vec zero_scalar one_vec weighted_fold
   project_at project_zero project_sum project_scale basisSumBody basis_sum_at basis_sum
   empty_add_empty scalar_zero_vec scalar_sum_vec)

scoped instance residueCoefficients : LeanProofs.IPRA.Algebra.FiniteSeries.Coefficients :=
  rawPresentation.coefficients

scoped instance packetCoordinates : LeanProofs.IPRA.Algebra.FiniteSeries.CoordinateCoefficients :=
  rawPresentation.coordinates

#print axioms packetCoordinates
#print axioms empty_add_empty
#print axioms scalar_zero_vec
#print axioms scalar_sum_vec
#print axioms residueCoefficients

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
