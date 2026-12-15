import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLocalDiagonal
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicConstantNorm
import IPRADerivations.Analysis.Polynomials.Division.GaussianRationalSyntheticCoefficientValues
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicConstant

/-! Re-export RationalMonicConstant for the determinant argument. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLocalConstant

export LeanProofs.IPRA.Analysis.RationalMonicConstant
  (body constant subst_constant shape lookup basis_entry read evaluation scalar
   valuation)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLocalConstant
