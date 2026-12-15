import IPRADerivations.Algebra.FiniteSeries.PackedMonicProjection
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaProjectUnit
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaMonicProjection
import IPRADerivations.Algebra.FiniteSeries.JetMapSums
import IPRADerivations.Algebra.FiniteSeries.ProjectCoordinates

/-! # Apply full and truncated monic reduction to the packet representation -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open LeanProofs.IPRA.Algebra.FiniteSeries

scoped instance packetMonicProduct : PackedMonicCoefficients where
  read_product := monic_mul_words

export LeanProofs.IPRA.Algebra.FiniteAlgebra (residueRelation subst_residueRelation
  residue_relation_lt residue_relation_agrees full_product_digit)
export LeanProofs.IPRA.Algebra.FiniteSeries
  (projectBody project_body projectJet subst_projectJet project_jet_at shrink_scalar)
export PackedMonicCoefficients (projection_hom project_monic_mul full_product full_hom)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
