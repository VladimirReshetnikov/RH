import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesBlendMomentSum
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.RationalKernelSupport

/-! A nonzero sample combination requires an expansion coefficient
and an interpolation moment which are both nonzero at the same index. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7300

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open RationalGaussianEmbedding (scalarZero)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)

namespace FamilyNetwork
variable {M : PRAModel} {x : M.V}

export LeanProofs.IPRA.Analysis.RationalKernel (moment_product_cases)

theorem moment_support (W V T Q : PTm 2) (A : PTm 3) (r m t j : PTm 1)
    (data : ∀ i : PTm 1, lt i r ∈ theory M x →
      (inst3 (slotScalarMatrix V T) i j t ≐
        RationalFiniteFubini.row (TerminalJetChain.second Q A) i m t) ∈ theory M x)
    (nz : neg (columnScalar (sampleMatrix W V T) r t j ≐ scalarZero) ∈ theory M x) :
    ∃ l : PTm 1, lt l m ∈ theory M x ∧ neg (inst2 Q l t ≐ scalarZero) ∈ theory M x ∧
      neg (RationalFiniteFubini.column (TerminalJetChain.first W A) l r t ≐ scalarZero) ∈ theory M x :=
  RationalKernel.weighted_column_support W Q A r m t (moment_sum W V T Q A r m t j data) nz

#print axioms moment_support

end FamilyNetwork

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
