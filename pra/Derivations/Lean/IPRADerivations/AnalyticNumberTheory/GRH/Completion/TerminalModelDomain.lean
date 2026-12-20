import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicModel
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalModelInstances

/-! The integral-domain criterion for rational coefficient lists. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalModelInstances

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (Generated theory)
open RationalMonicKernel (zeroAt)

export LeanProofs.IPRA.Analysis.RationalMonicModel (domain_iff occurs domain_of_coefficients)

/- The coefficient test also applies at points that do not generate the model.
This specialization keeps the generator argument used by the field proofs. -/
set_option linter.unusedVariables false in
theorem occurs_iff {M : PRAModel} {x : M.V} (g : Generated M x) (G m : PTm 1) :
    occurs G m (theory M x) ↔ zeroAt G m ∉ theory M x :=
  RationalMonicModel.occurs_iff G m

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalModelInstances
