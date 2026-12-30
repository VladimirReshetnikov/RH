import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorSubstIdentity
import IPRADerivations.Analysis.LinearAlgebra.Fillings.TerminalFillingProductAction
import IPRADerivations.Analysis.LinearAlgebra.Determinants.CauchyBinet.GaussianInitialSelectors

/-! For a rectangular left matrix first gather the selected target
rows. Both minor index lists can then be the initial segment. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst

export LeanProofs.IPRA.Analysis.GaussianInitialSelectors
  (initialRows subst_initialRows initial_at initial_in selected_dot)

#print axioms initial_at
#print axioms initial_in
#print axioms selected_dot

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst
