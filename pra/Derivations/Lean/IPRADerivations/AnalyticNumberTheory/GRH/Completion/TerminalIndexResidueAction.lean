import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicScalarAction
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexResidueDeterminant

/-! Pass the determinant congruence to all columns of the multiplication
operator. No coefficient condition outside the square is used. -/

set_option autoImplicit false
set_option maxHeartbeats 240000
set_option maxRecDepth 6800

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexResidues

open_ipra
open LeanProofs.IPRA.Analysis
open RationalPolynomialDeterminantTermsGaussianEmbedding (embeddedTable)
open TerminalCrossScalar (rows scalar reduced)
open TerminalIndexedAction (action subst_action)
open TerminalIndexedMatrix (same sameRow)

variable {n : ℕ} {Γ : List (Fm PTm n)}

export RationalMonicAction (actions)

theorem determinant_actions (F m A B d k : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (e : Γ ⊢[PRAAx] matrix (rows F m) m (embeddedTable A k d) (embeddedTable B k d) d k k) :
    Γ ⊢[PRAAx] same (action (rows F m) (scalar F m A k d) m)
      (action (rows F m) (scalar F m B k d) m) m :=
  actions _ _ _ _ hm ((reduced F m A k d hm).eqTrans
    ((raw_determinants _ _ A B d k hm e).eqTrans (reduced F m B k d hm).eqSymm))

#print axioms actions
#print axioms determinant_actions

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexResidues
