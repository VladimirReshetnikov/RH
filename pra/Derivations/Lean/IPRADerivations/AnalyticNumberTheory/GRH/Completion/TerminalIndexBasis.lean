import IPRADerivations.Analysis.Polynomials.Products.RationalPolynomialBasis
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexSelectedCode

/-! The selected scalar code only reads the leading block. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexStack

open_ipra

export LeanProofs.IPRA.Analysis.RationalPolynomialBasis
  (coordinate basisBody basis subst_coordinate subst_basis read selected diagonal below)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem selected_code (F m A k d X l : PTm n) (hk : Γ ⊢[PRAAx] le k l) :
    Γ ⊢[PRAAx] TerminalCrossScalar.scalar F m (basis A k d X l) k d ≐
      TerminalCrossScalar.scalar F m A k d :=
  reduced_code _ _ _ _ _ _ (selected A k d X l hk)

#print axioms selected_code

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexStack
