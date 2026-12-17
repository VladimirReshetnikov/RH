import IPRADerivations.Analysis.Polynomials.Products.RationalPolynomialPadding
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexVolume

/-! Read either orientation of a padded stack at the original degree. -/

set_option autoImplicit false
set_option maxHeartbeats 210000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexStack

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell)
open TerminalCrossPolynomial (value)
open TerminalCrossStack (stack adjoint at_adjoint at_stack)

export RationalPolynomialPadding (widen padBody pad subst_widen subst_pad widened pad_cell padded read_basis)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem read_left (P d h k z i j : PTm n) (hi : Γ ⊢[PRAAx] lt i k) (hj : Γ ⊢[PRAAx] lt j h) :
    Γ ⊢[PRAAx] cell (adjoint (pad P d h k) (d+d) h k z) i j ≐ value (cell P j i) d z :=
  (at_adjoint _ _ _ _ _ _ _ hi hj).eqTrans (padded P d h k z j i hj hi)

theorem read_right (P d h k z i j : PTm n) (hi : Γ ⊢[PRAAx] lt i h) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] cell (stack false (pad P d h k) (d+d) h k z) i j ≐ value (cell P i j) d z :=
  (at_stack false _ _ _ _ _ _ _ hi hj).eqTrans (padded P d h k z i j hi hj)

#print axioms read_left
#print axioms read_right

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexStack
