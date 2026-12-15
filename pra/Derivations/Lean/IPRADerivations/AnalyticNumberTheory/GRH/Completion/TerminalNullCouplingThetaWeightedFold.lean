import IPRADerivations.Algebra.FiniteAlgebra.ResidueAdditionLaws
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaZeroProduct

/-! Products in the monic algebra are already reduced. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open HeckeColengthResidueSums (scalarVector)
open LeanProofs.IPRA.Algebra.FiniteAlgebra (one_vec)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem one_product (q F R S A B : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] scalarVector q F one (monicMul q F R S A B) ≐ monicMul q F R S A B :=
  (one_vec _ _ _).eqTrans (zero_add_product _ _ _ _ _ _ hq)

#print axioms one_product

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
