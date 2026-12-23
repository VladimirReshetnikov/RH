import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaCorrectionSum
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaDistribute
import IPRADerivations.Algebra.FiniteAlgebra.ResidueAdditionLaws

/-! Multiplying by the empty sum produces the packed zero. Adding it to
a product preserves the code because all product coordinates are reduced. -/

set_option autoImplicit false
set_option maxHeartbeats 920000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open HeckeColengthResidueAdd (sumVector)
open TerminalRowMultiplicity (digitRows)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem empty_product (q F R S A : PTm n) :
    Γ ⊢[PRAAx] monicMul q F R S A (digitRows q F zero) ≐ digitRows q F zero :=
  rawPresentation.mul_zero q F R S A

theorem empty_left_product (q F R S A : PTm n) :
    Γ ⊢[PRAAx] monicMul q F R S (digitRows q F zero) A ≐ digitRows q F zero :=
  rawPresentation.zero_mul q F R S A

theorem zero_add_product (q F R S A B : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] sumVector q F (digitRows q F zero) (monicMul q F R S A B) ≐
      monicMul q F R S A B :=
  rawPresentation.zero_add_mul q F R S A B hq

#print axioms empty_left_product
#print axioms empty_product
#print axioms zero_add_product

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
