import IPRADerivations.Algebra.FiniteAlgebra.Monic.MonicWordProjection
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingTwistPower

/-! # Reading the packet product by packed monic division -/

set_option autoImplicit false
set_option maxHeartbeats 1850000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open HeckeColengthSelectedDeterminant (residueWordVector)

export LeanProofs.IPRA.Algebra.FiniteAlgebra (monicProductCode subst_monicProductCode)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Read the product of arbitrary vectors by packing the two inputs separately. -/
theorem monic_mul_words (q D R S A B : PTm n) (hq : Γ ⊢[PRAAx] le two q)
    (hD : Γ ⊢[PRAAx] le one D) (hR : Γ ⊢[PRAAx] lt R (pw q D)) :
    Γ ⊢[PRAAx] monicMul q D R S A B ≐ residueWordVector q D (monicProductCode q D R A B) :=
  rawPresentation.read_product q D R S A B hq hD hR

#print axioms monic_mul_words

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
