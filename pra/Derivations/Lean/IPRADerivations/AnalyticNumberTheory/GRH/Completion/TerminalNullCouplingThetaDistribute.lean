import IPRADerivations.Algebra.FiniteAlgebra.ResidueScalarLaws
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaCorrectionSum
import IPRADerivations.Algebra.FiniteAlgebra.ResidueAdd

/-! Distribute products and scalar sums in the monic residue algebra.
Only positivity of the modulus is needed for these identities. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open HeckeColengthResidueAdd (sumVector)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem mul_add_vec (q F R S A B C : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] monicMul q F R S A (sumVector q F B C) ≐
      sumVector q F (monicMul q F R S A B) (monicMul q F R S A C) :=
  rawPresentation.mul_add q F R S A B C hq

theorem add_mul_vec (q F R S A B C : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] monicMul q F R S (sumVector q F A B) C ≐
      sumVector q F (monicMul q F R S A C) (monicMul q F R S B C) :=
  rawPresentation.add_mul q F R S A B C hq

export LeanProofs.IPRA.Algebra.FiniteAlgebra (scalar_add_vec)

#print axioms mul_add_vec
#print axioms add_mul_vec
#print axioms scalar_add_vec

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
