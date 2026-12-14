import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaUnitRemainder
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaContributionResidue
import IPRADerivations.Foundations.BlockComplement

/-! Normalize a coefficient whose degree is split into complete blocks.

For d = D t + r the original rescaling gives X^r U^t times
the scalar cleared by p^(d+t). The degree factor supplies the
remaining p^(d-t) with no division in the residue algebra. -/

set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open HeckeColengthMonicResidueRepack (monic_raw_residue_tensor_assoc)
open HeckeColengthMonicCommutative (monic_raw_product_vector_comm)
open HeckeColengthResidueAlgebra (product_congr)
open HeckeColengthResidueSums (scalarVector subst_scalarVector)
open HeckeColengthResidueScalar (scalar_vector_multiply)
open LeanProofs.IPRA.Foundations.BlockComplement

variable {n : ℕ} {Γ : List (Fm PTm n)}

def parameterPart (q F R S X U t r : PTm n) :=
  monicMul q F R S (monicPower q F R S X r) (monicPower q F R S U t)
ipra_subst parameterPart [subst_monicMul,subst_monicPower]

theorem degree_factor_split (q F R S p D d X U V t r : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hD : Γ ⊢[PRAAx] le one D) (split : Γ ⊢[PRAAx] d ≐ D*t+r)
    (root : Γ ⊢[PRAAx] monicPower q F R S X D ≐ scalarVector q F p U)
    (inv : Γ ⊢[PRAAx] monicMul q F R S U V ≐ unit (monicPacket q F R S)) :
    Γ ⊢[PRAAx] monicMul q F R S (degreeFactor q F R S X V D d) (parameterPart q F R S X U t r) ≐
      scalarVector q F (pw p (monus d t)) (unit (monicPacket q F R S)) := by
  have parts := block_complement D d t r hD split
  have powers := (monic_power_add q F R S X (monus D one*d) r hq hF hR).eqSymm.eqTrans
    ((monic_power_congr _ _ _ _ (.eqRefl _) parts.andE₂).eqTrans
      (monic_power_blocks q F R S p D X U _ hq hF hR root))
  refine (shuffle q F R S _ _ _ _ hq hF hR).eqTrans ?_
  refine (product_congr _ _ _ powers (unit_remainder _ _ _ _ _ _ _ _ hq hF hR inv parts.andE₁)).eqTrans ?_
  refine (monic_scalar_left _ _ _ _ _ _ _ (le_trans Common.one_le_two hq)).eqTrans ?_
  exact scalar_right_congr _ _ _ (unit_pair_power _ _ _ _ _ _ _ hq hF hR inv)

#print axioms degree_factor_split

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
