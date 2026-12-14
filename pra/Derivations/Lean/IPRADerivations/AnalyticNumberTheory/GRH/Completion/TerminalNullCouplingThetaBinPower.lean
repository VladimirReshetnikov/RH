import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaCorrectionSum
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingTwistIteration

/-! In a binomial term of order i+j, move the j powers of the local
parameter to the correction factor and combine their exponents. -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open TerminalJetExponential (rootExponent)
open HeckeColengthMonicCommutative (monic_raw_product_vector_comm)
open HeckeColengthMonicResidueRepack (monic_raw_residue_tensor_assoc)
open HeckeColengthResidueAlgebra (product_congr)
open private monic_exchange from
  IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingTwistIteration

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem shuffle (q F R S A B C D : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] monicMul q F R S (monicMul q F R S A B) (monicMul q F R S C D) ≐
      monicMul q F R S (monicMul q F R S A C) (monicMul q F R S B D) :=
  (monic_exchange q F R S A B C D hq hF hR).eqTrans
    (monic_raw_product_vector_comm q F R S _ _ (le_trans Common.one_le_two hq) hF)

theorem bin_power (q F R S X p I i j A B : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    let mul := monicMul q F R S
    let P := monicPower q F R S X
    Γ ⊢[PRAAx] mul (P ((p+one)*(i+j))) (mul A (mul (P (I*j)) B)) ≐
      mul (mul (P ((p+one)*i)) A) (mul (P (rootExponent p I j)) B) := by
  dsimp only [rootExponent]
  ipra_rw [mul_add (p+one) i j,add_mul (p+one) I j,
    monic_power_add _ _ _ _ _ _ _ hq hF hR,monic_power_add _ _ _ _ _ _ _ hq hF hR]
    using [subst_monicPower,subst_monicMul]
  refine (shuffle q F R S _ _ _ _ hq hF hR).eqTrans ?_
  exact product_congr _ _ _ (.eqRefl _) (monic_raw_residue_tensor_assoc q F R S _ _ _ hq hF hR).eqSymm

#print axioms shuffle
#print axioms bin_power

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
