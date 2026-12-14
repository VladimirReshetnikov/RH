import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaKernelLift
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaSignedPacket
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaSeparate
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaPiece

/-! # Remove a generator power at the cost of one factor of p

A factor complementary to X^b multiplies X^b to p times the unit.
Apply this to an arbitrary input, retaining the normalization imposed
by the scalar action on packed codes. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open HeckeColengthMonicCommutative (monic_raw_product_vector_comm)
open HeckeColengthMonicResidueRepack (monic_raw_residue_tensor_assoc)
open HeckeColengthResidueSums (scalarVector subst_scalarVector)
open HeckeColengthResidueScalar (scalar_vector_multiply)
open TerminalRowMultiplicity (digitRows subst_digitRows)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem complementary_action (q p D b R S U V H : PTm n)
    (packet : Γ ⊢[PRAAx] parameterPacket q p D b R S U V) :
    let C := generatorPower q D R S b
    let K := kernelScale q D R S b (MonicBasis.basis q D one) V (unit (monicPacket q D R S))
    Γ ⊢[PRAAx] monicMul q D R S K (monicMul q D R S C H) ≐ scalarVector q D p H := by
  intro C K
  have hq := packet.andE₂.andE₁
  have pos := le_trans Common.one_le_two hq
  have dim := packet.andE₂.andE₂.andE₂.andE₂
  have hD := le_trans Common.one_le_two dim.andE₂.andE₁
  have hR := dim.andE₂.andE₂.andE₁
  have root := dim.andE₂.andE₂.andE₂.andE₂
  have factor : Γ ⊢[PRAAx] monicMul q D R S K C ≐
      scalarVector q D p (unit (monicPacket q D R S)) :=
    (monic_raw_product_vector_comm q D R S K C pos hD).eqTrans
      (kernel_scale q D R S p b _ U V _ hq hD hR dim.andE₁ root.andE₁ root.andE₂).eqSymm
  refine (monic_raw_residue_tensor_assoc q D R S K C H hq hD hR).eqSymm.eqTrans ?_
  refine (mul_pair_congr _ _ _ _ factor (.eqRefl H)).eqTrans ((monic_scalar_left _ _ _ _ _ _ _ pos).eqTrans ?_)
  ipra_rw [monic_unit_action _ _ _ _ _ hq hD hR,scalar_vector_multiply _ _ _ _ _ pos,
    Common.mul_one_right] using [subst_scalarVector]

theorem replace_generator_factor (q p D b R S U V c A B : PTm n)
    (packet : Γ ⊢[PRAAx] parameterPacket q p D b R S U V)
    (eq : let C := generatorPower q D R S b
      Γ ⊢[PRAAx] scalarVector q D c (monicMul q D R S C A) ≐
        scalarVector q D c (monicMul q D R S C B)) :
    Γ ⊢[PRAAx] scalarVector q D (c*p) A ≐ scalarVector q D (c*p) B := by
  let K := kernelScale q D R S b (MonicBasis.basis q D one) V (unit (monicPacket q D R S))
  have pos := le_trans Common.one_le_two packet.andE₂.andE₁
  have dim := le_trans Common.one_le_two packet.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
  have act (H : PTm n) : Γ ⊢[PRAAx] monicMul q D R S K
      (scalarVector q D c (monicMul q D R S (generatorPower q D R S b) H)) ≐
      scalarVector q D (c*p) H :=
    (monic_scalar_right _ _ _ _ _ _ _ pos dim).eqTrans
      ((scalar_right_congr q D c (complementary_action q p D b R S U V H packet)).eqTrans
        (scalar_vector_multiply _ _ _ _ _ pos))
  exact (act A).eqSymm.eqTrans ((mul_pair_congr _ _ _ _ (.eqRefl K) eq).eqTrans (act B))

#print axioms replace_generator_factor

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
