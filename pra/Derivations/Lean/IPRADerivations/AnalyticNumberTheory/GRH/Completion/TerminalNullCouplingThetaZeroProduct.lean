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
open HeckeColengthMonicTensor (monicProductWord)
open HeckeColengthRawPivotUnitReading (raw_packet_tensor_unit_fields)
open HeckeColengthResidueAdd (sumVector subst_sumVector)
open HeckeColengthResidueAlgebra (subst_productVector)
open TerminalRowMultiplicity (digitRows)
open LeanProofs.IPRA.Algebra.FiniteAlgebra (raw_empty_left zero_add_raw_product)
open private multiply_packed_zero from
  IPRADerivations.Algebra.FiniteAlgebra.ResidueVectorSumFold

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem empty_product (q F R S A : PTm n) :
    Γ ⊢[PRAAx] monicMul q F R S A (digitRows q F zero) ≐ digitRows q F zero := by
  have fields := raw_packet_tensor_unit_fields (Γ := Γ) q F (monicProductWord q F R) S
  dsimp only [monicMul,monicPacket]
  ipra_rw [fields.andE₁,fields.andE₂.andE₁] using [subst_productVector]
  exact multiply_packed_zero _ _ _ _

theorem empty_left_product (q F R S A : PTm n) :
    Γ ⊢[PRAAx] monicMul q F R S (digitRows q F zero) A ≐ digitRows q F zero := by
  have fields := raw_packet_tensor_unit_fields (Γ := Γ) q F (monicProductWord q F R) S
  dsimp only [monicMul,monicPacket]
  ipra_rw [fields.andE₁,fields.andE₂.andE₁] using [subst_productVector]
  exact raw_empty_left _ _ _ _

theorem zero_add_product (q F R S A B : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] sumVector q F (digitRows q F zero) (monicMul q F R S A B) ≐
      monicMul q F R S A B := by
  have fields := raw_packet_tensor_unit_fields (Γ := Γ) q F (monicProductWord q F R) S
  dsimp only [monicMul,monicPacket]
  ipra_rw [fields.andE₁,fields.andE₂.andE₁] using [subst_productVector,subst_sumVector]
  exact zero_add_raw_product _ _ _ _ _ hq

#print axioms empty_left_product
#print axioms empty_product
#print axioms zero_add_product

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
