import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaCorrectionSum
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaDistribute
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthResidueVectorSumFold

/-! Multiplying by the empty sum produces the packed zero. Adding it to
a product preserves the code because all product coordinates are reduced. -/

set_option autoImplicit false
set_option maxHeartbeats 920000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open HeckeColengthMonicTensor (monicProductWord)
open HeckeColengthRawPivotUnitReading (raw_packet_tensor_unit_fields)
open HeckeColengthResidueAdd (sumVector subst_sumVector sum_vector_at)
open HeckeColengthResidueAlgebra (productVector subst_productVector product_vector_at packed_vectors_eq_of_entries)
open HeckeColengthResidueZeroFold (packed_zero_coordinates product_vector_zero)
open TerminalJetResidueProducts (zero_coordinates_at)
open TerminalRowMultiplicity (digitRows subst_digitRows)
open private multiply_packed_zero from
  IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthResidueVectorSumFold

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem empty_product (q F R S A : PTm n) :
    Γ ⊢[PRAAx] monicMul q F R S A (digitRows q F zero) ≐ digitRows q F zero := by
  have fields := raw_packet_tensor_unit_fields (Γ := Γ) q F (monicProductWord q F R) S
  dsimp only [monicMul,monicPacket]
  ipra_rw [fields.andE₁,fields.andE₂.andE₁] using [subst_productVector]
  exact multiply_packed_zero _ _ _ _

private theorem raw_empty_left (q T F A : PTm n) :
    Γ ⊢[PRAAx] productVector q T F (digitRows q F zero) A ≐ digitRows q F zero := by
  refine packed_vectors_eq_of_entries F _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ ?_
  ipra_enter [hl] using [subst_productVector,subst_digitRows]
  ipra_scope l sh Δ shifting [q,T,F,A]
  have z := packed_zero_coordinates (Γ := Δ) q' F'
  have left := product_vector_zero q' T' F' (digitRows q' F' zero) A' (.orI₁ z)
  exact (zero_coordinates_at _ _ _ left hl).eqTrans (zero_coordinates_at _ _ _ z hl).eqSymm

theorem empty_left_product (q F R S A : PTm n) :
    Γ ⊢[PRAAx] monicMul q F R S (digitRows q F zero) A ≐ digitRows q F zero := by
  have fields := raw_packet_tensor_unit_fields (Γ := Γ) q F (monicProductWord q F R) S
  dsimp only [monicMul,monicPacket]
  ipra_rw [fields.andE₁,fields.andE₂.andE₁] using [subst_productVector]
  exact raw_empty_left _ _ _ _

private theorem zero_add_raw_product (q T F A B : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] sumVector q F (digitRows q F zero) (productVector q T F A B) ≐
      productVector q T F A B := by
  refine packed_vectors_eq_of_entries F _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ ?_
  ipra_enter [hl] with [hq] using [subst_sumVector,subst_digitRows,subst_productVector]
  ipra_scope l sh Δ shifting [q,T,F,A,B]
  have z := zero_coordinates_at _ _ _ (packed_zero_coordinates q' F') hl
  have e := product_vector_at q' T' F' A' B' l hl
  refine (sum_vector_at _ _ _ _ _ hl).eqTrans ?_
  ipra_rw [z,zero_add]
  exact (rem_eq_of_eq_rem (Common.pos_of_one_le hq) e).eqTrans e.eqSymm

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
