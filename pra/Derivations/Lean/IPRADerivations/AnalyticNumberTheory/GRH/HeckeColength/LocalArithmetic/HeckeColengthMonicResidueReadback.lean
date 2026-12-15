import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.LocalArithmetic.HeckeColengthMonicUnitReading
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.LocalArithmetic.HeckeColengthMonicCommutative
import IPRADerivations.Algebra.FiniteAlgebra.Monic.MonicResidueReadback

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthMonicResidueReadback

open_ipra exports
open HeckeColengthMonicTensor (monicProductWord)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthPackedProducts (productTable)
open HeckeColengthResidueUnitDeterminant (rawPacketFromTensor)
open HeckeColengthRawPivotUnitReading (raw_packet_tensor_unit_fields)
open HeckeColengthResidueAlgebra (productVector)
open HeckeColengthSelectedDeterminant (residueWordVector)

set_option autoImplicit false

variable {k : ℕ} {Γ : List (Fm PTm k)}

/-- Associativity of the exact generated raw packet's residue product,
on three decoded words in its own monic basis. -/
theorem monic_raw_residue_product_assoc (q D F S A B C : PTm k)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D) (hF : Γ ⊢[PRAAx] lt F (pw q D))
    (hA : Γ ⊢[PRAAx] lt A (pw q D)) (hB : Γ ⊢[PRAAx] lt B (pw q D)) (hC : Γ ⊢[PRAAx] lt C (pw q D)) :
    let tensor := monicProductWord q D F
    let P := rawPacketFromTensor q D tensor S
    let q' := modulus P
    let D' := width P
    let T := productTable P tensor
    let V := residueWordVector q' D'
    Γ ⊢[PRAAx] productVector q' T D' (productVector q' T D' (V A) (V B)) (V C) ≐
      productVector q' T D' (V A) (productVector q' T D' (V B) (V C)) := by
  intro tensor P
  have fields := raw_packet_tensor_unit_fields (Γ := Γ) q D tensor S
  exact monic_residue_product_assoc_of_dimensions q D F P A B C fields.andE₁ fields.andE₂.andE₁
    hq hD hF hA hB hC

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthMonicResidueReadback
