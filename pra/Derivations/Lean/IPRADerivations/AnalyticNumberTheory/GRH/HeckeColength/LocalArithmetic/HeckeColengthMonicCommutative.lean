import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.LocalArithmetic.HeckeColengthMonicTensor
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthRawPivotUnitReading
import IPRADerivations.Algebra.FiniteAlgebra.Monic.MonicCommutative

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthMonicCommutative

open_ipra exports
open HeckeColengthMonicTensor (monicProductWord)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthPackedProducts (productTable)
open HeckeColengthResidueUnitDeterminant (rawPacketFromTensor)
open HeckeColengthRawPivotUnitReading (raw_packet_tensor_unit_fields)
open HeckeColengthResidueAlgebra (productVector)

set_option autoImplicit false

variable {k : ℕ} {Γ : List (Fm PTm k)}

/-- The same equality holds after the original raw matrix has been
generated from that tensor. -/
theorem monic_raw_product_vector_comm (q D F S A B : PTm k)
    (hq : Γ ⊢[PRAAx] le one q) (hD : Γ ⊢[PRAAx] le one D) :
    let C := monicProductWord q D F
    let P := rawPacketFromTensor q D C S
    let T := productTable P C
    Γ ⊢[PRAAx] productVector (modulus P) T (width P) A B ≐
      productVector (modulus P) T (width P) B A := by
  intro C P
  have fields := raw_packet_tensor_unit_fields (Γ := Γ) q D C S
  exact monic_product_vector_comm_of_dimensions q D F P A B fields.andE₁ fields.andE₂.andE₁
    hq hD

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthMonicCommutative
