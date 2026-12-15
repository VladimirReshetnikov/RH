import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.LocalArithmetic.HeckeColengthMonicCommutative
import IPRADerivations.Algebra.FiniteAlgebra.Monic.ResidueScalar

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthResidueScalar

open_ipra exports
open HeckeColengthMonicTensor (monicProductWord)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthPackedProducts (productTable)
open HeckeColengthResidueUnitDeterminant (rawPacketFromTensor)
open HeckeColengthRawPivotUnitReading (raw_packet_tensor_unit_fields)
open HeckeColengthResidueAlgebra (productVector)
open HeckeColengthResidueSums (scalarVector)

set_option autoImplicit false

variable {k : ℕ} {Γ : List (Fm PTm k)}

/-- The actual monic tensor also pulls a scalar out of its right input. -/
theorem monic_product_vector_scale_right (q D F S a A B : PTm k)
    (hq : Γ ⊢[PRAAx] le one q) (hD : Γ ⊢[PRAAx] le one D) :
    let C := monicProductWord q D F
    let P := rawPacketFromTensor q D C S
    let Q := modulus P
    let d := width P
    let T := productTable P C
    Γ ⊢[PRAAx] productVector Q T d A (scalarVector Q d a B) ≐
      scalarVector Q d a (productVector Q T d A B) := by
  intro C P
  have fields := raw_packet_tensor_unit_fields (Γ := Γ) q D C S
  exact monic_product_vector_scale_right_of_dimensions q D F P a A B fields.andE₁ fields.andE₂.andE₁
    hq hD

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthResidueScalar
