import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.LocalArithmetic.HeckeColengthMonicResidueReadback
import IPRADerivations.Algebra.FiniteAlgebra.Monic.MonicResidueRepack

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthMonicResidueRepack

open_ipra exports
open HeckeColengthMonicTensor (monicProductWord)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthPackedProducts (productTable)
open HeckeColengthResidueUnitDeterminant (rawPacketFromTensor)
open HeckeColengthRawPivotUnitReading (raw_packet_tensor_unit_fields)
open HeckeColengthResidueAlgebra (productVector)

set_option autoImplicit false

variable {k : ℕ} {Γ : List (Fm PTm k)}

/-- The generated monic tensor product is associative on arbitrary
open vector codes at the original residue width. -/
theorem monic_raw_residue_tensor_assoc (q D F S A B C : PTm k)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D) (hF : Γ ⊢[PRAAx] lt F (pw q D)) :
    let tensor := monicProductWord q D F
    let P := rawPacketFromTensor q D tensor S
    let mul := productVector (modulus P) (productTable P tensor) (width P)
    Γ ⊢[PRAAx] mul (mul A B) C ≐ mul A (mul B C) := by
  intro tensor P
  have fields := raw_packet_tensor_unit_fields (Γ := Γ) q D tensor S
  exact monic_residue_tensor_assoc_of_dimensions q D F P A B C fields.andE₁ fields.andE₂.andE₁
    hq hD hF

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthMonicResidueRepack
