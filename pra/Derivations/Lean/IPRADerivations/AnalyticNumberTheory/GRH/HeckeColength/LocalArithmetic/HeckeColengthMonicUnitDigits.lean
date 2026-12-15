import IPRADerivations.Algebra.FiniteAlgebra.Monic.UnitDigits
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.LocalArithmetic.HeckeColengthMonicUnitReading
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.LocalArithmetic.HeckeColengthMonicCommutative
import IPRADerivations.Algebra.FiniteAlgebra.Packed.ResidueUnitLaws

/-! The computed monic packet unit has its exact coefficient digits. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthMonicUnitDigits

open_ipra exports
open LeanProofs.IPRA.Algebra.FiniteAlgebra.MonicBasis (certified_unit_digit_at)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open HeckeColengthMonicUnitReading (monic_tensor_unit_search_succeeds)
open HeckeColengthMonicTensor (monicProductWord)
open HeckeColengthPackedMinor (modulus width unitWord)
open HeckeColengthPivotMatrix (unitVector)
open HeckeColengthRawPivotUnitReading (raw_packet_tensor_unit_fields raw_packet_tensor_unit_certified)
open HeckeColengthResidueUnitDeterminant (rawPacketFromTensor)

set_option autoImplicit false
set_option maxHeartbeats 540000

variable {k : ℕ} {Γ : List (Fm PTm k)}

/-- The actual searched unit in the generated packet is the constant
polynomial one in every live coordinate of its original basis. -/
theorem monic_raw_unit_digit_at (q D F S l : PTm k)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D) (hF : Γ ⊢[PRAAx] lt F (pw q D)) :
    let C := monicProductWord q D F
    let P := rawPacketFromTensor q D C S
    (Γ ⊢[PRAAx] lt l (width P)) →
    (Γ ⊢[PRAAx] entry (unitVector P) l ≐ eqb l zero) := by
  intro C P
  have fields := raw_packet_tensor_unit_fields (Γ := Γ) q D C S
  exact certified_unit_digit_at q D F P l fields.andE₁ fields.andE₂.andE₁
    (raw_packet_tensor_unit_certified q D C S (monic_tensor_unit_search_succeeds q D F hq hD hF))
    hq hD hF

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthMonicUnitDigits
