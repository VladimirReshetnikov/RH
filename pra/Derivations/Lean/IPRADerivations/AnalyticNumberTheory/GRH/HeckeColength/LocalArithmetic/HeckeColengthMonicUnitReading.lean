import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.LocalArithmetic.HeckeColengthMonicTensor
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthRawPivotUnitReading
import IPRADerivations.Algebra.FiniteAlgebra.Monic.MonicUnitReading

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthMonicUnitReading

open_ipra exports
open HeckeColengthMonicTensor (monicProductWord)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthPackedProducts (productTable)
open HeckeColengthResidueUnitDeterminant (rawPacketFromTensor)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open HeckeColengthPivotMatrix (pivotMatrix unitVector)
open HeckeColengthQuotientWitness (scaledUnit)
open HeckeColengthRawPivotUnitReading (raw_packet_pivot_determinant)
open HeckeColengthResidueDeterminant (residueDeterminant)

set_option autoImplicit false

variable {k : ℕ} {Γ : List (Fm PTm k)}

/-- The exact pivot determinant of the generated monic raw packet
uses its computed unit. The unit search succeeds from the coefficient
word's own width and modulus bounds. -/
theorem monic_raw_packet_pivot_determinant (q D F S Q a p m l : PTm k)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D)
    (hF : Γ ⊢[PRAAx] lt F (pw q D))
    (hp : Γ ⊢[PRAAx] lt p m) (hl : Γ ⊢[PRAAx] lt l D) :
    let C := monicProductWord q D F
    let P := rawPacketFromTensor q D C S
    Γ ⊢[PRAAx] entry (residueDeterminant (modulus P) (productTable P C) (width P) (unitVector P)
      (pivotMatrix P C Q a p m) m) l ≐ entry (scaledUnit P a) l :=
  raw_packet_pivot_determinant q D (monicProductWord q D F) S Q a p m l hp hl (le_trans le_one_two hq)
    (monic_tensor_unit_search_succeeds q D F hq hD hF)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthMonicUnitReading
