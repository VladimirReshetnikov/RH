import IPRADerivations.Algebra.FiniteAlgebra.Monic.MonicWordProjection
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingTwistPower

/-! # Reading the packet product by packed monic division -/

set_option autoImplicit false
set_option maxHeartbeats 1850000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
export LeanProofs.IPRA.Algebra.FiniteAlgebra (monicProductCode subst_monicProductCode)
open LeanProofs.IPRA.Algebra.FiniteAlgebra (monic_product_of_dimensions)
open HeckeColengthMonicTensor (monicProductWord)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthPackedProducts (productTable)
open HeckeColengthRawPivotUnitReading (raw_packet_tensor_unit_fields)
open HeckeColengthResidueAlgebra (productVector subst_productVector)
open HeckeColengthSelectedDeterminant (residueWordVector)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Read the product of arbitrary vectors by packing the two inputs separately. -/
theorem monic_mul_words (q D R S A B : PTm n) (hq : Γ ⊢[PRAAx] le two q)
    (hD : Γ ⊢[PRAAx] le one D) (hR : Γ ⊢[PRAAx] lt R (pw q D)) :
    Γ ⊢[PRAAx] monicMul q D R S A B ≐ residueWordVector q D (monicProductCode q D R A B) := by
  let P := monicPacket q D R S
  have fields := raw_packet_tensor_unit_fields (Γ := Γ) q D (monicProductWord q D R) S
  have eq : Γ ⊢[PRAAx] modulus P ≐ q := fields.andE₁
  have ed : Γ ⊢[PRAAx] width P ≐ D := fields.andE₂.andE₁
  change _ ⊢[PRAAx] productVector (modulus P) (productTable P (monicProductWord q D R))
    (width P) A B ≐ _
  ipra_rw [eq,ed] using [subst_productVector]
  exact monic_product_of_dimensions q D R P A B eq ed hq hD hR

#print axioms monic_mul_words

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
