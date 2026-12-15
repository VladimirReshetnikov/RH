import IPRADerivations.Algebra.FiniteAlgebra.Monic.MonicWordProjection
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingTwistPower

/-! # Reading the packet product by packed monic division -/

set_option autoImplicit false
set_option maxHeartbeats 1850000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
export LeanProofs.IPRA.Algebra.FiniteAlgebra (monicProductCode subst_monicProductCode)
open LeanProofs.IPRA.Algebra.FiniteAlgebra (monic_packet_product)
open HeckeColengthMonicTensor (monicProductWord subst_monicProductWord)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthPackedProducts (productTable subst_productTable)
open HeckeColengthRawPivotUnitReading (raw_packet_tensor_unit_fields)
open HeckeColengthResidueAlgebra (productVector subst_productVector)
open HeckeColengthSelectedDeterminant (residueWordVector)
open TerminalRowMultiplicity (subst_digitRows)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Read the product of arbitrary vectors by packing the two inputs separately. -/
theorem monic_mul_words (q D R S A B : PTm n) (hq : Γ ⊢[PRAAx] le two q)
    (hD : Γ ⊢[PRAAx] le one D) (hR : Γ ⊢[PRAAx] lt R (pw q D)) :
    Γ ⊢[PRAAx] monicMul q D R S A B ≐ residueWordVector q D (monicProductCode q D R A B) := by
  let P := monicPacket q D R S
  have fields := raw_packet_tensor_unit_fields (Γ := Γ) q D (monicProductWord q D R) S
  have eq : Γ ⊢[PRAAx] modulus P ≐ q := fields.andE₁
  have ed : Γ ⊢[PRAAx] width P ≐ D := fields.andE₂.andE₁
  have e := monic_packet_product P R A B (le_congr (.eqRefl _) eq.eqSymm hq)
    (le_congr (.eqRefl _) ed.eqSymm hD) (lt_congr (.eqRefl _) (congrAp2 powF ed eq).eqSymm hR)
  dsimp only at e
  ipra_rw [eq,ed] at e using [subst_productVector,subst_productTable,subst_monicProductWord,
    residueWordVector,subst_digitRows,subst_monicProductCode]
  change _ ⊢[PRAAx] productVector (modulus P) (productTable P (monicProductWord q D R))
    (width P) A B ≐ _
  ipra_rw [eq,ed] using [subst_productVector]
  exact e

#print axioms monic_mul_words

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
