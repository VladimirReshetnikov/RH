import IPRADerivations.Algebra.FiniteAlgebra.Monic.PacketUnit
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.LocalArithmetic.HeckeColengthMonicResidueRepack
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.LocalArithmetic.HeckeColengthMonicCommutative
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.LocalArithmetic.HeckeColengthMonicUnitReading

/-! Actual inverse vectors multiply in reverse order in the same
primitive-recursive monic quotient used by the determinant. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthResidueProductUnits

open_ipra exports
open HeckeColengthMonicCommutative (monic_raw_product_vector_comm)
open HeckeColengthMonicResidueRepack (monic_raw_residue_tensor_assoc)
open HeckeColengthMonicTensor (monicProductWord subst_monicProductWord)
open HeckeColengthMonicUnitReading (monic_tensor_unit_search_succeeds)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthPackedProducts (productTable subst_productTable)
open HeckeColengthPivotMatrix (unitVector)
open HeckeColengthRawPivotUnitReading (raw_packet_tensor_unit_fields raw_packet_tensor_unit_certified)
open HeckeColengthResidueAlgebra (productVector subst_productVector product_congr)
open HeckeColengthResidueUnitDeterminant (rawPacketFromTensor subst_rawPacketFromTensor)
open LeanProofs.IPRA.Algebra.FiniteAlgebra.MonicBasis (certified_unit_basis unit_square_of_basis basis)

set_option autoImplicit false
set_option maxHeartbeats 790000

variable {k : ℕ} {Γ : List (Fm PTm k)}

theorem monic_residue_unit_basis (q D F S : PTm k)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D) (hF : Γ ⊢[PRAAx] lt F (pw q D)) :
    Γ ⊢[PRAAx] unitVector (rawPacketFromTensor q D (monicProductWord q D F) S) ≐ basis q D zero := by
  let C := monicProductWord q D F
  have e := raw_packet_tensor_unit_fields (Γ := Γ) q D C S
  have cert := raw_packet_tensor_unit_certified q D C S (monic_tensor_unit_search_succeeds q D F hq hD hF)
  exact certified_unit_basis q D F _ e.andE₁ e.andE₂.andE₁ cert hq hD hF

/-- The exact searched unit in the finite monic algebra squares to itself
as a packed vector, with the matching positive modulus. -/
theorem monic_residue_unit_square (q D F S : PTm k)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D) (hF : Γ ⊢[PRAAx] lt F (pw q D)) :
    let C := monicProductWord q D F
    let P := rawPacketFromTensor q D C S
    let U := unitVector P
    Γ ⊢[PRAAx] productVector (modulus P) (productTable P C) (width P) U U ≐ U := by
  intro C P U
  have e := raw_packet_tensor_unit_fields (Γ := Γ) q D C S
  exact unit_square_of_basis q D F P U e.andE₁ e.andE₂.andE₁ hq hD hF
    (monic_residue_unit_basis q D F S hq hD hF)

#print axioms monic_residue_unit_basis
#print axioms monic_residue_unit_square

/-- The product of two given units has the explicit product of the
two given inverse vectors in reverse order. -/
theorem monic_residue_inverse_product (q D F S A B X Y : PTm k)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D) (hF : Γ ⊢[PRAAx] lt F (pw q D)) :
    let C := monicProductWord q D F
    let P := rawPacketFromTensor q D C S
    let U := unitVector P
    let mul := productVector (modulus P) (productTable P C) (width P)
    (Γ ⊢[PRAAx] mul A X ≐ U) →
    (Γ ⊢[PRAAx] mul B Y ≐ U) →
    (Γ ⊢[PRAAx] mul (mul A B) (mul Y X) ≐ U) := by
  intro C P U mul inverseA inverseB
  let Q := modulus P
  let T := productTable P C
  let d := width P
  have assoc (a b c : PTm k) : Γ ⊢[PRAAx] mul (mul a b) c ≐ mul a (mul b c) :=
    monic_raw_residue_tensor_assoc q D F S a b c hq hD hF
  have first : Γ ⊢[PRAAx] mul (mul A B) (mul Y X) ≐ mul A (mul (mul B Y) X) :=
    (assoc A B (mul Y X)).eqTrans (product_congr Q T d (.eqRefl A) (assoc B Y X).eqSymm)
  have consume : Γ ⊢[PRAAx] mul A (mul (mul B Y) X) ≐ mul A (mul U X) :=
    product_congr Q T d (.eqRefl A) (product_congr Q T d inverseB (.eqRefl X))
  have flip := monic_raw_product_vector_comm q D F S A U (le_trans le_one_two hq) hD
  have regroup : Γ ⊢[PRAAx] mul A (mul U X) ≐ mul U (mul A X) :=
    (assoc A U X).eqSymm.eqTrans ((product_congr Q T d flip (.eqRefl X)).eqTrans (assoc U A X))
  exact first.eqTrans (consume.eqTrans (regroup.eqTrans
    ((product_congr Q T d (.eqRefl U) inverseA).eqTrans (monic_residue_unit_square q D F S hq hD hF))))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthResidueProductUnits
