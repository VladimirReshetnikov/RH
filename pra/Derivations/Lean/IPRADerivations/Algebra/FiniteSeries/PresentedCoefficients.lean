import IPRADerivations.Algebra.FiniteAlgebra.Monic.MonicPresentation
import IPRADerivations.Algebra.FiniteAlgebra.ResidueScalarLaws
import IPRADerivations.Algebra.FiniteSeries.PackedMonicProjection
import IPRADerivations.Algebra.FiniteSeries.Frobenius

/-! # Finite series over any monic packet presentation

All operations are primitive recursive terms. Correctness of the packet
layout supplies the five coefficient interfaces needed by the tower.
The caller controls the scope in which to use the presentation. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteAlgebra.MonicPresentation

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open HeckeColengthMonicCommutative (monic_product_vector_comm_of_dimensions)
open HeckeColengthMonicResidueRepack (monic_residue_tensor_assoc_of_dimensions)
open HeckeColengthMonicTensor (subst_monicProductWord)
open HeckeColengthPackedMinor (modulus width unitWord)
open HeckeColengthPackedProducts (subst_productTable)
open HeckeColengthPivotMatrix (unitVector)
open HeckeColengthResidueAdd (sumVector subst_sumVector)
open HeckeColengthResidueAlgebra (subst_productVector subst_productFold product_fold_zero product_fold_succ)
open HeckeColengthResidueScalar (scalar_vector_multiply)
open HeckeColengthResidueSums (scalarVector subst_scalarVector)
open HeckeColengthResidueVectorSumFold (residueVectorSumFold subst_residueVectorSumFold
  residue_vector_sum_fold_zero residue_vector_sum_fold_succ)
open HeckeColengthSelectedDeterminant (residueWordVector)
open TerminalRowMultiplicity (digitRows subst_digitRows)

variable (M : MonicPresentation)

@[instance_reducible]
def coefficients : Coefficients where
  coeffZero q d := digitRows q d zero
  coeffAdd := @sumVector
  coeffScale := @scalarVector
  coeffUnit q d R S := unitVector (M.packet q d R S)
  coeffMul q d R S A B := M.mul q d R S A B
  coeffPower q d R S X k := M.power q d R S X k
  coeffSum := @residueVectorSumFold
  subst_coeffZero σ q d := by simp only [subst_digitRows,PTm.subst_zero]
  subst_coeffAdd := @subst_sumVector
  subst_coeffScale := @subst_scalarVector
  subst_coeffUnit σ q d R S := by
    simp only [unitVector,residueWordVector,subst_digitRows,modulus,width,unitWord,
      subst_fstT,subst_sndT,M.subst_packet]
  subst_coeffMul σ q d R S A B := by
    simp only [mul,subst_productVector,subst_productTable,subst_monicProductWord,
      modulus,width,subst_fstT,subst_sndT,M.subst_packet]
  subst_coeffPower σ q d R S X k := by
    simp only [power,subst_productFold,subst_productTable,subst_monicProductWord,
      unitVector,residueWordVector,subst_digitRows,modulus,width,unitWord,
      subst_fstT,subst_sndT,M.subst_packet]
  subst_coeffSum := @subst_residueVectorSumFold
  add_assoc_vec := @add_assoc_vec
  add_comm_vec := @add_comm_vec
  zero_scalar := @zero_scalar
  mul_add_vec q d R S A B C hq := M.mul_add q d R S A B C hq
  add_mul_vec q d R S A B C hq := M.add_mul q d R S A B C hq
  scalar_add_vec := @scalar_add_vec
  empty_product q d R S A := M.mul_zero q d R S A
  zero_add_product q d R S A B hq := M.zero_add_mul q d R S A B hq
  empty_left_product q d R S A := M.zero_mul q d R S A
  empty_add_empty := @empty_add_empty
  scalar_zero_vec := @scalar_zero_vec
  scalar_sum_vec := @scalar_sum_vec
  one_product q d R S A B hq := (one_vec _ _ _).eqTrans (M.zero_add_mul q d R S A B hq)
  coeff_sum_zero := @residue_vector_sum_fold_zero
  coeff_sum_succ := @residue_vector_sum_fold_succ
  coeff_mul_comm q d R S A B hq hd :=
    monic_product_vector_comm_of_dimensions q d R (M.packet q d R S) A B
      (M.dimensions q d R S).andE₁ (M.dimensions q d R S).andE₂ hq hd
  coeff_mul_assoc q d R S A B C hq hd hR :=
    monic_residue_tensor_assoc_of_dimensions q d R (M.packet q d R S) A B C
      (M.dimensions q d R S).andE₁ (M.dimensions q d R S).andE₂ hq hd hR
  unit_square q d R S hq hd hR :=
    MonicBasis.unit_square_of_basis q d R (M.packet q d R S) _
      (M.dimensions q d R S).andE₁ (M.dimensions q d R S).andE₂ hq hd hR (M.unit_basis q d R S hq hd hR)
  coeff_power_zero q d R S X := product_fold_zero (var 1) _ _ _ _ X
  coeff_power_succ q d R S X k := product_fold_succ (var 1) _ _ _ _ k X
  coeff_scalar_left q d R S c A B hq := M.scalar_left q d R S c A B hq
  coeff_scalar_right q d R S c A B hq hd := M.scalar_right q d R S c A B hq hd
  scale_mul := @scalar_vector_multiply

theorem coordinates : @CoordinateCoefficients M.coefficients :=
  @CoordinateCoefficients.mk M.coefficients
    (fun {_} _ _ => rfl) (fun {_} _ _ _ _ => rfl)
    (fun {_} _ _ _ _ => rfl) (fun {_} _ _ _ _ _ => rfl)

theorem modular : @ModularCoefficients M.coefficients :=
  @ModularCoefficients.mk M.coefficients (@scalar_vector_dvd)

theorem monic : @MonicCoefficients M.coefficients :=
  @MonicCoefficients.mk M.coefficients (@unit_basis M) fun {_ _} q d R S i j hq hd hR hi hj =>
    MonicBasis.basis_product_of_dimensions q d R (M.packet q d R S) i j
      (M.dimensions q d R S).andE₁ (M.dimensions q d R S).andE₂ hq hd hR hi hj

theorem packed : @PackedMonicCoefficients M.coefficients :=
  @PackedMonicCoefficients.mk M.coefficients (@read_product M)

#print axioms coefficients
#print axioms coordinates
#print axioms modular
#print axioms monic
#print axioms packed

end LeanProofs.IPRA.Algebra.FiniteAlgebra.MonicPresentation
