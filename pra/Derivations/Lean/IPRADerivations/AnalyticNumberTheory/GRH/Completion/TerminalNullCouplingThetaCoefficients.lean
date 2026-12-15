import IPRADerivations.Algebra.FiniteAlgebra.ResidueScalarLaws
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplayScaleSum
import IPRADerivations.Algebra.FiniteSeries.CoordinateCoefficients
import IPRADerivations.Algebra.FiniteAlgebra.ResidueBasis
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaDistribute
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaWeightedFold
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaZeroProduct

/-! Interpret finite series in the packed monic residue quotient.
Opening the Theta scope selects this coefficient representation. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra

-- Keep the coordinate laws available with the packed coefficient instance.
export LeanProofs.IPRA.Algebra.FiniteAlgebra
  (add_assoc_vec add_comm_vec zero_scalar one_vec weighted_fold
   project_at project_zero project_sum project_scale basisSumBody basis_sum_at basis_sum
   empty_add_empty scalar_zero_vec scalar_sum_vec)

open HeckeColengthMonicCommutative (monic_raw_product_vector_comm)
open HeckeColengthMonicResidueRepack (monic_raw_residue_tensor_assoc)
open HeckeColengthResidueAdd (sumVector subst_sumVector)
open HeckeColengthResidueProductUnits (monic_residue_unit_square)
open HeckeColengthResidueScalar (scalar_vector_multiply)
open HeckeColengthResidueSums (scalarVector subst_scalarVector)
open HeckeColengthResidueVectorSumFold (residueVectorSumFold subst_residueVectorSumFold
  residue_vector_sum_fold_zero residue_vector_sum_fold_succ)
open TerminalRowMultiplicity (digitRows subst_digitRows)

scoped instance residueCoefficients : LeanProofs.IPRA.Algebra.FiniteSeries.Coefficients where
  coeffZero q F := digitRows q F zero
  coeffAdd := @sumVector
  coeffScale := @scalarVector
  coeffUnit q F R S := unit (monicPacket q F R S)
  coeffMul := @monicMul
  coeffPower := @monicPower
  coeffSum := @residueVectorSumFold
  subst_coeffZero σ q F := by simp only [subst_digitRows,PTm.subst_zero]
  subst_coeffAdd := @subst_sumVector
  subst_coeffScale := @subst_scalarVector
  subst_coeffUnit σ q F R S := by simp only [subst_unit,subst_monicPacket]
  subst_coeffMul := @subst_monicMul
  subst_coeffPower := @subst_monicPower
  subst_coeffSum := @subst_residueVectorSumFold
  add_assoc_vec := @add_assoc_vec
  add_comm_vec := @add_comm_vec
  zero_scalar := @zero_scalar
  mul_add_vec := @mul_add_vec
  add_mul_vec := @add_mul_vec
  scalar_add_vec := @scalar_add_vec
  empty_product := @empty_product
  zero_add_product := @zero_add_product
  empty_left_product := @empty_left_product
  empty_add_empty := @empty_add_empty
  scalar_zero_vec := @scalar_zero_vec
  scalar_sum_vec := @scalar_sum_vec
  one_product := @one_product
  coeff_sum_zero := @residue_vector_sum_fold_zero
  coeff_sum_succ := @residue_vector_sum_fold_succ
  coeff_mul_comm := @monic_raw_product_vector_comm
  coeff_mul_assoc := @monic_raw_residue_tensor_assoc
  unit_square := @monic_residue_unit_square
  coeff_power_zero := @monic_power_zero
  coeff_power_succ := @monic_power_succ
  coeff_scalar_left := @monic_scalar_left
  coeff_scalar_right := @monic_scalar_right
  scale_mul := @scalar_vector_multiply

scoped instance packetCoordinates : LeanProofs.IPRA.Algebra.FiniteSeries.CoordinateCoefficients where
  coordinate_zero _ _ := rfl
  coordinate_scale _ _ _ _ := rfl
  coordinate_add _ _ _ _ := rfl
  coordinate_sum _ _ _ _ _ := rfl

#print axioms packetCoordinates
#print axioms empty_add_empty
#print axioms scalar_zero_vec
#print axioms scalar_sum_vec
#print axioms residueCoefficients

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
