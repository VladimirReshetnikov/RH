import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplayAction

/-! The empty determinant is the full unit for every input code. -/

set_option autoImplicit false
set_option maxHeartbeats 1630000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra exports
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open HeckeColengthCarryPrefix (fixedCarryShearPrefix subst_fixedCarryShearPrefix
  monic_fixed_carry_prefix_preserves_determinant)
open HeckeColengthCarryPrefixCells (fixed_carry_shear_pivot_cell_at fixed_carry_shear_nonpivot_cell_at)
open HeckeColengthMonicTensor (monicProductWord subst_monicProductWord)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthPackedProducts (productTable subst_productTable)
open HeckeColengthRawPivotUnitReading (raw_packet_modulus_positive)
open HeckeColengthResidueAdd (sumVector subst_sumVector sum_vector_at sum_congr product_vector_add_left)
open HeckeColengthResidueAlgebra (productVector subst_productVector product_congr packed_vectors_eq_of_entries)
open HeckeColengthResidueMatrixProduct (residueMatrixProduct residueMatrixProductDims
  subst_residueMatrixProduct subst_residueMatrixProductDims)
open HeckeColengthResidueUnitDeterminant (rawPacketFromTensor subst_rawPacketFromTensor)
open HeckeColengthResidueMatrixIdentity (residueIdentity)
open HeckeColengthResidueMatrixCongruence (equalResidueMatrices equalResidueMatricesDims)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem replay_det_empty (p F S H A : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F) :
    Γ ⊢[PRAAx] liftDet p F S H A zero ≐ unit (liftPacket p F S H) := by
  refine Prf.eqTrans ?_ (replay_det_start p F S H zero hp hF)
  refine det_residue_congr _ _ _ _ _ _ (lift_positive p F S H hp) ?_
  unfold equalResidueMatrices equalResidueMatricesDims
  ipra_enter [hi]
  exact lt_irrefl zero _ (lt_of_le_of_lt (zero_le _) hi)

#print axioms replay_det_empty

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
