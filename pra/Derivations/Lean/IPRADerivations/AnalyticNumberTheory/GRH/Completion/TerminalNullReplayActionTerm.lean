import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplayActionFold

/-! In every term of a dot product, a fixed shear of g adds the
same prescribed coefficient times the pivot summand. No new
quotient is selected at the higher modulus. -/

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
open HeckeColengthCarryCoefficientSum
  (dotData subst_dotData dotVectorBody dot_vector_body_at)
open HeckeColengthMonicResidueRepack (monic_raw_residue_tensor_assoc)
open HeckeColengthResidueMatrixProductFold (matrixCellSum subst_matrixCellSum
  matrix_product_dims_cell_sum_at matrix_product_dims_cell_mul_left)
open HeckeColengthResidueVectorSumFold (residueVectorSumFold subst_residueVectorSumFold
  leftMultiplySummand leftMultiplyData subst_leftMultiplyData left_multiply_summand_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem replay_pivot_sum (P C g B A h r j : PTm n) (hr : Γ ⊢[PRAAx] lt r h) :
    Γ ⊢[PRAAx] matrixCellSum P C (fixedCarryShearPrefix P C g B h r h) A h r j ≐
      matrixCellSum P C g A h r j := by
  refine replay_fold_congr _ _ _ _ _ _ ?_
  ipra_enter [hk] with [hr] using [subst_dotData,subst_fixedCarryShearPrefix]
  refine (dot_vector_body_at _ _ _ _ _ _ _ _).eqTrans ?_
  exact (product_congr _ _ _ (fixed_carry_shear_pivot_cell_at _ _ _ _ _ _ _ hr hk) (.eqRefl _)).eqTrans
    (dot_vector_body_at _ _ _ _ _ _ _ _).eqSymm

theorem replay_nonpivot_term (q D F S g B A h r i j k : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D)
    (hF : Γ ⊢[PRAAx] lt F (pw q D)) (hr : Γ ⊢[PRAAx] lt r h)
    (hi : Γ ⊢[PRAAx] lt i h) (hk : Γ ⊢[PRAAx] lt k h)
    (ne : Γ ⊢[PRAAx] neg (i ≐ r)) :
    let C := monicProductWord q D F
    let P := rawPacketFromTensor q D C S
    let M := fixedCarryShearPrefix P C g B h r h
    Γ ⊢[PRAAx] inst2 dotVectorBody k (dotData P C M A i j zero) ≐
      sumVector (modulus P) (width P) (inst2 dotVectorBody k (dotData P C g A i j zero))
        (inst2 (leftMultiplySummand dotVectorBody) k
          (leftMultiplyData (modulus P) (productTable P C) (width P)
            (cell B i r) (dotData P C g A r j zero))) := by
  intro C P M
  have pos := raw_packet_modulus_positive q D C S (le_trans Common.one_le_two hq)
  have read := fixed_carry_shear_nonpivot_cell_at P C g B h r i k hr hi hk ne
  refine (dot_vector_body_at _ _ _ _ _ _ _ _).eqTrans
    ((product_congr _ _ _ read (.eqRefl _)).eqTrans ?_)
  refine (product_vector_add_left _ _ _ _ _ _ pos).eqTrans
    (sum_congr _ _ (dot_vector_body_at _ _ _ _ _ _ _ _).eqSymm ?_)
  refine (monic_raw_residue_tensor_assoc q D F S _ _ _ hq hD hF).eqTrans ?_
  exact ((left_multiply_summand_at _ _ _ _ _ _ _).eqTrans
    (product_congr _ _ _ (.eqRefl _) (dot_vector_body_at _ _ _ _ _ _ _ _))).eqSymm

theorem replay_nonpivot_sum (q D F S g B A h r i j : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D)
    (hF : Γ ⊢[PRAAx] lt F (pw q D)) (hr : Γ ⊢[PRAAx] lt r h)
    (hi : Γ ⊢[PRAAx] lt i h) (ne : Γ ⊢[PRAAx] neg (i ≐ r)) :
    let C := monicProductWord q D F
    let P := rawPacketFromTensor q D C S
    let M := fixedCarryShearPrefix P C g B h r h
    Γ ⊢[PRAAx] matrixCellSum P C M A h i j ≐
      sumVector (modulus P) (width P) (matrixCellSum P C g A h i j)
        (residueVectorSumFold (leftMultiplySummand dotVectorBody) (modulus P) (width P) h
          (leftMultiplyData (modulus P) (productTable P C) (width P)
            (cell B i r) (dotData P C g A r j zero))) := by
  intro C P M
  have pos := raw_packet_modulus_positive q D C S (le_trans Common.one_le_two hq)
  refine replay_fold_add _ _ _ _ _ _ _ _ _ pos ?_
  unfold M P C
  ipra_enter [hk] with [hq,hD,hF,hr,hi,ne] using [subst_dotData,subst_fixedCarryShearPrefix,
    subst_leftMultiplyData,subst_productTable,subst_cell,modulus,width,subst_rawPacketFromTensor,
    subst_monicProductWord,pw]
  exact replay_nonpivot_term _ _ _ _ _ _ _ _ _ _ _ _ hq hD hF hr hi hk ne

#print axioms replay_pivot_sum
#print axioms replay_nonpivot_term
#print axioms replay_nonpivot_sum

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
