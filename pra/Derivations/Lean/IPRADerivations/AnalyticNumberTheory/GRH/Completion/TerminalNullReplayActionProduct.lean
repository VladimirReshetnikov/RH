import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplayActionTerm
import IPRADerivations.Core.RewriteTactics

/-! A replayed row shear commutes with evaluation on a right
operand. The two cell formulas allow arbitrary output width. For
a square operand the action agrees with the entire shear prefix. -/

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
open HeckeColengthResidueMatrixCongruence (equalResidueMatrices equalResidueMatricesDims)
open TerminalJetResidueProducts (equalResidues)
open private equalResidueRow from
  IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthResidueMatrixCongruence

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem replay_pivot_product_at (P C g B A h r m j l : PTm n)
    (pos : Γ ⊢[PRAAx] le one (modulus P)) (hr : Γ ⊢[PRAAx] lt r h)
    (hj : Γ ⊢[PRAAx] lt j m) (hl : Γ ⊢[PRAAx] lt l (width P)) :
    Γ ⊢[PRAAx] entry (cell (residueMatrixProductDims P C
        (fixedCarryShearPrefix P C g B h r h) A h h m) r j) l ≐
      entry (cell (residueMatrixProductDims P C g A h h m) r j) l :=
  (matrix_product_dims_cell_sum_at _ _ _ _ _ _ _ _ _ _ pos hr hj hl).eqTrans
    ((entry_congr (replay_pivot_sum _ _ _ _ _ _ _ _ hr) (.eqRefl _)).eqTrans
      (matrix_product_dims_cell_sum_at _ _ _ _ _ _ _ _ _ _ pos hr hj hl).eqSymm)

theorem replay_nonpivot_product_at (q D F S g B A h r m i j l : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D)
    (hF : Γ ⊢[PRAAx] lt F (pw q D)) (hr : Γ ⊢[PRAAx] lt r h)
    (hi : Γ ⊢[PRAAx] lt i h) (hj : Γ ⊢[PRAAx] lt j m) (ne : Γ ⊢[PRAAx] neg (i ≐ r)) :
    let C := monicProductWord q D F
    let P := rawPacketFromTensor q D C S
    let M := fixedCarryShearPrefix P C g B h r h
    let W := residueMatrixProductDims P C g A h h m
    (Γ ⊢[PRAAx] lt l (width P)) →
    (Γ ⊢[PRAAx] entry (cell (residueMatrixProductDims P C M A h h m) i j) l ≐
      entry (sumVector (modulus P) (width P) (cell W i j)
        (productVector (modulus P) (productTable P C) (width P) (cell B i r) (cell W r j))) l) := by
  intro C P M W hl
  have pos := raw_packet_modulus_positive q D C S (le_trans Common.one_le_two hq)
  have front := matrix_product_dims_cell_sum_at P C g A h h m i j l pos hi hj hl
  have back := matrix_product_dims_cell_mul_left P C g A (cell B i r) h h m r j pos hr hj
  refine (matrix_product_dims_cell_sum_at _ _ _ _ _ _ _ _ _ _ pos hi hj hl).eqTrans
    ((entry_congr (replay_nonpivot_sum q D F S g B A h r i j hq hD hF hr hi ne) (.eqRefl _)).eqTrans ?_)
  refine (sum_vector_at _ _ _ _ _ hl).eqTrans (Prf.eqTrans ?_ (sum_vector_at _ _ _ _ _ hl).eqSymm)
  exact congrAp2 remF (congrAdd front.eqSymm (entry_congr back.eqSymm (.eqRefl _))) (.eqRefl _)

theorem replay_product_at (q D F S g B A h r i j l : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D)
    (hF : Γ ⊢[PRAAx] lt F (pw q D)) (hr : Γ ⊢[PRAAx] lt r h)
    (hi : Γ ⊢[PRAAx] lt i h) (hj : Γ ⊢[PRAAx] lt j h) :
    let C := monicProductWord q D F
    let P := rawPacketFromTensor q D C S
    let M := fixedCarryShearPrefix P C g B h r h
    let W := residueMatrixProduct P C g A h
    (Γ ⊢[PRAAx] lt l (width P)) →
    (Γ ⊢[PRAAx] entry (cell (residueMatrixProduct P C M A h) i j) l ≐
      entry (cell (fixedCarryShearPrefix P C W B h r h) i j) l) := by
  intro C P M W hl
  ipra_cases (eq_or_ne i r) as [eq,ne] with [hq,hD,hF,hr,hi,hj,hl]
  · have pos := raw_packet_modulus_positive q D C S (le_trans Common.one_le_two hq)
    ipra_rw [eq] using [subst_cell,subst_entry]
    exact (replay_pivot_product_at P C g B A h r h j l pos hr hj hl).eqTrans
      (entry_congr (fixed_carry_shear_pivot_cell_at P C W B h r j hr hj).eqSymm (.eqRefl _))
  · exact (replay_nonpivot_product_at q D F S g B A h r h i j l hq hD hF hr hi hj ne hl).eqTrans
      (entry_congr (fixed_carry_shear_nonpivot_cell_at P C W B h r i j hr hi hj ne).eqSymm (.eqRefl _))

theorem replay_product (q D F S g B A h r : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D)
    (hF : Γ ⊢[PRAAx] lt F (pw q D)) (hr : Γ ⊢[PRAAx] lt r h) :
    let C := monicProductWord q D F
    let P := rawPacketFromTensor q D C S
    let M := fixedCarryShearPrefix P C g B h r h
    let W := residueMatrixProduct P C g A h
    Γ ⊢[PRAAx] equalResidueMatrices (modulus P) (width P) h
      (residueMatrixProduct P C M A h) (fixedCarryShearPrefix P C W B h r h) := by
  intro C P M W
  unfold equalResidueMatrices equalResidueMatricesDims equalResidueRow equalResidues W M P C
  ipra_enter [hi,hj,hl] with [hq,hD,hF,hr] using [subst_residueMatrixProduct,subst_cell,subst_entry,
    subst_monicProductWord,subst_rawPacketFromTensor,subst_fixedCarryShearPrefix,pw]
  exact congrAp2 remF (replay_product_at _ _ _ _ _ _ _ _ _ _ _ _ hq hD hF hr hi hj hl) (.eqRefl _)

#print axioms replay_pivot_product_at
#print axioms replay_nonpivot_product_at
#print axioms replay_product_at
#print axioms replay_product

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
