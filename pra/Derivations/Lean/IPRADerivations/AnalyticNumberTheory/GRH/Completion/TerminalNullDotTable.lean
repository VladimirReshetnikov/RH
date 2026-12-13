import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullDotWord
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthResidueMatrixAssociative

/-! The pairing test at the start of a block reads precisely the corresponding column of the pairing matrix. It is unaffected by the inserted identity columns. -/

set_option autoImplicit false
set_option maxHeartbeats 1660000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthMonicResidueRepack
  (packResidueVector subst_packResidueVector pack_residue_vector_lt pack_residue_vector_at)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthPackedProducts (productTable subst_productTable)
open HeckeColengthResidueAlgebra (productVector subst_productVector)
open HeckeColengthResidueAdd (sumVector subst_sumVector sum_vector_at)
open HeckeColengthCarryCoefficientSum (dotBody dotData dot_body_at carryDotSum)
open HeckeColengthResidueMatrixProduct
  (residueMatrixProductDims subst_residueMatrixProductDims residue_matrix_product_dims_at)
open HeckeColengthRawPivotUnitReading (raw_packet_tensor_unit_fields)
open TerminalJetResidueProducts (zeroCoordinates zero_coordinates_at)
open Primes (prime)
open HeckeColengthResidueAlgebra (product_congr)
open HeckeColengthResidueMatrixProduct (residueMatrixProductRect residue_matrix_product_rect_at)
open HeckeColengthResidueMatrixAssociative (monic_residue_matrix_product_dims_assoc_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def matrix (p D S A B h k m : PTm n) :=
  residueMatrixProductDims (packet p D S) (tensor p D) A B h k m
ipra_subst matrix [subst_residueMatrixProductDims,subst_packet,subst_tensor]

theorem field_matrix (p D S A B h k m i j : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hi : Γ ⊢[PRAAx] lt i h) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] fieldCell p D (matrix p D S A B h k m) i j ≐ fieldDot p D S A B k i j :=
  same_width S _ _ hp (dot_dims _ _ A B h k m i j hi hj)

private theorem column_sum (P C g Y h N i u l : PTm n) (hu : Γ ⊢[PRAAx] lt u N) :
    Γ ⊢[PRAAx] carryDotSum P C g (formTable P Y h N) h i (slot h u zero) l ≐
      carryDotSum P C g Y h i u l := by
  unfold carryDotSum
  apply sum_congr_bounded
  ipra_enter [hs] with [hu] using [HeckeColengthCarryCoefficientSum.subst_dotData,
    subst_slot,subst_formTable]
  ipra_scope s sh Δ shifting [P,C,g,Y,h,N,i,u,l]
  refine (dot_body_at P' C' g' _ i' _ s l').eqTrans ?_
  refine .eqTrans ?_ (dot_body_at P' C' g' Y' i' u' s l').eqSymm
  exact entry_congr (product_congr _ _ _ (.eqRefl _) (pairing_cell P' Y' h' N' s u' hs hu)) (.eqRefl _)

theorem read_column (P C g Y h N i u : PTm n)
    (hi : Γ ⊢[PRAAx] lt i h) (hu : Γ ⊢[PRAAx] lt u N) :
    Γ ⊢[PRAAx] agrees (width P)
      (value P C g (formTable P Y h N) h (succ h*N) i (slot h u zero))
      (cell (residueMatrixProductDims P C g Y h h N) i u) := by
  unfold agrees
  ipra_enter [hl] with [hi,hu] using [width,subst_value,subst_formTable,subst_slot,subst_cell,
    subst_residueMatrixProductDims]
  ipra_scope l sh Δ shifting [P,C,g,Y,h,N,i,u]
  have hj := slot_lt h' N' u' zero hu (Common.one_le_succ h')
  exact (residue_matrix_product_rect_at P' C' g' _ h' _ i' _ l hi hj hl).eqTrans
    ((congrAp2 remF (column_sum P' C' g' Y' h' N' i' u' l hu) (.eqRefl _)).eqTrans
      (residue_matrix_product_rect_at P' C' g' Y' h' N' i' u' l hi hu hl).eqSymm)

theorem field_column_zero (p D S g Y h N i u : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hi : Γ ⊢[PRAAx] lt i h) (hu : Γ ⊢[PRAAx] lt u N) :
    let P := packet p D S
    (Γ ⊢[PRAAx] nullAt P (tensor p D) g (formTable P Y h N) h N i u zero) →
    (Γ ⊢[PRAAx] fieldCell p D (matrix p D S g Y h h N) i u ≐ zero) := by
  intro P z
  exact (same_width S _ _ hp (read_column P (tensor p D) g Y h N i u hi hu)).eqSymm.eqTrans
    (zero_width S _ hp z)

#print axioms field_matrix
#print axioms read_column
#print axioms field_column_zero

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
