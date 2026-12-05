import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthResidueMatrixAssociative
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthResidueMatrixRelation
import IPRADerivations.Core.BinderTactics

/-! Contract the original edge pairing and its near inverse through
their common edge coordinates, in the monic residue basis. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthEdgePairingNearInverse

open_ipra exports
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell subst_cell)
open LeanProofs.IPRA.Analysis.GaussianRationalFiberVandermonde (table table_lookup subst_table)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthCarryCoefficientSum (dotBody dotData subst_dotData dot_body_at)
open HeckeColengthMonicCommutative (monic_raw_product_vector_comm)
open HeckeColengthMonicTensor (monicProductWord subst_monicProductWord)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthPackedProducts (productTable)
open HeckeColengthResidueAlgebra (productVector subst_productVector)
open HeckeColengthRawPivotUnitReading (raw_packet_modulus_positive)
open HeckeColengthResidueMatrixAssociative (monic_residue_matrix_product_dims_assoc_at)
open HeckeColengthResidueMatrixCongruence (equalResidueMatricesDims subst_equalResidueMatricesDims
  residue_matrix_product_dims_congr_at)
open HeckeColengthResidueMatrixProduct (residueMatrixProductDims subst_residueMatrixProductDims residue_matrix_product_dims_at)
open HeckeColengthResidueMatrixRelation (matrixEntryDimsContext shiftThree matrix_entry_dims_row_bound
  matrix_entry_dims_column_bound matrix_entry_dims_digit_bound matrix_entry_dims_hyp
  equal_residue_matrices_dims_intro equal_residue_matrices_dims_refl)
open HeckeColengthResidueUnitDeterminant (rawPacketFromTensor subst_rawPacketFromTensor)

set_option autoImplicit false
set_option maxHeartbeats 630000

variable {k : ℕ} {Γ : List (Fm PTm k)}

private def transposeBody : PTm 3 := cell (var 2) (var 1) (var 0)

def transpose (A rows cols : PTm k) : PTm k := table transposeBody cols rows A
ipra_subst transpose [subst_table]

/-- The left and right incidence terms use the original row and
column order in opposite directions. -/
private theorem transpose_at (A rows cols i j : PTm k)
    (hi : Γ ⊢[PRAAx] lt i cols) (hj : Γ ⊢[PRAAx] lt j rows) :
    Γ ⊢[PRAAx] cell (transpose A rows cols) i j ≐ cell A j i := by
  simpa only [transpose, transposeBody, subst_cell, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] using
    table_lookup transposeBody cols rows A i j hi hj

/-- Move the common edge contraction between the incidence matrices.
When the edgewise factors have been multiplied or cancelled in the
same basis, `middle` is their exact product modulo the packet modulus. -/
theorem monic_edge_pairing_near_inverse_at (q D F S Q R L K middle ambient n i j l : PTm k)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D) (hF : Γ ⊢[PRAAx] lt F (pw q D))
    (hi : Γ ⊢[PRAAx] lt i n) (hj : Γ ⊢[PRAAx] lt j n) :
    let C := monicProductWord q D F
    let P := rawPacketFromTensor q D C S
    let A := transpose Q ambient n
    let B := transpose R n ambient
    let mul := residueMatrixProductDims P C
    let Add := mul A L n ambient ambient
    let Inv := mul K B ambient ambient n
    (Γ ⊢[PRAAx] equalResidueMatricesDims (modulus P) (width P) ambient ambient
      (mul L K ambient ambient ambient) middle) →
    (Γ ⊢[PRAAx] lt l (width P)) →
    (Γ ⊢[PRAAx] entry (cell (mul Add Inv n ambient n) i j) l ≐
      entry (cell (mul A (mul middle B ambient ambient n) n ambient n) i j) l) := by
  intro C P A B mul Add Inv cancel hl
  let d := width P
  let u := modulus P
  have pos := raw_packet_modulus_positive q D C S (le_trans le_one_two hq)
  have inner : Γ ⊢[PRAAx] equalResidueMatricesDims u d ambient n
      (mul L Inv ambient ambient n) (mul middle B ambient ambient n) := by
    ipra_enter [hi', hj', hl'] with [hq, hD, hF, cancel]
      using [C, P, A, B, mul, Add, Inv, d, u, modulus, width, two, one, pw]
    exact congrAp2 remF
      ((monic_residue_matrix_product_dims_assoc_at _ _ _ _ _ _ _ _ _ _ _ _ _ _
        hq hD hF hi' hj' hl').eqSymm.eqTrans
        (residue_matrix_product_dims_congr_at _ _ _ _ _ _ _ _ _ _ _ _
          (raw_packet_modulus_positive _ _ _ _ (le_trans le_one_two hq)) hi' hj' hl' cancel
          (equal_residue_matrices_dims_refl _ _ _ _ _)))
      (.eqRefl _)
  have assoc := monic_residue_matrix_product_dims_assoc_at q D F S A L Inv n ambient ambient n
    i j l hq hD hF hi hj hl
  have replace := residue_matrix_product_dims_congr_at P C A (mul L Inv ambient ambient n)
    A (mul middle B ambient ambient n) n ambient n i j l pos hi hj hl
    (equal_residue_matrices_dims_refl u d n ambient A) inner
  exact assoc.eqTrans replace

/-- The ordinary product of the transposed incidence matrices reads
the original left-inverse product with the two output indices exchanged. -/
theorem monic_transposed_incidence_product_at (q D F S Q R ambient n i j l : PTm k)
    (hq : Γ ⊢[PRAAx] le one q) (hD : Γ ⊢[PRAAx] le one D)
    (hi : Γ ⊢[PRAAx] lt i n) (hj : Γ ⊢[PRAAx] lt j n) :
    let C := monicProductWord q D F
    let P := rawPacketFromTensor q D C S
    let mul := residueMatrixProductDims P C
    let A := transpose Q ambient n
    let B := transpose R n ambient
    (Γ ⊢[PRAAx] lt l (width P)) →
    (Γ ⊢[PRAAx] entry (cell (mul A B n ambient n) i j) l ≐
      entry (cell (mul R Q n ambient n) j i) l) := by
  intro C P mul A B hl
  have pos := raw_packet_modulus_positive q D C S hq
  refine (residue_matrix_product_dims_at P C A B n ambient n i j l hi hj hl).eqTrans
    (Prf.eqTrans ?_ (residue_matrix_product_dims_at P C R Q n ambient n j i l hj hi hl).eqSymm)
  refine rem_sum_congr dotBody dotBody (dotData P C A B i j l) (dotData P C R Q j i l) ambient
    (Common.pos_of_one_le pos) ?_
  ipra_enter [hs] with [hq, hD, hi, hj] using [C, P, mul, A, B, modulus, width]
  refine congrAp2 remF ((dot_body_at _ _ _ _ _ _ _ _).eqTrans
    ((entry_congr (Prf.eqTrans ?_ (monic_raw_product_vector_comm _ _ _ _ _ _ hq hD)) (.eqRefl _)).eqTrans
      (dot_body_at _ _ _ _ _ _ _ _).eqSymm)) (.eqRefl _)
  ipra_congr (productVector (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
    with [.eqRefl _, .eqRefl _, .eqRefl _, transpose_at _ _ _ _ _ hi hs, transpose_at _ _ _ _ _ hs hj]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthEdgePairingNearInverse
