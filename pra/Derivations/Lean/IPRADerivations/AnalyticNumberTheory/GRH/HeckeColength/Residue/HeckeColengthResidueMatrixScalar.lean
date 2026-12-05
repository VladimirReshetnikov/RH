import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthResidueMatrixProduct
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthResidueScalar
import IPRADerivations.Core.BinderTactics

/-! Fixed scalars commute with the literal rectangular residue product. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthResidueMatrixScalar

open_ipra exports
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell subst_cell)
open LeanProofs.IPRA.Analysis.GaussianRationalFiberVandermonde (table table_lookup subst_table)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthCarryCoefficientSum (carryDotSum dotBody dotData subst_dotData dot_body_at)
open HeckeColengthMonicTensor (monicProductWord subst_monicProductWord)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthPackedProducts (productTable)
open HeckeColengthRawPivotUnitReading (raw_packet_modulus_positive)
open HeckeColengthResidueAlgebra (productVector subst_productVector)
open HeckeColengthResidueMatrixProduct (residueMatrixProductDims residue_matrix_product_dims_at)
open HeckeColengthResidueScalar (product_vector_scale_left monic_product_vector_scale_right)
open HeckeColengthResidueSums (scalarVector subst_scalarVector scalar_vector_at)
open HeckeColengthResidueUnitDeterminant (rawPacketFromTensor subst_rawPacketFromTensor)
open TerminalJetResidueProducts (rem_sum_factor)

set_option autoImplicit false
set_option maxHeartbeats 540000

variable {k : ℕ} {Γ : List (Fm PTm k)}

private def scaleMatrixBody : PTm 3 :=
  let P := fstT (var 2)
  let x := sndT (var 2)
  scalarVector (modulus P) (width P) (fstT x) (cell (sndT x) (var 0) (var 1))

/-- Scale a packed residue matrix without changing either coordinate order. -/
def residueMatrixScale (P a A rows cols : PTm k) : PTm k :=
  table scaleMatrixBody rows cols (pairT P (pairT a A))
ipra_subst residueMatrixScale [subst_table, subst_pairT]

theorem residue_matrix_scale_cell_at (P a A rows cols i j : PTm k)
    (hi : Γ ⊢[PRAAx] lt i rows) (hj : Γ ⊢[PRAAx] lt j cols) :
    Γ ⊢[PRAAx] cell (residueMatrixScale P a A rows cols) i j ≐
      scalarVector (modulus P) (width P) a (cell A i j) := by
  refine (table_lookup scaleMatrixBody rows cols (pairT P (pairT a A)) i j hi hj).eqTrans ?_
  simp only [scaleMatrixBody, subst_scalarVector, subst_cell, modulus, width, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  have Pread := fst_pair (Γ := Γ) P (pairT a A)
  have xread := snd_pair (Γ := Γ) P (pairT a A)
  have aread := xread.fstE
  have Aread := xread.sndE
  ipra_congr (scalarVector (modulus (var 0)) (width (var 0)) (var 1) (cell (var 2) (var 3) (var 4)) : PTm 5)
    with [Pread, aread, Aread, .eqRefl i, .eqRefl j] using [modulus, width, subst_fstT, subst_sndT]

private theorem product_vector_congr (r T d a a' b b' : PTm k)
    (ha : Γ ⊢[PRAAx] a ≐ a') (hb : Γ ⊢[PRAAx] b ≐ b') :
    Γ ⊢[PRAAx] productVector r T d a b ≐ productVector r T d a' b' := by
  ipra_congr (productVector (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
    with [.eqRefl r, .eqRefl T, .eqRefl d, ha, hb]

/-- Push the exact scalar on the right-hand matrix through the complete
inner-index sum. Width, row and column bounds stay independent. -/
theorem monic_residue_matrix_product_scale_right_at (q D F S A B a m n o i j l : PTm k)
    (hq : Γ ⊢[PRAAx] le one q) (hD : Γ ⊢[PRAAx] le one D)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j o) :
    let C := monicProductWord q D F
    let P := rawPacketFromTensor q D C S
    let Bscaled := residueMatrixScale P a B n o
    let mul := residueMatrixProductDims P C
    (Γ ⊢[PRAAx] lt l (width P)) →
    (Γ ⊢[PRAAx] entry (cell (mul A Bscaled m n o) i j) l ≐
      rem (a * entry (cell (mul A B m n o) i j) l) (modulus P)) := by
  intro C P Bscaled mul hl
  let r := modulus P
  let d := width P
  have pos := raw_packet_modulus_positive q D C S hq
  have redraw : Γ ⊢[PRAAx] rem (carryDotSum P C A Bscaled n i j l) r ≐
      rem (a * carryDotSum P C A B n i j l) r := by
    refine rem_sum_factor dotBody dotBody n r a (dotData P C A Bscaled i j l) (dotData P C A B i j l) pos ?_
    ipra_enter [live] with [hq, hD, hj, hl] using [C, P, Bscaled, r, d, modulus, width]
    exact rem_eq_of_eq_rem (Common.pos_of_one_le (raw_packet_modulus_positive _ _ _ _ hq))
      (((dot_body_at _ _ _ _ _ _ (var 0) _).eqTrans
        ((entry_congr ((product_vector_congr _ _ _ _ _ _ _ (.eqRefl _)
          (residue_matrix_scale_cell_at _ _ _ _ _ (var 0) _ live hj)).eqTrans
          (monic_product_vector_scale_right _ _ _ _ _ _ _ hq hD)) (.eqRefl _)).eqTrans
          (scalar_vector_at _ _ _ _ _ hl))).eqTrans
        (congrAp2 remF (congrMul (.eqRefl _) (dot_body_at _ _ _ _ _ _ (var 0) _).eqSymm) (.eqRefl _)))
  have aRead := residue_matrix_product_dims_at P C A Bscaled m n o i j l hi hj hl
  have bRead := residue_matrix_product_dims_at P C A B m n o i j l hi hj hl
  have reduced := rem_mul_congr (Common.pos_of_one_le pos) (.eqRefl (rem a r))
    ((congrAp2 remF bRead (.eqRefl r)).eqTrans (rem_rem' _ (Common.pos_of_one_le pos)))
  exact aRead.eqTrans (redraw.eqTrans reduced.eqSymm)

/-- Push a fixed scalar on the left-hand matrix through the complete
inner-index sum in the original packed residue basis. -/
theorem residue_matrix_product_scale_left_at (P C A B a m n o i j l : PTm k)
    (hq : Γ ⊢[PRAAx] le one (modulus P))
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j o) (hl : Γ ⊢[PRAAx] lt l (width P)) :
    let Ascaled := residueMatrixScale P a A m n
    let mul := residueMatrixProductDims P C
    Γ ⊢[PRAAx] entry (cell (mul Ascaled B m n o) i j) l ≐
      rem (a * entry (cell (mul A B m n o) i j) l) (modulus P) := by
  intro Ascaled mul
  let r := modulus P
  let d := width P
  have redraw : Γ ⊢[PRAAx] rem (carryDotSum P C Ascaled B n i j l) r ≐
      rem (a * carryDotSum P C A B n i j l) r := by
    refine rem_sum_factor dotBody dotBody n r a (dotData P C Ascaled B i j l) (dotData P C A B i j l) hq ?_
    ipra_enter [live] with [hq, hi, hl] using [Ascaled, r, d, modulus, width]
    exact rem_eq_of_eq_rem (Common.pos_of_one_le hq)
      (((dot_body_at _ _ _ _ _ _ (var 0) _).eqTrans
        ((entry_congr ((product_vector_congr _ _ _ _ _ _ _
          (residue_matrix_scale_cell_at _ _ _ _ _ _ (var 0) hi live) (.eqRefl _)).eqTrans
          (product_vector_scale_left _ _ _ _ _ _ hq)) (.eqRefl _)).eqTrans
          (scalar_vector_at _ _ _ _ _ hl))).eqTrans
        (congrAp2 remF (congrMul (.eqRefl _) (dot_body_at _ _ _ _ _ _ (var 0) _).eqSymm) (.eqRefl _)))
  have aRead := residue_matrix_product_dims_at P C Ascaled B m n o i j l hi hj hl
  have bRead := residue_matrix_product_dims_at P C A B m n o i j l hi hj hl
  have reduced := rem_mul_congr (Common.pos_of_one_le hq) (.eqRefl (rem a r))
    ((congrAp2 remF bRead (.eqRefl r)).eqTrans (rem_rem' _ (Common.pos_of_one_le hq)))
  exact aRead.eqTrans (redraw.eqTrans reduced.eqSymm)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthResidueMatrixScalar
