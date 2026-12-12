import IPRADerivations.Analysis.LinearAlgebra.Determinants.GaussianScalarDeterminantRowRank
import IPRADerivations.Analysis.RationalArithmetic.Spans.RankAndAnnihilators.GaussianRationalRightMapComposition
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.QSumTactics
import IPRADerivations.Core.LogicTactics

/-! Entrywise identities for the actual stored square matrix product. -/

set_option autoImplicit false
set_option maxHeartbeats 170000

namespace LeanProofs.IPRA.Analysis.GaussianRationalSquareProduct

open_ipra
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (delta subst_delta)
open GaussianRationalFiniteSum (sum)
open GaussianRationalHorner (qmul)
open GaussianRationalMatrixFiniteSums (matrixProduct subst_matrixProduct product_lookup scalarDot scalar_body_at subst_scalarData)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalRightMapRank (rightMap subst_rightMap right_map_cell)
open GaussianRationalRightMapComposition (right_map_assoc_at)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianScalarIdentityDeterminant (identityEntries subst_identityEntries identity_entry_at)
open GaussianTranslatedNonconstant (recode)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def rowEqual (A B m i : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift m) ⟶ cell (Syn.shift A) (Syn.shift i) (var 0) ≐ cell (Syn.shift B) (Syn.shift i) (var 0))
def cellsEqual (A B m : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift m) ⟶ rowEqual (Syn.shift A) (Syn.shift B) (Syn.shift m) (var 0))

ipra_subst rowEqual [Syn.subst_shift,Syn.shift_subst,subst_cell]
ipra_subst cellsEqual [Syn.subst_shift,Syn.shift_subst,subst_rowEqual]

theorem cell_equal_at (A B m i j : PTm n) (h : Γ ⊢[PRAAx] cellsEqual A B m)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell A i j ≐ cell B i j := by
  have r : Γ ⊢[PRAAx] rowEqual A B m i := by ipra_elim h at i with [hi] using [cellsEqual]
  ipra_elim r at j with [hj] using [rowEqual]

theorem product_congr_at (A B C D m i j : PTm n)
    (left : Γ ⊢[PRAAx] cellsEqual A C m) (right : Γ ⊢[PRAAx] cellsEqual B D m)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell (matrixProduct A B m) i j ≐ cell (matrixProduct C D m) i j := by
  refine (product_lookup A B m i j hi hj).eqTrans
    (Prf.eqTrans ?_ (product_lookup C D m i j hi hj).eqSymm)
  ipra_qsum_congr [hk] with [left,right,hi,hj] using [scalarDot,subst_scalarData,subst_cellsEqual]
  ipra_scope k sh Δ
  exact (scalar_body_at (sh A) (sh B) (sh i) (sh j) k).eqTrans
    ((qmul_congr (cell_equal_at (sh A) (sh C) (sh m) (sh i) k left hi hk)
      (cell_equal_at (sh B) (sh D) (sh m) k (sh j) right hk hj)).eqTrans
        (scalar_body_at (sh C) (sh D) (sh i) (sh j) k).eqSymm)

theorem cells_refl (A m : PTm n) : Γ ⊢[PRAAx] cellsEqual A A m := by
  ipra_enter [_hi,_hj] using [cellsEqual,rowEqual,subst_cell]
  exact .eqRefl _

theorem cells_right_map (A B m : PTm n) :
    Γ ⊢[PRAAx] cellsEqual (matrixProduct A B m) (rightMap A B m m m) m := by
  ipra_enter [hi,hj] using [cellsEqual,rowEqual,subst_cell,subst_matrixProduct,subst_rightMap]
  ipra_scope [i,j] sh Δ
  exact (product_lookup (sh A) (sh B) (sh m) i j hi hj).eqTrans
    (right_map_cell (sh A) (sh B) (sh m) (sh m) (sh m) i j hi hj).eqSymm

theorem associative_at (A B C m i j : PTm n) (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell (matrixProduct (matrixProduct A B m) C m) i j ≐
      cell (matrixProduct A (matrixProduct B C m) m) i j := by
  let X := rightMap A B m m m
  let Y := rightMap B C m m m
  have a := product_congr_at (matrixProduct A B m) C X C m i j (cells_right_map _ _ _) (cells_refl _ _) hi hj
  have b := product_congr_at A (matrixProduct B C m) A Y m i j (cells_refl _ _) (cells_right_map _ _ _) hi hj
  have l := cell_equal_at (matrixProduct X C m) (rightMap X C m m m) m i j (cells_right_map _ _ _) hi hj
  have r := cell_equal_at (matrixProduct A Y m) (rightMap A Y m m m) m i j (cells_right_map _ _ _) hi hj
  exact a.eqTrans (l.eqTrans ((right_map_assoc_at A B C m m m m i j hi hj).eqTrans (r.eqSymm.eqTrans b.eqSymm)))

private def rowBody : PTm 2 := cell (fstT (var 1)) (sndT (var 1)) (var 0)
private def columnBody : PTm 2 := cell (fstT (var 1)) (var 0) (sndT (var 1))

private theorem row_at (A i k : PTm n) : Γ ⊢[PRAAx] inst2 rowBody k (pairT A i) ≐ cell A i k := by
  simp only [rowBody,inst2,subst_cell,subst_fstT,subst_sndT,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_congr (cell (var 0) (var 1) (var 2) : PTm 3)
    with [fst_pair _ _,snd_pair _ _,.eqRefl _] using [subst_cell]

private theorem column_at (A k j : PTm n) : Γ ⊢[PRAAx] inst2 columnBody k (pairT A j) ≐ cell A k j := by
  simp only [columnBody,inst2,subst_cell,subst_fstT,subst_sndT,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_congr (cell (var 0) (var 1) (var 2) : PTm 3)
    with [fst_pair _ _,.eqRefl _,snd_pair _ _] using [subst_cell]

theorem identity_left_at (I A m i j : PTm n) (id : Γ ⊢[PRAAx] identityEntries I m)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell (matrixProduct I A m) i j ≐ recode (cell A i j) := by
  have split : Γ ⊢[PRAAx] scalarDot I A m i j ≐ GaussianRationalMatrixFiniteSums.deltaSum columnBody m i (pairT A j) := by
    ipra_qsum_congr [hk] with [id,hi] using [scalarDot,subst_scalarData,GaussianRationalMatrixFiniteSums.deltaSum,subst_identityEntries]
    ipra_scope k sh Δ
    exact (scalar_body_at (sh I) (sh A) (sh i) (sh j) k).eqTrans
      (qmul_congr (identity_entry_at (sh I) (sh m) (sh i) k id hi hk) (column_at (sh A) k (sh j)).eqSymm)
  exact (product_lookup I A m i j hi hj).eqTrans (split.eqTrans
    ((GaussianRationalMatrixFiniteSums.sum_delta columnBody m i (pairT A j) hi).eqTrans
      (GaussianTranslatedNonconstant.recode_congr (column_at A i j))))

theorem identity_right_at (A I m i j : PTm n) (id : Γ ⊢[PRAAx] identityEntries I m)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell (matrixProduct A I m) i j ≐ recode (cell A i j) := by
  have split : Γ ⊢[PRAAx] scalarDot A I m i j ≐ GaussianRationalMatrixFiniteSums.deltaSum rowBody m j (pairT A i) := by
    ipra_qsum_congr [hk] with [id,hj] using [scalarDot,subst_scalarData,GaussianRationalMatrixFiniteSums.deltaSum,subst_identityEntries]
    ipra_scope k sh Δ
    have d := (identity_entry_at (sh I) (sh m) k (sh j) id hk hj).eqTrans (GaussianScalarDeterminantRowRank.swap_delta k (sh j))
    exact (scalar_body_at (sh A) (sh I) (sh i) (sh j) k).eqTrans
      ((qmul_commutative _ _).eqTrans (qmul_congr d (row_at (sh A) (sh i) k).eqSymm))
  exact (product_lookup A I m i j hi hj).eqTrans (split.eqTrans
    ((GaussianRationalMatrixFiniteSums.sum_delta rowBody m j (pairT A i) hj).eqTrans
      (GaussianTranslatedNonconstant.recode_congr (row_at A i j))))

#print axioms associative_at
#print axioms identity_left_at
#print axioms identity_right_at

end LeanProofs.IPRA.Analysis.GaussianRationalSquareProduct
