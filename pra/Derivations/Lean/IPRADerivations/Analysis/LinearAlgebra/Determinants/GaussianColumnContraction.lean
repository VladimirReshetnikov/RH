import IPRADerivations.Analysis.LinearAlgebra.Determinants.GaussianColumnLinearity

/-! # Inserting a matrix product into one column

Replacing column j of A by column j of A B multiplies the determinant
by the j-th diagonal entry of B. Summing the replacements therefore
multiplies the determinant by the trace. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 14000

namespace LeanProofs.IPRA.Analysis.GaussianColumnLinearity

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence sequence_decode)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalHorner (qmul)
open GaussianRationalMatrixFiniteSums (matrixProduct scalarDot product_lookup scalar_body_at)
open GaussianRationalRowElimination (rowDot dot_body_at)
open GaussianRationalSyntheticCoefficientValues (qmul_recode_right)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalValueEquality (valueEqual value_equal_of_code recode_equal_iff)
open GaussianScalarColumnReplacement (replaced subst_replaced)
open GaussianScalarDeterminant (scalarDet scalar_det_congr scalarCellsEqual scalarRowEqual)
open GaussianTranslatedNonconstant (recode_congr recode_eq recode_canonical)

variable {n : ℕ} {Γ : List (Fm PTm n)} {m s i j : PTm n}

private def colBody : PTm 2 := cell (fstT (var 1)) (var 0) (sndT (var 1))
def col (B m s : PTm n) := sequence colBody m (pairT B s)
ipra_subst col

theorem col_at (B s : PTm n) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] entry (col B m s) i ≐ cell B i s := by
  refine (sequence_decode colBody hi).eqTrans ?_
  ipra_eval [colBody]

theorem col_mul (A B s : PTm n) (hi : Γ ⊢[PRAAx] lt i m) (hs : Γ ⊢[PRAAx] lt s m) :
    Γ ⊢[PRAAx] cell (matrixProduct A B m) i s ≐ rowDot A m (col B m s) i := by
  refine (product_lookup _ _ _ _ _ hi hs).eqTrans ?_
  unfold scalarDot rowDot
  ipra_qsum_congr [hj] using [subst_col]
  exact (scalar_body_at _ _ _ _ _).eqTrans
    ((qmul_congr (.eqRefl _) (col_at _ _ hj).eqSymm).eqTrans (dot_body_at _ _ _ _).eqSymm)

private theorem agree (A B : PTm n) (hs : Γ ⊢[PRAAx] lt s m)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] valueEqual (cell (insertColumn A (matrixProduct A B m) m s) i j)
      (cell (replaced A (col B m s) m s) i j) := by
  ipra_cases (eq_or_ne j s) as [eq,ne] with [hs,hi,hj]
  · apply value_equal_of_code
    ipra_rw [eq] using [subst_cell]
    exact (selected _ _ hi hs).eqTrans ((col_mul A B s hi hs).eqTrans
      (GaussianScalarColumnReplacement.selected _ _ _ _ _ hs hi).eqSymm)
  · apply (recode_equal_iff _ _).iffMp
    exact (recode_congr (unchanged _ _ hi hj ne)).eqTrans
      ((recode_eq _ (recode_canonical _)).eqSymm.eqTrans
        (recode_congr (GaussianScalarColumnReplacement.unchanged _ _ _ _ _ _ hi hj ne).eqSymm))

theorem determinant_product_column (A B : PTm n) (hs : Γ ⊢[PRAAx] lt s m) :
    Γ ⊢[PRAAx] scalarDet (insertColumn A (matrixProduct A B m) m s) m ≐
      qmul (scalarDet A m) (cell B s s) := by
  refine (scalar_det_congr _ (replaced A (col B m s) m s) m ?_).eqTrans
    ((GaussianScalarColumnReplacement.determinant _ _ _ _ hs).eqTrans
      ((qmul_recode_right _ _).eqTrans (qmul_congr (.eqRefl _) (col_at B s hs))))
  unfold scalarCellsEqual scalarRowEqual
  ipra_enter [hi,hj] with [hs] using [subst_insertColumn,subst_col,subst_replaced,
    GaussianRationalMatrixFiniteSums.subst_matrixProduct]
  exact agree _ _ hs hi hj

#print axioms col_at
#print axioms col_mul
#print axioms determinant_product_column

end LeanProofs.IPRA.Analysis.GaussianColumnLinearity
