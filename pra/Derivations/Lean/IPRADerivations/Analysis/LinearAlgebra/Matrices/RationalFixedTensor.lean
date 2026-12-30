import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalBasisEvaluatorSelect
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTensorColumn
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRowAction

/-! # Evaluation after fixing one tensor factor

In the transpose of the map y ↦ x ⊗ y, row i contracts x against
the rows of the target table with second coordinate i. The resulting
row action uses the same first vector in every row. Its second factors
are independent of x and can be reused when x varies. -/

set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.RationalTensorColumn

open_ipra

open GaussianPolynomialDeterminantTerms (subst_cell)
open GaussianRationalRowIndependence (transpose subst_transpose)
open RationalArgmin (subst_rationalEq)
open RationalDivision (rationalEq_of_eq rationalEq_symm rationalEq_trans)
open RationalInnerInverse (nextRow_entry)
open RationalKroneckerProduct (matKron subst_matKron)
open RationalLevelPrefix (nextRow subst_nextRow)
open RationalMatrixAlgebra
open RationalMatrixTranspose (transpose_congr_matEq transpose_matMul)
open RationalMetricGraph (kron_one_left)
open RationalPositiveDefiniteInverse (stdBasisVec subst_stdBasisVec matMul_stdBasisVec_left)
open RationalRowLookup (assembleRows subst_assembleRows assembleRows_row)
open RationalRowProducts (actRows actRows_row subst_actRows sameRows matEq_of_sameRows)
open RationalSplitColumn (tensor_product)

variable {n : ℕ} {Γ : List (Fm PTm n)} {i b r A G U m k L W d : PTm n}

def fixedColumn (r b i : PTm n) := matKron (identityMat r) (stdBasisVec b i) r r b one

ipra_subst fixedColumn [subst_matKron,subst_identityMat,subst_stdBasisVec]

theorem insert_column (x r b i : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul (insert x r b) (stdBasisVec b i) (r*b) b one)
      (matMul (fixedColumn r b i) x (r*b) r one) (r*b) one := by
  have e := tensor_product (Γ := Γ) x r one b (stdBasisVec b i)
  ipra_rw [one_mul b] at e using [subst_matEq,subst_matMul]
  exact matEq_trans (matMul_congr_right _ _ _ _ (matEq_symm (kron_one_left _ _ _))) e

theorem row_by_basis (W d : PTm n) (hi : Γ ⊢[PRAAx] lt i b) :
    Γ ⊢[PRAAx] matEq (nextRow W i d)
      (matMul (transpose (stdBasisVec b i) b one) W one b d) one d := by
  unfold matEq matEqRow
  ipra_enter [ha,hj] with [hi] using [subst_cell,subst_rationalEq,subst_nextRow,
    subst_transpose,subst_stdBasisVec,subst_matMul]
  ipra_rw [Order.eq_zero_of_lt_one ha] using [subst_rationalEq,subst_cell]
  exact rationalEq_trans (rationalEq_of_eq (nextRow_entry _ _ hj))
    (rationalEq_symm (matMul_stdBasisVec_left _ _ _ _ _ hi hj))

def fixedSlice (W r b d i : PTm n) :=
  matMul (transpose (fixedColumn r b i) (r*b) r) W r (r*b) d

ipra_subst fixedSlice [subst_matMul,subst_transpose,subst_fixedColumn,PTm.subst_mul]

theorem insert_row (x r W d : PTm n) (hi : Γ ⊢[PRAAx] lt i b) :
    Γ ⊢[PRAAx] matEq (nextRow (matMul (transpose (insert x r b) (r*b) b) W b (r*b) d) i d)
      (matMul (transpose x r one) (fixedSlice W r b d i) one r d) one d := by
  have e := transpose_congr_matEq (insert_column (Γ := Γ) x r b i)
  have f := matEq_trans (matEq_symm (transpose_matMul _ _ _ _ _))
    (matEq_trans e (transpose_matMul _ _ _ _ _))
  exact ipra_chain matEq_trans [row_by_basis _ _ hi,matEq_symm (matMul_assoc _ _ _ _ _ _ _),
    matMul_congr_left _ _ _ _ f,matMul_assoc _ _ _ _ _ _ _]

def firstRows (x r b : PTm n) := assembleRows (var 1) b r (transpose x r one)

ipra_subst firstRows [subst_assembleRows,subst_transpose]

theorem firstRows_row (x r : PTm n) (hi : Γ ⊢[PRAAx] lt i b) :
    Γ ⊢[PRAAx] matEq (nextRow (firstRows x r b) i r) (transpose x r one) one r :=
  assembleRows_row (var 1) r (transpose x r one) hi

def sliceData (W r b d : PTm n) := pairT W (pairT r (pairT b d))

ipra_subst sliceData [subst_pairT]

def tensorSlices : PTm 2 :=
  let z := sndT (var 1)
  fixedSlice (fstT (var 1)) (fstT z) (fstT (sndT z)) (sndT (sndT z)) (var 0)

theorem tensorSlices_at (W r b d i : PTm n) :
    Γ ⊢[PRAAx] inst2 tensorSlices i (sliceData W r b d) ≐ fixedSlice W r b d i := by
  ipra_eval! [tensorSlices,sliceData,subst_fixedSlice]

theorem insert_action (x r b W d : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul (transpose (insert x r b) (r*b) b) W b (r*b) d)
      (actRows tensorSlices (firstRows x r b) b r d (sliceData W r b d)) b d := by
  apply matEq_of_sameRows
  unfold sameRows
  ipra_enter [hi] using [subst_matEq,subst_nextRow,subst_matMul,subst_transpose,subst_insert,
    PTm.subst_mul,subst_actRows,subst_firstRows,subst_sliceData]
  ipra_scope i sh Δ shifting [x,r,b,W,d]
  exact ipra_chain matEq_trans [insert_row x' r' W' d' hi,
    matEq_symm (matEq_matMul (firstRows_row x' r' hi) (matEq_of_eq (tensorSlices_at W' r' b' d' i))),
    matEq_symm (actRows_row tensorSlices (firstRows x' r' b') r' d' (sliceData W' r' b' d') hi)]

theorem fixed_evaluation (x : PTm n)
    (e : Γ ⊢[PRAAx] matEq (matMul (matMul (transpose A m (r*b)) G (r*b) m m) U (r*b) m k)
      (matMul W L (r*b) d k) (r*b) k) :
    Γ ⊢[PRAAx] matEq
      (matMul (matMul (transpose (matMul A (insert x r b) m (r*b) b) m b) G b m m) U b m k)
      (matMul (actRows tensorSlices (firstRows x r b) b r d (sliceData W r b d)) L b d k) b k := by
  ipra_mat_mul [transpose_matMul A (insert x r b) m (r*b) b,e,insert_action x r b W d]

#print axioms insert_column
#print axioms row_by_basis
#print axioms insert_row
#print axioms firstRows_row
#print axioms tensorSlices_at
#print axioms insert_action
#print axioms fixed_evaluation

end LeanProofs.IPRA.Analysis.RationalTensorColumn
