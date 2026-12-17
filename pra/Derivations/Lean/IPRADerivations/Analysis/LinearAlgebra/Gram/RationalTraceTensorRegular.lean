import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceTensorPair

/-! # Regular multiplication by a column in tensor coordinates -/

set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph

open_ipra

open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalRowIndependence (transpose subst_transpose transpose_lookup)
open RationalAlgebra (multiply_congr)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalDivision (rationalEq_trans rationalEq_symm rationalEq_of_eq rationalEq_multiply_congr)
open RationalFiniteSum (sum_ext termwiseEq)
open RationalKroneckerProduct (matKron subst_matKron matKron_at kron_quo_lt lt_factor_right
  transpose_matKron matMul_matKron matKron_congr_matEq)
open RationalMatrixAlgebra
open RationalStarAlgebraTraceForm (colOfMat colOfMat_at subst_colOfMat regRep regRep_at
  regRepCell subst_regRep inst2_regRepBody matMul_cell_eq_ratSum inst2_matMulSumBody)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E F h k i j r : PTm n}

theorem regular_column (E C : PTm n) (hi : Γ ⊢[PRAAx] lt i h)
    (hr : Γ ⊢[PRAAx] lt r h) (hj : Γ ⊢[PRAAx] lt j h) :
    Γ ⊢[PRAAx] rationalEq (cell (regRep E h (colOfMat C i h)) r j)
      (cell (matMul (transpose C h h) (coefficientPair E r h) h h h) i j) := by
  refine rationalEq_trans (rationalEq_of_eq (regRep_at _ _ _ _ _ hr hj))
    (rationalEq_trans ?_ (rationalEq_symm (matMul_cell_eq_ratSum _ _ h h h i j hi hj)))
  unfold regRepCell
  refine rationalEq_of_eq (sum_ext _ _ h _ _ ?_)
  unfold termwiseEq
  ipra_enter [hs] with [hi,hj] using [subst_pairT,subst_coefficientPair,subst_colOfMat,subst_transpose]
  ipra_scope s sh Δ
  have left := (colOfMat_at (sh C) (sh i) _ _ hs).eqTrans
    (transpose_lookup _ _ _ _ _ hi hs).eqSymm
  have right := (coefficientPair_at (sh E) (sh r) _ _ _ hs hj).eqSymm
  exact rationalEq_of_eq ((inst2_regRepBody _ _ _ _ _).eqTrans
    ((multiply_congr left right).eqTrans (inst2_matMulSumBody _ _ _ _ _).eqSymm))

theorem tensor_pair_at_index (E F : PTm n) (hr : Γ ⊢[PRAAx] lt r (h*k)) :
    Γ ⊢[PRAAx] matEq (coefficientPair (tensorBasis E F h k) r (h*k))
      (matKron (coefficientPair E (quo r k) h) (coefficientPair F (rem r k) k) h h k k)
      (h*k) (h*k) := by
  have qr := div_mod_at (x := r) (lt_factor_right hr)
  refine matEq_trans (matEq_of_eq ?_) (tensor_pairing E F (kron_quo_lt hr) qr.andE₂)
  ipra_rw [← qr.andE₁] using [subst_coefficientPair]

theorem tensor_regular_at (E F C D : PTm n)
    (hr : Γ ⊢[PRAAx] lt r (h*k))
    (hi : Γ ⊢[PRAAx] lt i (h*k)) (hj : Γ ⊢[PRAAx] lt j (h*k)) :
    Γ ⊢[PRAAx] rationalEq
      (cell (regRep (tensorBasis E F h k) (h*k) (colOfMat (matKron C D h h k k) i (h*k))) r j)
      (cell (matKron (regRep E h (colOfMat C (quo i k) h)) (regRep F k (colOfMat D (rem i k) k))
        h h k k) r j) := by
  have product := matEq_trans
    (matMul_congr_left (coefficientPair (tensorBasis E F h k) r (h*k)) _ _ _
      (transpose_matKron (Γ := Γ) C D h h k k))
    (matEq_trans (matMul_congr_right _ _ _ _ (tensor_pair_at_index E F hr))
      (matMul_matKron _ _ _ _ h h h k k k))
  refine rationalEq_trans (regular_column _ _ hi hr hj)
    (rationalEq_trans (matEq_at product hi hj) ?_)
  refine rationalEq_trans (rationalEq_of_eq (matKron_at _ _ _ _ _ _ _ _ hi hj))
    (rationalEq_symm (rationalEq_trans (rationalEq_of_eq (matKron_at _ _ _ _ _ _ _ _ hr hj)) ?_))
  exact rationalEq_multiply_congr
    (regular_column E C (kron_quo_lt hi) (kron_quo_lt hr) (kron_quo_lt hj))
    (regular_column F D (div_mod_at (lt_factor_right hi)).andE₂ (div_mod_at (lt_factor_right hr)).andE₂
      (div_mod_at (lt_factor_right hj)).andE₂)

theorem tensor_regular (E F C D : PTm n) (hi : Γ ⊢[PRAAx] lt i (h*k)) :
    Γ ⊢[PRAAx] matEq
      (regRep (tensorBasis E F h k) (h*k) (colOfMat (matKron C D h h k k) i (h*k)))
      (matKron (regRep E h (colOfMat C (quo i k) h)) (regRep F k (colOfMat D (rem i k) k))
        h h k k) (h*k) (h*k) := by
  unfold matEq matEqRow
  ipra_enter [hr,hj] with [hi] using [subst_rationalEq,subst_cell,subst_regRep,subst_colOfMat,
    subst_tensorBasis,subst_matKron,subst_ap2]
  exact tensor_regular_at _ _ _ _ hr hi hj

#print axioms tensor_pair_at_index
#print axioms tensor_regular
#print axioms regular_column
#print axioms tensor_regular_at

end LeanProofs.IPRA.Analysis.RationalMetricGraph
