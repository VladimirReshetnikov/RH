import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalKroneckerProduct
import IPRADerivations.Analysis.LinearAlgebra.Matrices.TableLookupTactic

/-! # Moving an operator across the vectorized identity

The column of the identity in tensor order detects every matrix
entry. Acting on the second factor by the transpose has the same
effect as acting on the first by the original matrix. -/

set_option autoImplicit false
set_option maxHeartbeats 920000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.Analysis.RationalIdentityVector

open_ipra
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table subst_table)
open GaussianRationalRowIndependence (transpose subst_transpose transpose_lookup)
open RationalAlgebra (multiply_congr)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalArithmetic (multiply subst_multiply)
open RationalBlockTriangular (zeroMat subst_zeroMat zeroMat_at)
open RationalDivision (rationalEq_of_eq rationalEq_trans rationalEq_symm
  rationalEq_multiply_one_left rationalEq_multiply_one_right multiply_eq_zero_left
  multiply_eq_zero_right)
open RationalGaussianEmbedding (scalarZero scalarOne subst_scalarZero)
open RationalKroneckerProduct (matKron subst_matKron matKron_read kron_lt_mul kron_quo_lt
  lt_factor_right)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {A M m r s k i j : PTm n}

private def body : PTm 3 :=
  cell (identityMat (var 2)) (quo (var 0) (var 2)) (rem (var 0) (var 2))

def vec (m : PTm n) := table body (m*m) one m

ipra_subst vec [subst_table]

theorem vec_at (hk : Γ ⊢[PRAAx] lt k (m*m)) :
    Γ ⊢[PRAAx] cell (vec m) k zero ≐ cell (identityMat m) (quo k m) (rem k m) := by
  ipra_table hk (le_refl one) [body,subst_cell,subst_identityMat,quo,rem]

theorem vec_diag (hs : Γ ⊢[PRAAx] lt s m) :
    Γ ⊢[PRAAx] cell (vec m) (m*s+s) zero ≐ scalarOne := by
  have hk := kron_lt_mul hs hs
  have qr := div_mod_unique_at (lt_factor_right hk) (.eqRefl (m*s+s)) hs
  exact (vec_at hk).eqTrans ((cell_congr (.eqRefl _) qr.andE₁ qr.andE₂).eqTrans
    (identityMat_diag m s s hs hs (.eqRefl _)))

/-- Row r of M has only one possible nonzero entry among its diagonal addresses. -/
def isolated (M r m s : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift m) ⟶ neg (Syn.shift s ≐ var 0) ⟶
    cell (Syn.shift M) (Syn.shift r) (Syn.shift m * var 0 + var 0) ≐ scalarZero)

ipra_subst isolated [Syn.shift_subst,Syn.subst_shift,subst_cell,subst_scalarZero]

private theorem off (h : Γ ⊢[PRAAx] isolated M r m s)
    (hk : Γ ⊢[PRAAx] lt k (m*m)) (hne : Γ ⊢[PRAAx] neg (k ≐ m*s+s)) :
    Γ ⊢[PRAAx] multiply (cell M r k) (cell (vec m) k zero) ≐ scalarZero := by
  have dm := div_mod_at (x := k) (lt_factor_right hk)
  have hq := kron_quo_lt hk
  have z : Γ ⊢[PRAAx] neg (s ≐ quo k m) ⟶ cell M r (m*quo k m + quo k m) ≐ scalarZero := by
    ipra_elim h at (quo k m) with [hq] using [isolated,subst_cell,subst_scalarZero]
  refine .orE (eq_or_ne (quo k m) (rem k m)) ?_ ?_
  · have e : ((quo k m ≐ rem k m) :: Γ) ⊢[PRAAx] k ≐ m*quo k m + quo k m :=
      dm.andE₁.wk.eqTrans (congrAdd (.eqRefl _) Prf.hyp0.eqSymm)
    have ne : ((quo k m ≐ rem k m) :: Γ) ⊢[PRAAx] neg (s ≐ quo k m) :=
      .impI (hne.wk.wk.impE (e.wk.eqTrans
        (congrAdd (congrMul (.eqRefl m) Prf.hyp0.eqSymm) Prf.hyp0.eqSymm)))
    exact multiply_eq_zero_left (rationalEq_of_eq
      ((cell_congr (.eqRefl M) (.eqRefl r) e).eqTrans (z.wk.impE ne)))
  · exact multiply_eq_zero_right (rationalEq_of_eq
      ((vec_at hk.wk).eqTrans (identityMat_off _ _ _ hq.wk dm.andE₂.wk Prf.hyp0)))

theorem mul_vec_at {a : PTm n} (hr : Γ ⊢[PRAAx] lt r a) (hs : Γ ⊢[PRAAx] lt s m)
    (h : Γ ⊢[PRAAx] isolated M r m s) :
    Γ ⊢[PRAAx] rationalEq (cell (matMul M (vec m) a (m*m) one) r zero) (cell M r (m*s+s)) := by
  have h1 : Γ ⊢[PRAAx] lt zero one := le_refl one
  refine rationalEq_trans (rationalEq_of_eq ((matMul_cell_single hr h1 (kron_lt_mul hs hs) ?_).eqTrans
    (multiply_congr (.eqRefl _) (vec_diag hs)))) (rationalEq_multiply_one_right _)
  ipra_enter [hk,ne] with [h] using [subst_isolated,subst_cell,subst_multiply,subst_vec,subst_scalarZero]
  exact off h hk ne

theorem left_at (A : PTm n) (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] rationalEq
      (cell (matMul (matKron A (identityMat m) m m m m) (vec m) (m*m) (m*m) one) (i*m+j) zero)
      (cell A i j) := by
  ipra_rw [mul_comm i m] using [subst_rationalEq,subst_cell]
  refine rationalEq_trans (mul_vec_at (kron_lt_mul hi hj) hj ?_)
    (rationalEq_trans (rationalEq_of_eq ((matKron_read _ _ _ _ _ _ _ _ _ _ hi hj hj hj).eqTrans
      (multiply_congr (.eqRefl _) (identityMat_diag _ _ _ hj hj (.eqRefl _)))))
      (rationalEq_multiply_one_right _))
  unfold isolated
  ipra_enter [hk,ne] with [hi,hj] using [subst_cell,subst_matKron,subst_identityMat,subst_scalarZero]
  exact (matKron_read _ _ _ _ _ _ _ _ _ _ hi hj hk hk).eqTrans
    (multiply_eq_zero_right (rationalEq_of_eq (identityMat_off _ _ _ hj hk ne)))

theorem right_at (A : PTm n) (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] rationalEq
      (cell (matMul (matKron (identityMat m) (transpose A m m) m m m m)
        (vec m) (m*m) (m*m) one) (i*m+j) zero) (cell A i j) := by
  ipra_rw [mul_comm i m] using [subst_rationalEq,subst_cell]
  refine rationalEq_trans (mul_vec_at (kron_lt_mul hi hj) hi ?_)
    (rationalEq_trans (rationalEq_of_eq ((matKron_read _ _ _ _ _ _ _ _ _ _ hi hj hi hi).eqTrans
      (multiply_congr (identityMat_diag _ _ _ hi hi (.eqRefl _)) (transpose_lookup A m m j i hj hi))))
      (rationalEq_multiply_one_left _))
  unfold isolated
  ipra_enter [hk,ne] with [hi,hj] using
    [subst_cell,subst_matKron,subst_identityMat,subst_transpose,subst_scalarZero]
  exact (matKron_read _ _ _ _ _ _ _ _ _ _ hi hj hk hk).eqTrans
    (multiply_eq_zero_left (rationalEq_of_eq (identityMat_off _ _ _ hi hk ne)))

theorem slide (A m : PTm n) :
    Γ ⊢[PRAAx] matEq
      (matMul (matKron A (identityMat m) m m m m) (vec m) (m*m) (m*m) one)
      (matMul (matKron (identityMat m) (transpose A m m) m m m m) (vec m) (m*m) (m*m) one)
      (m*m) one := by
  unfold matEq matEqRow
  ipra_enter [hr,hc] using [subst_rationalEq,subst_cell,subst_matMul,subst_matKron,
    subst_vec,subst_identityMat,subst_transpose]
  ipra_scope [r,c] sh Δ shifting [A,m]
  have dm := div_mod_at (x := r) (lt_factor_right hr)
  have e := dm.andE₁.eqTrans (congrAdd (mul_comm m' (quo r m')) (.eqRefl _))
  ipra_rw [e,Order.eq_zero_of_lt_one hc] using [subst_rationalEq,subst_cell]
  exact rationalEq_trans (left_at A' (kron_quo_lt hr) dm.andE₂)
    (rationalEq_symm (right_at A' (kron_quo_lt hr) dm.andE₂))

theorem zero_of_left (h : Γ ⊢[PRAAx] matEq
    (matMul (matKron A (identityMat m) m m m m) (vec m) (m*m) (m*m) one)
    (zeroMat (m*m) one) (m*m) one) :
    Γ ⊢[PRAAx] matEq A (zeroMat m m) m m := by
  unfold matEq matEqRow
  ipra_enter [hi,hj] with [h] using [subst_rationalEq,subst_cell,subst_matEq,subst_matMul,
    subst_matKron,subst_identityMat,subst_vec,subst_zeroMat]
  ipra_scope [i,j] sh Δ shifting [A,m]
  have hr := lt_congr (congrAdd (mul_comm m' i) (.eqRefl j)) (.eqRefl _) (kron_lt_mul hi hj)
  have hc : Δ ⊢[PRAAx] lt zero one := le_refl one
  exact rationalEq_trans (rationalEq_symm (left_at A' hi hj))
    (rationalEq_trans (matEq_at h hr hc)
      (rationalEq_of_eq ((zeroMat_at _ _ _ _ hr hc).eqTrans (zeroMat_at _ _ _ _ hi hj).eqSymm)))

#print axioms vec_at
#print axioms vec_diag
#print axioms mul_vec_at
#print axioms left_at
#print axioms right_at
#print axioms slide
#print axioms zero_of_left

end LeanProofs.IPRA.Analysis.RationalIdentityVector
