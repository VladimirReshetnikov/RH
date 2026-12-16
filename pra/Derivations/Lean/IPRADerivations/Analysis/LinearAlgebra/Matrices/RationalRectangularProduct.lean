import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRectangularRows
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTableExt


/-! Associativity and comparison of actual rectangular products.
Canonical entries of a rational product allow denominator tests to
be transferred even when the two raw inputs use different codes. -/

set_option autoImplicit false
set_option maxHeartbeats 350000
set_option maxRecDepth 6400

namespace LeanProofs.IPRA.Analysis.RationalRectangularProduct

open_ipra
open GaussianRationalFiberVandermonde (table)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalMatrixFiniteSums (scalar_body_at)
open GaussianRationalRightMapComposition (right_map_assoc_at)
open GaussianRationalRightMapRank (rightMap right_map_cell subst_rightMap)
open GaussianRationalSyntheticDivision (qmul_congr)
open RationalDeterminantPrimeIntegral (integralRow)
open RationalGaussianEmbedding (embed_congr)
open RationalPolynomialBuffersGaussianEmbedding (canonical_equal_of_embedding)
open RationalRowSpanGaussianEmbedding (matrix matrix_lookup subst_matrix)
open RationalSquareComposition (sameRow subst_sameRow)
open RationalIntegralBuffers (transfer)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def same (A B M K : PTm n) := Fm.all (lt (var 0) (Syn.shift M) ⟶
  sameRow (Syn.shift A) (Syn.shift B) (Syn.shift K) (var 0))

ipra_subst same [subst_sameRow,Syn.subst_shift,Syn.shift_subst]

theorem get {A B M K i j : PTm n} (h : Γ ⊢[PRAAx] same A B M K)
    (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j K) : Γ ⊢[PRAAx] cell A i j ≐ cell B i j := by
  ipra_specialize h at i as r with [hi] using [same,subst_sameRow]
  ipra_elim r at j with [hj] using [sameRow]

theorem refl (A M K : PTm n) : Γ ⊢[PRAAx] same A A M K := by
  unfold same sameRow
  ipra_enter [_hi,_hj]
  exact .eqRefl _

theorem symm {A B M K : PTm n} (h : Γ ⊢[PRAAx] same A B M K) :
    Γ ⊢[PRAAx] same B A M K := by
  unfold same sameRow
  ipra_enter [hi,hj] with [h]
  exact (get h hi hj).eqSymm

theorem trans {A B C M K : PTm n} (h : Γ ⊢[PRAAx] same A B M K) (k : Γ ⊢[PRAAx] same B C M K) :
    Γ ⊢[PRAAx] same A C M K := by
  unfold same sameRow
  ipra_enter [hi,hj] with [h,k]
  exact (get h hi hj).eqTrans (get k hi hj)

theorem multiply {A B C D M N K : PTm n}
    (h : Γ ⊢[PRAAx] same A B M N) (k : Γ ⊢[PRAAx] same C D N K) :
    Γ ⊢[PRAAx] same (rightMap A C M N K) (rightMap B D M N K) M K := by
  unfold same sameRow
  ipra_enter [hi,hj] with [h,k] using [subst_rightMap]
  refine (right_map_cell _ _ _ _ _ _ _ hi hj).eqTrans (Prf.eqTrans ?_
    (right_map_cell _ _ _ _ _ _ _ hi hj).eqSymm)
  unfold GaussianRationalMatrixFiniteSums.scalarDot
  apply GaussianRationalFiniteSum.sum_congr_bounded
  ipra_enter [ht] with [h,k,hi,hj]
  exact (scalar_body_at _ _ _ _ _).eqTrans
    ((qmul_congr (get h hi ht) (get k ht hj)).eqTrans (scalar_body_at _ _ _ _ _).eqSymm)

theorem assoc (A B C M N K L : PTm n) :
    Γ ⊢[PRAAx] same (rightMap (rightMap A B M N K) C M K L)
      (rightMap A (rightMap B C N K L) M N L) M L := by
  unfold same sameRow
  ipra_enter [hi,hj] using [subst_rightMap]
  exact right_map_assoc_at _ _ _ _ _ _ _ _ _ hi hj

theorem lift_rect (A B M N K : PTm n) :
    Γ ⊢[PRAAx] same (matrix (rect A B M N K) M K)
      (rightMap (matrix A M N) (matrix B N K) M N K) M K := by
  unfold same sameRow
  ipra_enter [hi,hj] using [subst_matrix,subst_rect,subst_rightMap]
  exact (matrix_lookup _ _ _ _ _ hi hj).eqTrans (embedded _ _ _ _ _ _ _ hi hj)

theorem of_same {p A B C D M N K L : PTm n}
    (h : Γ ⊢[PRAAx] same (rightMap (matrix A M N) (matrix B N K) M N K)
      (rightMap (matrix C M L) (matrix D L K) M L K) M K)
    (b : Γ ⊢[PRAAx] rows p (rect C D M L K) M K) :
    Γ ⊢[PRAAx] rows p (rect A B M N K) M K := by
  unfold rows integralRow
  ipra_enter [hi,hj] with [h,b] using [subst_matrix,subst_rect,subst_rightMap]
  refine transfer _ ?_ (at_cell b hi hj)
  ipra_scope [i,j] sh Δ shifting [A,B,C,D,M,N,K,L]
  have u := lookup A' B' M' N' K' i j hi hj
  have v := lookup C' D' M' L' K' i j hi hj
  refine u.eqTrans (Prf.eqTrans ?_ v.eqSymm)
  exact canonical_equal_of_embedding _ _ (RationalFiniteSum.sum_well_formed _ _ _)
    (RationalFiniteSum.sum_well_formed _ _ _)
    ((embed_congr u.eqSymm).eqTrans ((embedded _ _ _ _ _ _ _ hi hj).eqTrans ((get h hi hj).eqTrans
      ((embedded _ _ _ _ _ _ _ hi hj).eqSymm.eqTrans (embed_congr v)))))

theorem table_ext (f : PTm 3) (m K x y : PTm n)
    (h : Γ ⊢[PRAAx] same (table f m K x) (table f m K y) m K) :
    Γ ⊢[PRAAx] table f m K x ≐ table f m K y := by
  refine RationalTableExt.table_ext _ _ _ _ _ _ ?_
  unfold RationalTableExt.sameCells RationalTableExt.sameList
  ipra_enter [hi,hj] with [h] using [subst_same,GaussianRationalFiberVandermonde.subst_table]
  exact get h hi hj

#print axioms table_ext
#print axioms multiply
#print axioms assoc
#print axioms of_same

end LeanProofs.IPRA.Analysis.RationalRectangularProduct
