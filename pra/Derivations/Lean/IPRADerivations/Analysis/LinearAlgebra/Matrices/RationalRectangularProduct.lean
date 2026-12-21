import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRectangularRows
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixProductCode

/-! # Comparing rectangular rational products

When the Gaussian products agree on the output rectangle, the original
rational product codes agree exactly, including with different inner
dimensions. This transfers integrality at a prime. -/

set_option autoImplicit false
set_option maxHeartbeats 350000
set_option maxRecDepth 6400

namespace LeanProofs.IPRA.Analysis.RationalRectangularProduct

open_ipra
open GaussianRationalFiberVandermonde (table)
open GaussianRationalRightMapRank (rightMap)
open RationalRowSpanGaussianEmbedding (matrix)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem code_of_same {A B C D M N K L : PTm n}
    (h : Γ ⊢[PRAAx] same (rightMap (matrix A M N) (matrix B N K) M N K)
      (rightMap (matrix C M L) (matrix D L K) M L K) M K)
    : Γ ⊢[PRAAx] rect A B M N K ≐ rect C D M L K := by
  have e := (matrix_rect (Γ := Γ) A B M N K).eqTrans
    ((GaussianRightMapCode.right_map_ext (to_sameCells h)).eqTrans (matrix_rect C D M L K).eqSymm)
  refine RationalMatrixAlgebra.product_code (A := A) (B := B) (C := C) (D := D)
    (m := M) (a := N) (b := L) (k := K) ?_
  exact (RationalMatrixAlgebra.matrix_eq_iff _ _ _ _).iffMp e

theorem of_same {p A B C D M N K L : PTm n}
    (h : Γ ⊢[PRAAx] same (rightMap (matrix A M N) (matrix B N K) M N K)
      (rightMap (matrix C M L) (matrix D L K) M L K) M K)
    (b : Γ ⊢[PRAAx] rows p (rect C D M L K) M K) :
    Γ ⊢[PRAAx] rows p (rect A B M N K) M K := by
  ipra_rw [code_of_same h] using [subst_rows]
  exact b

theorem table_ext (f : PTm 3) (m K x y : PTm n)
    (h : Γ ⊢[PRAAx] same (table f m K x) (table f m K y) m K) :
    Γ ⊢[PRAAx] table f m K x ≐ table f m K y :=
  Foundations.Table.table_ext _ _ _ _ _ _ (to_sameCells h)

#print axioms code_of_same
#print axioms table_ext
#print axioms of_same

end LeanProofs.IPRA.Analysis.RationalRectangularProduct
