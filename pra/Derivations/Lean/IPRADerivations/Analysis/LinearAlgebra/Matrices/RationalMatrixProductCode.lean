import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTableExt
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalMatrixAlgebra

/-! # Entrywise equality determines the code of a rational matrix product

Use the canonical entries and the fixed rectangular table shape.
The inner dimensions of the two products can differ. -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.Analysis.RationalMatrixAlgebra

open_ipra
open RationalGaussianEmbedding (scalar_recode_equal)
open RationalNormalForm (normalize_fixed_point)
open RationalTableExt (sameCells sameList table_ext)
open GaussianRationalFiberVandermonde (table)
open GaussianPolynomialDeterminantTerms (cell)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {A B C D a b m k i j : PTm n}

theorem cell_code (ha : Γ ⊢[PRAAx] wellFormedRect A m k)
    (hb : Γ ⊢[PRAAx] wellFormedRect B m k) (eq : Γ ⊢[PRAAx] matEq A B m k)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] cell A i j ≐ cell B i j :=
  (normalize_fixed_point _ (wellFormedRect_at ha hi hj)).eqSymm.eqTrans
    ((scalar_recode_equal _ _ (matEq_at eq hi hj)).eqTrans
      (normalize_fixed_point _ (wellFormedRect_at hb hi hj)))

theorem same_cells (ha : Γ ⊢[PRAAx] wellFormedRect A m k)
    (hb : Γ ⊢[PRAAx] wellFormedRect B m k) (eq : Γ ⊢[PRAAx] matEq A B m k) :
    Γ ⊢[PRAAx] sameCells A B m k := by
  unfold sameCells sameList
  ipra_enter [hi,hj] with [ha,hb,eq] using [subst_matEq,subst_wellFormedRect]
  exact cell_code ha hb eq hi hj

theorem table_code {F G : PTm 3} {x y : PTm n}
    (ha : Γ ⊢[PRAAx] wellFormedRect (table F m k x) m k)
    (hb : Γ ⊢[PRAAx] wellFormedRect (table G m k y) m k)
    (eq : Γ ⊢[PRAAx] matEq (table F m k x) (table G m k y) m k) :
    Γ ⊢[PRAAx] table F m k x ≐ table G m k y :=
  table_ext F G m k x y (same_cells ha hb eq)

theorem product_code (eq : Γ ⊢[PRAAx] matEq (matMul A B m a k) (matMul C D m b k) m k) :
    Γ ⊢[PRAAx] matMul A B m a k ≐ matMul C D m b k :=
  table_code (wellFormedRect_matMul _ _ _ _ _) (wellFormedRect_matMul _ _ _ _ _) eq

/-- Associativity holds for the literal generated product codes, with no
assumptions on the inputs or dimensions. -/
theorem matMul_assoc_code (A B C M N K L : PTm n) : Γ ⊢[PRAAx]
    matMul (matMul A B M N K) C M K L ≐ matMul A (matMul B C N K L) M N L :=
  product_code (matMul_assoc A B C M N K L)

#print axioms matMul_assoc_code
#print axioms table_code
#print axioms product_code

end LeanProofs.IPRA.Analysis.RationalMatrixAlgebra
