import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTwoByTwoProduct
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalBlockTriangular

/-! # Gram matrices of stacked two-column blocks -/

set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalTwoByTwo

open_ipra

open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalAlgebra (add_congr multiply_congr)
open RationalArithmetic (add multiply)
open RationalGaussianEmbedding (scalarZero scalarOne)
open RationalMatrixAlgebra

open GaussianRationalRowIndependence (transpose transpose_lookup)
open RationalBlockMatrices (vcatMat)
open RationalBlockTriangular (transpose_vcatMat matMul_hcat_vcat matAdd_congr_matEq matAdd matAdd_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem transpose_square (a b c d : PTm n) :
    Γ ⊢[PRAAx] matEq (transpose (square a b c d) two two) (square a c b d) two two :=
  of_entries
    ((transpose_lookup _ _ _ _ _ low low).eqTrans ((at00 _ _ _ _).eqTrans (at00 _ _ _ _).eqSymm))
    ((transpose_lookup _ _ _ _ _ low high).eqTrans ((at10 _ _ _ _).eqTrans (at01 _ _ _ _).eqSymm))
    ((transpose_lookup _ _ _ _ _ high low).eqTrans ((at01 _ _ _ _).eqTrans (at10 _ _ _ _).eqSymm))
    ((transpose_lookup _ _ _ _ _ high high).eqTrans ((at11 _ _ _ _).eqTrans (at11 _ _ _ _).eqSymm))

def gram (A m k : PTm n) := matMul (transpose A m k) A k m k

theorem stack {A B X Y m p k : PTm n}
    (ha : Γ ⊢[PRAAx] matEq (gram A m k) X k k)
    (hb : Γ ⊢[PRAAx] matEq (gram B p k) Y k k) :
    Γ ⊢[PRAAx] matEq (gram (vcatMat A B m p k) (m+p) k) (matAdd X Y k k) k k :=
  matEq_trans (matMul_congr_left _ _ _ _ (transpose_vcatMat _ _ _ _ _))
    (matEq_trans (matMul_hcat_vcat _ _ _ _ _ _ _ _) (matAdd_congr_matEq ha hb))

theorem gram_square {a b c d u v w x : PTm n}
    (p : Γ ⊢[PRAAx] dot a c a c ≐ u) (q : Γ ⊢[PRAAx] dot a c b d ≐ v)
    (r : Γ ⊢[PRAAx] dot b d a c ≐ w) (s : Γ ⊢[PRAAx] dot b d b d ≐ x) :
    Γ ⊢[PRAAx] matEq (gram (square a b c d) two two) (square u v w x) two two :=
  matEq_trans (matMul_congr_left _ _ _ _ (transpose_square _ _ _ _)) (product p q r s)

theorem sum_square {a b c d e f g h u v w x : PTm n}
    (p : Γ ⊢[PRAAx] add a e ≐ u) (q : Γ ⊢[PRAAx] add b f ≐ v)
    (r : Γ ⊢[PRAAx] add c g ≐ w) (s : Γ ⊢[PRAAx] add d h ≐ x) :
    Γ ⊢[PRAAx] matEq (matAdd (square a b c d) (square e f g h) two two) (square u v w x) two two := by
  apply of_entries
  · exact (matAdd_at _ _ _ _ _ _ low low).eqTrans ((add_congr (at00 _ _ _ _) (at00 _ _ _ _)).eqTrans
      (p.eqTrans (at00 _ _ _ _).eqSymm))
  · exact (matAdd_at _ _ _ _ _ _ low high).eqTrans ((add_congr (at01 _ _ _ _) (at01 _ _ _ _)).eqTrans
      (q.eqTrans (at01 _ _ _ _).eqSymm))
  · exact (matAdd_at _ _ _ _ _ _ high low).eqTrans ((add_congr (at10 _ _ _ _) (at10 _ _ _ _)).eqTrans
      (r.eqTrans (at10 _ _ _ _).eqSymm))
  · exact (matAdd_at _ _ _ _ _ _ high high).eqTrans ((add_congr (at11 _ _ _ _) (at11 _ _ _ _)).eqTrans
      (s.eqTrans (at11 _ _ _ _).eqSymm))

#print axioms stack
#print axioms gram_square
#print axioms sum_square

end LeanProofs.IPRA.Analysis.RationalTwoByTwo
