import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianRationalMatrixFiniteSums
import IPRADerivations.Analysis.RationalArithmetic.Spans.RankAndAnnihilators.GaussianRationalRowIndependence

/-! # Reversing a Gaussian rational scalar product

Only the selected row and column must agree in reverse order. The
outer dimensions can be different, and the inner sum can be empty. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianRationalMatrixFiniteSums

open_ipra
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalRowIndependence (transpose transpose_lookup subst_transpose)
open GaussianRationalSyntheticDivision (qmul_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem scalar_dot_reverse (A B C D m i j : PTm n)
    (rows : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      cell (Syn.shift A) (Syn.shift i) (var 0) ≐ cell (Syn.shift D) (var 0) (Syn.shift i) ⋏
      cell (Syn.shift B) (var 0) (Syn.shift j) ≐ cell (Syn.shift C) (Syn.shift j) (var 0))) :
    Γ ⊢[PRAAx] scalarDot A B m i j ≐ scalarDot C D m j i := by
  unfold scalarDot
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [ht] using [subst_scalarData]
  have e := rows.allOpen.wk.impE ht
  exact (scalar_body_at _ _ _ _ _).eqTrans ((qmul_congr e.andE₁ e.andE₂).eqTrans
    ((qmul_commutative _ _).eqTrans (scalar_body_at _ _ _ _ _).eqSymm))

theorem scalar_dot_transpose (A B h m k i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i h) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] scalarDot A B m i j ≐ scalarDot (transpose B m k) (transpose A h m) m j i := by
  apply scalar_dot_reverse
  ipra_enter [ht] with [hi,hj] using [subst_transpose]
  exact .andI (transpose_lookup _ _ _ _ _ ht hi).eqSymm (transpose_lookup _ _ _ _ _ hj ht).eqSymm

theorem scalar_dot_transpose_right (A B h m k i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i h) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] scalarDot A (transpose B k m) m i j ≐ scalarDot B (transpose A h m) m j i := by
  apply scalar_dot_reverse
  ipra_enter [ht] with [hi,hj] using [subst_transpose]
  exact .andI (transpose_lookup _ _ _ _ _ ht hi).eqSymm (transpose_lookup _ _ _ _ _ ht hj)

#print axioms scalar_dot_reverse
#print axioms scalar_dot_transpose
#print axioms scalar_dot_transpose_right

end LeanProofs.IPRA.Analysis.GaussianRationalMatrixFiniteSums
