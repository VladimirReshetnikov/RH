import IPRADerivations.Analysis.LinearAlgebra.Local.RationalMatrixAlgebra
import IPRADerivations.Analysis.RationalArithmetic.Spans.RankAndAnnihilators.GaussianRationalRowIndependence

/-! # Transposition of rectangular rational matrices

Transposition reverses products and preserves entrywise equality,
well-formedness and integrality. The dimensions are object-language terms.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.Analysis.RationalMatrixTranspose

open_ipra
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalRowIndependence (transpose transpose_lookup)
open RationalAlgebra (multiply_commutative)
open RationalArgmin (rationalEq)
open RationalDivision (rationalEq_of_eq)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Transposing a well-formed `M × N` matrix yields a well-formed `N × M` matrix. -/
theorem wellFormedRect_transpose (A M N : PTm n)
    (hA : Γ ⊢[PRAAx] wellFormedRect A M N) :
    Γ ⊢[PRAAx] wellFormedRect (transpose A M N) N M := by
  unfold wellFormedRect wellFormedRow
  ipra_enter [hi, hj] with [hA]
  exact wellFormed_congr (transpose_lookup _ _ _ _ _ hi hj) (wellFormedRect_at hA hj hi)

/-- Transposing a `p`-integral `M × N` matrix yields a `p`-integral `N × M` matrix. -/
theorem integralRect_transpose (p A M N : PTm n)
    (hA : Γ ⊢[PRAAx] integralRect p A M N) :
    Γ ⊢[PRAAx] integralRect p (transpose A M N) N M := by
  unfold integralRect integralRectRow
  ipra_enter [hi, hj] with [hA]
  exact integral_congr (.eqRefl _) (transpose_lookup _ _ _ _ _ hi hj).eqSymm (integralRect_at hA hj hi)

/-- Rectangular matrix equality is preserved by `transpose`. -/
theorem transpose_congr_matEq {A B M N : PTm n} (h : Γ ⊢[PRAAx] matEq A B M N) :
    Γ ⊢[PRAAx] matEq (transpose A M N) (transpose B M N) N M := by
  unfold matEq matEqRow
  ipra_enter [hi, hj] with [h]
  refine rationalEq_of_lookups (transpose_lookup _ _ _ _ _ hi hj) (transpose_lookup _ _ _ _ _ hi hj) ?_
  exact matEq_at h hj hi

/-- Double transpose recovers the original rectangular matrix entries. -/
theorem transpose_transpose (A M N : PTm n) :
    Γ ⊢[PRAAx] matEq (transpose (transpose A M N) N M) A M N := by
  unfold matEq matEqRow
  ipra_enter [hi, hj]
  exact rationalEq_of_eq ((transpose_lookup _ _ _ _ _ hi hj).eqTrans (transpose_lookup _ _ _ _ _ hj hi))

/-- An entrywise equality of transposes determines the original rectangular matrix. -/
theorem matEq_of_transpose {A B M N : PTm n}
    (eq : Γ ⊢[PRAAx] matEq (transpose A M N) (transpose B M N) N M) :
    Γ ⊢[PRAAx] matEq A B M N :=
  matEq_trans (matEq_symm (transpose_transpose A M N))
    (matEq_trans (transpose_congr_matEq eq) (transpose_transpose B M N))

/-- Rectangular transpose reverses matrix multiplication: `(A · B)ᵀ = Bᵀ · Aᵀ`. -/
theorem transpose_matMul (A B M K N : PTm n) :
    Γ ⊢[PRAAx] matEq (transpose (matMul A B M K N) M N)
      (matMul (transpose B K N) (transpose A M K) N K M) N M := by
  unfold matEq matEqRow
  ipra_enter [hi, hj]
  refine rationalEq_of_eq ((transpose_lookup _ _ _ _ _ hi hj).eqTrans ?_)
  refine RationalMatrixAlgebra.matMul_cell_ext hj hi hi hj ?_
  ipra_enter [hk] with [hi, hj]
  exact (multiply_commutative _ _).eqTrans
    (RationalAlgebra.multiply_congr (transpose_lookup _ _ _ _ _ hi hk).eqSymm
      (transpose_lookup _ _ _ _ _ hk hj).eqSymm)

private theorem transpose_cell {A m i j : PTm n}
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m)
    (off : neg (i ≐ j) :: Γ ⊢[PRAAx] cell A j i ≐ cell A i j) :
    Γ ⊢[PRAAx] rationalEq (cell (transpose A m m) i j) (cell A i j) := by
  refine rationalEq_of_eq ((transpose_lookup _ _ _ _ _ hi hj).eqTrans ?_)
  exact .orE (eq_or_ne i j) (cell_congr (.eqRefl _) Prf.hyp0.eqSymm Prf.hyp0) off

theorem transpose_identityMat (m : PTm n) :
    Γ ⊢[PRAAx] matEq (transpose (identityMat m) m m) (identityMat m) m m := by
  unfold matEq matEqRow
  ipra_enter [hi, hj]
  refine transpose_cell hi hj ?_
  exact (identityMat_off _ _ _ hj.wk hi.wk (Order.ne_symm Prf.hyp0)).eqTrans
    (identityMat_off _ _ _ hi.wk hj.wk Prf.hyp0).eqSymm

/-- Every diagonal matrix is symmetric under transpose. -/
theorem transpose_diagMat (m S : PTm n) :
    Γ ⊢[PRAAx] matEq (transpose (diagMat m S) m m) (diagMat m S) m m := by
  unfold matEq matEqRow
  ipra_enter [hi, hj]
  refine transpose_cell hi hj ?_
  exact (diagMat_off _ _ _ _ hj.wk hi.wk (Order.ne_symm Prf.hyp0)).eqTrans
    (diagMat_off _ _ _ _ hi.wk hj.wk Prf.hyp0).eqSymm

#print axioms wellFormedRect_transpose
#print axioms integralRect_transpose
#print axioms transpose_congr_matEq
#print axioms transpose_transpose
#print axioms matEq_of_transpose
#print axioms transpose_matMul
#print axioms transpose_identityMat
#print axioms transpose_diagMat

end LeanProofs.IPRA.Analysis.RationalMatrixTranspose
