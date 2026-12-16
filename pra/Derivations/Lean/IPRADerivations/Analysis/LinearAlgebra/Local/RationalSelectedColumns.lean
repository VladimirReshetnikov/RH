import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrthogonalBasis

/-! # Integrality on columns selected by basis completion

If A maps the columns of W to integral vectors, it also maps any
columns chosen from W to integral vectors. The choice can be made
over the rationals and need not depend on the prime. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Analysis.RationalSelectedColumns

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalDivision (rationalEq_trans rationalEq_symm)
open RationalDeterminantPrimeIntegral (integral subst_integral)
open RationalBlockMatrices (subMat subst_subMat subMat_at)
open RationalMatrixAlgebra
open RationalLocalInversion (scaleMat scaleMat_mul_right wellFormedRect_scaleMat)
open RationalLocalDefect (matMul_subMat_cols)
open RationalOrthogonalBasis (absorbIdxMatch subst_absorbIdxMatch colVec colVec_at subst_colVec)
open private add_one_eq_succ add_lt_add_left from IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrthogonalBasis

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem selected_at {B W m u idx c t j : PTm n}
    (sel : Γ ⊢[PRAAx] absorbIdxMatch B W m u idx c t) (hj : Γ ⊢[PRAAx] lt j c) :
    Γ ⊢[PRAAx] lt (cell idx zero j) t ⋏
      matEq (colVec B m (u+j)) (colVec W m (cell idx zero j)) m one := by
  ipra_elim sel at j with [hj] using [absorbIdxMatch,subst_cell,subst_colVec,subst_matEq]

private theorem product_column (A B L m N i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i L) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] rationalEq (cell (matMul A B L m N) i j)
      (cell (matMul A (colVec B m j) L m one) i zero) := by
  have h := matMul_subMat_cols A B L m j one N
    (le_congr (add_one_eq_succ j).eqSymm (.eqRefl _) hj)
  have eq := rationalEq_symm (matEq_at h hi (show Γ ⊢[PRAAx] lt zero one from le_refl one))
  ipra_rw [← colVec_at (matMul A B L m N) L j i hi] using [subst_rationalEq,subst_cell]
  exact eq

private theorem selected_entry {p A B W L m u idx c t i j : PTm n}
    (hp : Γ ⊢[PRAAx] prime p)
    (sel : Γ ⊢[PRAAx] absorbIdxMatch B W m u idx c t)
    (int : Γ ⊢[PRAAx] integralRect p (matMul A W L m t) L t)
    (hi : Γ ⊢[PRAAx] lt i L) (hj : Γ ⊢[PRAAx] lt j c) :
    Γ ⊢[PRAAx] integral p (cell (matMul A (subMat B zero u m c) L m c) i j) := by
  have pick := selected_at sel hj
  have h := matMul_subMat_cols (Γ := Γ) A B L m u c (u+c) (le_refl _)
  have head := matEq_at h hi hj
  ipra_rw [subMat_at (matMul A B L m (u+c)) zero u L c i j hi hj,zero_add i] at head using [subst_rationalEq,subst_cell]
  have left := product_column A B L m (u+c) i (u+j) hi (add_lt_add_left u hj)
  have mid := matEq_at (matMul_congr_right A L m one pick.andE₂) hi (show Γ ⊢[PRAAx] lt zero one from le_refl one)
  have last := product_column A W L m t i _ hi pick.andE₁
  exact integral_of_rationalEq hp (wellFormedRect_at (wellFormedRect_matMul _ _ _ _ _) hi hj)
    (rationalEq_trans head (rationalEq_trans left (rationalEq_trans mid (rationalEq_symm last))))
    (integralRect_at int hi pick.andE₁)

theorem integral_selected_columns (p A B W L m u idx c t : PTm n)
    (hp : Γ ⊢[PRAAx] prime p)
    (sel : Γ ⊢[PRAAx] absorbIdxMatch B W m u idx c t)
    (int : Γ ⊢[PRAAx] integralRect p (matMul A W L m t) L t) :
    Γ ⊢[PRAAx] integralRect p (matMul A (subMat B zero u m c) L m c) L c := by
  unfold integralRect integralRectRow
  ipra_enter [hi,hj] with [hp,sel,int] using [subst_prime,subst_absorbIdxMatch,
    subst_integralRect,subst_matMul,subst_subMat,subst_integral,subst_cell]
  exact selected_entry hp sel int hi hj

theorem scaled_coordinate_columns (p s T B L m u idx c : PTm n)
    (hp : Γ ⊢[PRAAx] prime p)
    (sel : Γ ⊢[PRAAx] absorbIdxMatch B (identityMat m) m u idx c m)
    (int : Γ ⊢[PRAAx] integralRect p (scaleMat s T L m) L m) :
    Γ ⊢[PRAAx] integralRect p (scaleMat s (matMul T (subMat B zero u m c) L m c) L c) L c :=
  integralRect_congr_matEq _ _ _ _ _ hp (wellFormedRect_scaleMat _ _ _ _)
    (matEq_symm (scaleMat_mul_right _ _ _ _ _ _))
    (integral_selected_columns _ _ _ _ _ _ _ _ _ _ hp sel
      (integralRect_matMul _ _ _ _ _ _ hp int (integralRect_identityMat _ _ hp)))

#print axioms integral_selected_columns
#print axioms scaled_coordinate_columns

end LeanProofs.IPRA.Analysis.RationalSelectedColumns
