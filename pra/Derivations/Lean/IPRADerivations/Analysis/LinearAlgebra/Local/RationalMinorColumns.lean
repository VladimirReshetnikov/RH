import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLocalSharpMinors

/-! # Integral column selectors for sharp minors

Selecting rows of the identity and transposing gives an explicit matrix
of standard basis columns. Multiplication by this matrix realizes the
same selection on the transpose of the original matrix. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalLocalSharpMinors

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open GaussianRationalRowIndependence (transpose subst_transpose)
open GaussianPolynomialDeterminantTerms (subst_cell)
open RationalMatrixAlgebra
open RationalLocalOptimalCarry (integralRect_transpose transpose_congr_matEq transpose_matMul)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p b r : PTm n}

/-- The r standard basis columns indexed by the base-b digits of w. -/
def minorColumns (b r w : PTm n) :=
  transpose (rowSelectRect (identityMat b) b r b w) r b

ipra_subst minorColumns [subst_transpose,subst_rowSelectRect,subst_identityMat]

theorem minorColumns_factor (A s w : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hr : Γ ⊢[PRAAx] le r b) :
    Γ ⊢[PRAAx] integralRect p (minorColumns b r w) b r ⋏
      matEq (transpose (rowSelectRect A b r s w) r s)
        (matMul (transpose A b s) (minorColumns b r w) s b r) s r := by
  ipra_cases (zero_or_succ b) as [empty,pos] with [hp,hr]
  · have bound := le_congr (.eqRefl _) empty hr
    refine .andI ?_ ?_
    · unfold integralRect integralRectRow
      ipra_enter [_hi,hj] with [bound] using [subst_minorColumns,subst_cell,
        RationalDeterminantPrimeIntegral.subst_integral]
      exact lt_irrefl _ _ (lt_of_lt_of_le hj (le_trans bound (zero_le _)))
    · unfold matEq matEqRow
      ipra_enter [_hi,hj] with [bound] using [subst_transpose,subst_rowSelectRect,
        subst_matMul,subst_minorColumns,subst_cell,RationalArgmin.subst_rationalEq]
      exact lt_irrefl _ _ (lt_of_lt_of_le hj (le_trans bound (zero_le _)))
  have hb := Common.one_le_of_pos pos
  have sel := integralRect_rowSelectRect p _ b r b w hb (integralRect_identityMat p b hp)
  have rows := matEq_trans (rowSelectRect_congr_matEq hb (matEq_symm (matMul_id_left A b s)))
    (matMul_rowSelectRect_left (identityMat b) A b r b s w hb)
  exact .andI (integralRect_transpose _ _ _ _ sel)
    (matEq_trans (transpose_congr_matEq rows) (transpose_matMul _ _ _ _ _))

def sharpMinorColumns (p A k s e : PTm n) :=
  minorColumns (k+s) s (sharpMinorWord p A k s e)

ipra_subst sharpMinorColumns [subst_minorColumns,subst_sharpMinorWord]

/-- The transposed sharp minor consists of actual columns of the
transposed augmentation, even when the selected minor has size zero. -/
theorem sharpMinor_factor (A k s e : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    let D := sharpMinorColumns p A k s e
    Γ ⊢[PRAAx] integralRect p D (k+s) s ⋏ matEq (transpose (sharpMinorMat p A k s e) s s)
      (matMul (transpose (augMat p A k s e) (k+s) s) D s (k+s) s) s s :=
  minorColumns_factor (augMat p A k s e) s (sharpMinorWord p A k s e) hp (le_add_left s k)

#print axioms minorColumns_factor
#print axioms sharpMinor_factor

end LeanProofs.IPRA.Analysis.RationalLocalSharpMinors
