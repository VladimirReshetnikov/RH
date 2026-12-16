import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIntegralInverse

/-! # An integral split injection from the tail of a column reduction

After a row reduction W X = [A 0], the last p columns of X lie in
the kernel of W. The last p rows of its inverse retract them. -/

set_option autoImplicit false
set_option maxHeartbeats 540000

namespace LeanProofs.IPRA.Analysis.RationalKernelTail

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open GaussianPolynomialDeterminantTerms (subst_cell)
open RationalArgmin (subst_rationalEq)
open RationalBlockMatrices (subMat subst_subMat subMat_at hcatMat blockDiagMat
  subst_blockDiagMat blockDiagMat_br_shift)
open RationalBlockTriangular (zeroMat)
open RationalDivision (rationalEq_of_eq)
open RationalIntegralBlocks (integerRect subst_integerRect inversePair flip_pair rectTests
  integer_of_rectTests integral_of_integer)
open RationalLocalDefect (matEq_identityMat_blockDiag matEq_subMat integralRect_subMat
  matMul_subMat_cols matEq_subMat_hcat_right)
open RationalMatrixAlgebra
open private subMat_matMul from
  IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrthogonalBasis

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {X Y p : PTm n}

def D (X p : PTm n) := subMat X zero one (p+one) p

def U (Y p : PTm n) := subMat Y one zero p (p+one)

ipra_subst D [subst_subMat]
ipra_subst U [subst_subMat]

theorem integer_submatrix {A m k i j r c : PTm n}
    (hr : Γ ⊢[PRAAx] le (i+r) m) (hc : Γ ⊢[PRAAx] le (j+c) k)
    (int : Γ ⊢[PRAAx] integerRect A m k) :
    Γ ⊢[PRAAx] integerRect (subMat A i j r c) r c := by
  apply integer_of_rectTests
  ipra_enter [_bound,hp] with [hr,hc,int] using
    [rectTests,subst_prime,subst_integralRect,subst_integerRect,subst_subMat]
  exact integralRect_subMat _ _ _ _ _ _ _ _ hr hc (integral_of_integer hp int)

private theorem fit (p : PTm n) : Γ ⊢[PRAAx] le (one+p) (p+one) :=
  le_congr (add_comm _ _) (.eqRefl _) (le_refl _)

private theorem full (m : PTm n) : Γ ⊢[PRAAx] le (zero+m) m :=
  le_congr (zero_add m).eqSymm (.eqRefl _) (le_refl _)

theorem integer_D (h : Γ ⊢[PRAAx] inversePair X Y (p+one)) :
    Γ ⊢[PRAAx] integerRect (D X p) (p+one) p :=
  integer_submatrix (full _) (fit p) h.andE₁

theorem integer_U (h : Γ ⊢[PRAAx] inversePair X Y (p+one)) :
    Γ ⊢[PRAAx] integerRect (U Y p) p (p+one) :=
  integer_submatrix (fit p) (full _) h.andE₂.andE₁

theorem trailing_identity (k p : PTm n) :
    Γ ⊢[PRAAx] matEq (subMat (identityMat (k+p)) k k p p) (identityMat p) p p := by
  refine matEq_trans (matEq_subMat (le_refl _) (le_refl _) (matEq_identityMat_blockDiag k p)) ?_
  unfold matEq matEqRow
  ipra_enter [hi,hj] using [subst_cell,subst_rationalEq,subst_subMat,subst_blockDiagMat,subst_identityMat]
  exact rationalEq_of_eq ((subMat_at _ _ _ _ _ _ _ hi hj).eqTrans
    (blockDiagMat_br_shift _ _ _ _ _ _ hi hj))

theorem left_inverse (h : Γ ⊢[PRAAx] inversePair X Y (p+one)) :
    Γ ⊢[PRAAx] matEq (matMul (U Y p) (D X p) p (p+one) p) (identityMat p) p p := by
  refine matEq_trans (matEq_symm (subMat_matMul Y X one one p p _ _ _ (fit p) (fit p)))
    (matEq_trans (matEq_subMat (fit p) (fit p) (flip_pair h).andE₂.andE₂) ?_)
  ipra_rw [add_comm p one] using [subst_matEq,subst_subMat,subst_identityMat]
  exact trailing_identity one p

theorem kernel {W A : PTm n}
    (eq : Γ ⊢[PRAAx] matEq (matMul W X one (p+one) (p+one))
      (hcatMat A (zeroMat one p) one one p) one (p+one)) :
    Γ ⊢[PRAAx] matEq (matMul W (D X p) one (p+one) p) (zeroMat one p) one p :=
  matEq_trans (matMul_subMat_cols W X one (p+one) one p _ (fit p))
    (matEq_trans (matEq_subMat (full one) (fit p) eq) (matEq_subMat_hcat_right A _ one one p))

#print axioms integer_D
#print axioms integer_U
#print axioms left_inverse
#print axioms kernel

end LeanProofs.IPRA.Analysis.RationalKernelTail
