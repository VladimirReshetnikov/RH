import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrthogonalBasis

/-! # A left inverse restricts to every initial block of columns

The first p rows of a left inverse recover the first p coordinates.
Consequently the Gram matrices of both initial blocks of a three-block
family have positive pivots in any positive definite metric. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalBlockLeftInverse

open_ipra
open RationalBlockMatrices (hcatMat subMat)
open RationalLocalDefect (matEq_subMat matEq_subMat_hcat_left)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram)
open RationalOrthogonalBasis (positivePivots_metricGram_of_leftInv)
open RationalSymmetricFactorization (symmetric positivePivots)
open private subMat_matMul from
  IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrthogonalBasis
open private matEq_subMat_identityMat from
  IPRADerivations.Analysis.LinearAlgebra.Local.RationalLocalExceptional

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem restrict_inverse (V L b p m : PTm n) (hp : Γ ⊢[PRAAx] le p m)
    (inv : Γ ⊢[PRAAx] matEq (matMul L V m b m) (identityMat m) m m) :
    Γ ⊢[PRAAx] matEq
      (matMul (subMat L zero zero p b) (subMat V zero zero b p) p b p) (identityMat p) p p := by
  have bound := le_congr (zero_add p).eqSymm (.eqRefl _) hp
  exact matEq_trans (matEq_symm (subMat_matMul L V zero zero p p m b m bound bound))
    (matEq_trans (matEq_subMat bound bound inv) (matEq_subMat_identityMat p m hp))

theorem prefix_inverse (X Y L b p q : PTm n)
    (inv : Γ ⊢[PRAAx] matEq (matMul L (hcatMat X Y b p q) (p+q) b (p+q))
      (identityMat (p+q)) (p+q) (p+q)) :
    Γ ⊢[PRAAx] matEq (matMul (subMat L zero zero p b) X p b p) (identityMat p) p p :=
  matEq_trans (matMul_congr_right _ p b p (matEq_symm (matEq_subMat_hcat_left X Y b p q)))
    (restrict_inverse _ L b p _ (le_add_right p q) inv)

theorem prefix_pivots (H X Y L b p q : PTm n)
    (sh : Γ ⊢[PRAAx] symmetric H b) (ph : Γ ⊢[PRAAx] positivePivots H b)
    (inv : Γ ⊢[PRAAx] matEq (matMul L (hcatMat X Y b p q) (p+q) b (p+q))
      (identityMat (p+q)) (p+q) (p+q)) :
    Γ ⊢[PRAAx] positivePivots (metricGram H X b p) p :=
  positivePivots_metricGram_of_leftInv H _ X b p sh ph (prefix_inverse X Y L b p q inv)

theorem two_prefixes (H X Y Z L b p q r : PTm n)
    (sh : Γ ⊢[PRAAx] symmetric H b) (ph : Γ ⊢[PRAAx] positivePivots H b)
    (inv : Γ ⊢[PRAAx] matEq (matMul L (hcatMat (hcatMat X Y b p q) Z b (p+q) r)
      (p+q+r) b (p+q+r)) (identityMat (p+q+r)) (p+q+r) (p+q+r)) :
    Γ ⊢[PRAAx] positivePivots (metricGram H X b p) p ⋏
      positivePivots (metricGram H (hcatMat X Y b p q) b (p+q)) (p+q) := by
  have left := prefix_inverse _ Z L b (p+q) r inv
  exact .andI (prefix_pivots H X Y _ b p q sh ph left)
    (positivePivots_metricGram_of_leftInv H _ _ b (p+q) sh ph left)

#print axioms two_prefixes

end LeanProofs.IPRA.Analysis.RationalBlockLeftInverse
