import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCountAverage

/-! # A normalized count matrix retracts onto coarse coordinates

The inclusion V is split by a coordinate reader S. If the count
matrix C acts by the common mass c on V and its columns are fixed
by V S, then reading after averaging gives a retraction L with
V L = C / c. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalMatrixAlgebra

open_ipra
open RationalDivision (reciprocal rationalEq_refl)
open RationalMatrixScaling (scaleMat scaleMat_mul_left scaleMat_mul_right
  scaleMat_congr_matEq matEq_scaleMat_reciprocal)
open RationalNaturalScaling (nat_nonzero)
open RationalSignedInteger (natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)} {S V C m d c : PTm n}

theorem mean_retract (hc : Γ ⊢[PRAAx] le one c)
    (sv : Γ ⊢[PRAAx] matEq (matMul S V d m d) (identityMat d) d d)
    (cv : Γ ⊢[PRAAx] matEq (matMul C V m m d) (scaleMat (natCode c) V m d) m d) :
    let e := scaleMat (reciprocal (natCode c)) C m m
    let L := matMul S e d m m
    Γ ⊢[PRAAx] matEq (matMul L V d m d) (identityMat d) d d := by
  intro e L
  have fix : Γ ⊢[PRAAx] matEq (matMul e V m m d) V m d :=
    matEq_trans (scaleMat_mul_right _ _ _ _ _ _)
      (matEq_symm (matEq_scaleMat_reciprocal (nat_nonzero c hc) (matEq_symm cv)))
  exact ipra_chain matEq_trans [matMul_assoc S e V d m m d, matMul_congr_right S d m d fix, sv]

theorem mean_project (c : PTm n)
    (vsc : Γ ⊢[PRAAx] matEq (matMul V (matMul S C d m m) m d m) C m m) :
    let e := scaleMat (reciprocal (natCode c)) C m m
    let L := matMul S e d m m
    Γ ⊢[PRAAx] matEq (matMul V L m d m) e m m := by
  intro e L
  exact ipra_chain matEq_trans [
    matMul_congr_right V m d m (scaleMat_mul_left _ S C d m m),
    scaleMat_mul_left _ V _ m d m, scaleMat_congr_matEq (rationalEq_refl _) vsc]

#print axioms mean_retract
#print axioms mean_project

end LeanProofs.IPRA.Analysis.RationalMatrixAlgebra
