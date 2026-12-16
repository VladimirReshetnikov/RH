import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceBorderPositive
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCongruenceRows
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalGlobalQuotient

/-! # A scaled inverse for a rank-one perturbation

When Z² = m Z and p = m + 1, the matrix p I − Z acts as the
identity on the columns of Z. Hence (p I − Z)(I + Z) = p I. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalDeterminantOrder

open_ipra
open GaussianRationalSyntheticBounds (natCode natCode_congr)
open RationalBlockTriangular (matAdd matAdd_congr_matEq)
open RationalBorderScale (border)
open RationalDivision (rationalEq_of_eq)
open RationalKernelProduct (scalar_rows)
open RationalLocalExceptional (matMul_add_right)
open RationalLocalInversion (scaleMat scaleMat_congr_matEq scaleMat_one)
open RationalLocalQuotient (difference_of_sum)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub matMul_sub_left matAdd_sub_cancel)
open RationalMetricGraph (natural_sum_scale)

variable {n : ℕ} {Γ : List (Fm PTm n)} {m p Z : PTm n}

theorem rank_one_inverse (hm : Γ ⊢[PRAAx] p ≐ m+one)
    (square : Γ ⊢[PRAAx] matEq (matMul Z Z m m m) (scaleMat (natCode m) Z m m) m m) :
    Γ ⊢[PRAAx] matEq (matMul (matSub (border p m) Z m m) (matAdd (identityMat m) Z m m)
      m m m) (border p m) m m := by
  have scale := matEq_trans (scalar_rows (Γ := Γ) p Z m m)
    (scaleMat_congr_matEq (rationalEq_of_eq (natCode_congr hm)) (matEq_refl Z m m))
  have split := matEq_trans scale (matEq_trans (natural_sum_scale Z m one m m)
    (matAdd_congr_matEq (matEq_symm square) (scaleMat_one Z m m)))
  have fixed := matEq_trans (matMul_sub_left (border p m) Z Z m m m)
    (matEq_symm (difference_of_sum split))
  exact matEq_trans (matMul_add_right _ (identityMat m) Z m m m)
    (matEq_trans (matAdd_congr_matEq (matMul_id_right _ m m) fixed)
      (matAdd_sub_cancel (border p m) Z m m))

#print axioms rank_one_inverse

end LeanProofs.IPRA.Analysis.RationalDeterminantOrder
