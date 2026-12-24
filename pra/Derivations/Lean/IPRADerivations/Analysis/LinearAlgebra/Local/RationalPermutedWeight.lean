import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIntegralAdjugateAux
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPermutationMatrix
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.RationalPermutationSum

/-! # Positive determinant weight after permuting rows -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalPermutationMatrix

open_ipra
open RationalDivision (rationalEq_refl)
open RationalIntegralAdjugate (weight)
open RationalMatrixAlgebra (matEq_trans matEq_symm matMul_congr_right matMul_inverse_pair_left
  determinant_of_factorization)
open RationalPermutationSum (permutes)
open RationalPrimeValuation (nonzero_iff_of_rationalEq nonzero_mul_iff)

variable {n : ℕ} {Γ : List (Fm PTm n)} {f g : PTm 2} {d z : PTm n}

theorem select_weight (G : PTm n) (p : Γ ⊢[PRAAx] permutes f g d z)
    (h : Γ ⊢[PRAAx] le one (weight G d)) :
    Γ ⊢[PRAAx] le one (weight (selectRows f d z G) d) := by
  have back := matEq_trans
    (matMul_congr_right (matrix g d z) d d d (matEq_symm (mul_select G d p.andE₁)))
    (matMul_inverse_pair_left G d (mul_inverse p.andE₂.andE₁ p.andE₂.andE₂.andE₂))
  have prod := determinant_of_factorization back (rationalEq_refl _) (rationalEq_refl _)
  exact ((nonzero_mul_iff _ _).iffMp ((nonzero_iff_of_rationalEq prod).iffMp h)).andE₂

#print axioms select_weight

end LeanProofs.IPRA.Analysis.RationalPermutationMatrix
