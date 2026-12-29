import IPRADerivations.Analysis.LinearAlgebra.Local.RationalApproximateInverse
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPrecisionLoss
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalFullRows

/-! # Exact rank from a scaled local section

If UV agrees with p^r I through at least r + 1 digits, then
U(p^(-r) V) agrees with I modulo p. Correcting this product gives
an exact rational section. For square U the computed inverse
therefore depends only on U, even when V depends on the precision. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace LeanProofs.IPRA.Analysis.RationalMatrixValuation

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalDivision (rationalEq_of_eq)
open RationalFullRankSolver (fullColumns leftInverse full_of_left_inverse left_inverse)
open RationalIndependentColumns (right_of_equal_width)
open RationalLocalModuleLength (pInvPow scaleMat_pPow_pInvPow)
open RationalMatrixAlgebra
open RationalMatrixScaling (scaleMat scalarMat scaleMat_congr_matEq scaleMat_eq_mul_left
  scaleMat_mul_left)
open RationalSignedInteger (natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p s r U V B m h : PTm n}

theorem rescale_near_identity (hp : Γ ⊢[PRAAx] prime p) (prec : Γ ⊢[PRAAx] le (r+one) s)
    (eq : Γ ⊢[PRAAx] modAt p s B (scalarMat (natCode (pw p r)) m) m m) :
    Γ ⊢[PRAAx] modAt p one (scaleMat (pInvPow p r) B m m) (identityMat m) m m := by
  refine cancelPowerAt (e := r) hp (congrAt hp (lowerAt prec eq) ?_ ?_)
  · exact matEq_trans (scaleMat_congr_matEq (rationalEq_of_eq (pPow_code p r).eqSymm)
      (matEq_refl _ _ _)) (scaleMat_pPow_pInvPow p r B m m hp)
  exact matEq_symm (matEq_trans (scaleMat_eq_mul_left _ _ _ _) (matMul_id_right _ _ _))

theorem scaled_section_inverse (hp : Γ ⊢[PRAAx] prime p) (prec : Γ ⊢[PRAAx] le (r+one) s)
    (sec : Γ ⊢[PRAAx] modAt p s (matMul U V m h m) (scalarMat (natCode (pw p r)) m) m m) :
    let J := correctedInverse p U (scaleMat (pInvPow p r) V h m) m h
    Γ ⊢[PRAAx] matEq (matMul U J m h m) (identityMat m) m m := by
  have eq := congrAt hp (rescale_near_identity hp prec sec)
    (scaleMat_mul_left _ _ _ _ _ _) (matEq_refl _ _ _)
  exact matEq_trans (matEq_symm (matMul_assoc _ _ _ _ _ _ _)) (near_inverse hp eq).andE₂.andE₁

theorem scaled_section_rank (hp : Γ ⊢[PRAAx] prime p) (prec : Γ ⊢[PRAAx] le (r+one) s)
    (sec : Γ ⊢[PRAAx] modAt p s (matMul U V m m m) (scalarMat (natCode (pw p r)) m) m m) :
    let J := leftInverse U m m
    Γ ⊢[PRAAx] fullColumns U m m ⋏ matEq (matMul J U m m m) (identityMat m) m m ⋏
      matEq (matMul U J m m m) (identityMat m) m m := by
  have rank := full_of_left_inverse (right_of_equal_width (.eqRefl m) (scaled_section_inverse hp prec sec))
  have ju := left_inverse U m m rank
  exact .andI rank (.andI ju (right_of_equal_width (.eqRefl m) ju))

#print axioms rescale_near_identity
#print axioms scaled_section_inverse
#print axioms scaled_section_rank

end LeanProofs.IPRA.Analysis.RationalMatrixValuation
