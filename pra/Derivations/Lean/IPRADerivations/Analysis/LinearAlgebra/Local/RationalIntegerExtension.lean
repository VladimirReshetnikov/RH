import IPRADerivations.Analysis.LinearAlgebra.Local.RationalGlobalScale
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIntegralProduct
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalLeftInverse

/-! # Realize prescribed rational values by one scaled integer map

Extend a list of values along a full column rank matrix using its
computed left inverse. Scale the extension at every prime together.
The resulting scalar is nonzero even if all values vanish. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace LeanProofs.IPRA.Analysis.RationalMatrixValuation

open_ipra
open RationalAlgebra (multiply_commutative)
open RationalDivision (rationalEq_of_eq rationalEq_refl)
open RationalFullRankSolver (fullColumns leftInverse subst_leftInverse left_inverse)
open RationalIntegralBlocks (integerRect rectTests integer_of_rectTests)
open RationalLocalInversion (scaleMat subst_scaleMat scaleMat_scaleMat scaleMat_mul_right
  scaleMat_congr_matEq)
open RationalMatrixAlgebra
open RationalPrimeValuation (nonzero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {Y T m b r : PTm n}

theorem integer_globalScale (A m b : PTm n) :
    Γ ⊢[PRAAx] integerRect (scaleMat (globalScale A m b) A m b) m b := by
  apply integer_of_rectTests
  unfold rectTests
  ipra_enter [_limit,hp] using [subst_integralRect,subst_scaleMat,subst_globalScale]
  exact integral_globalScale _ _ _ hp

theorem scale_comm (c a Z m s : PTm n) :
    Γ ⊢[PRAAx] matEq (scaleMat c (scaleMat a Z m s) m s) (scaleMat a (scaleMat c Z m s) m s) m s :=
  matEq_trans (scaleMat_scaleMat _ _ _ _ _)
    (matEq_trans (scaleMat_congr_matEq (rationalEq_of_eq (multiply_commutative _ _)) (matEq_refl Z m s))
      (matEq_symm (scaleMat_scaleMat _ _ _ _ _)))

def extension (T Y m b r : PTm n) := matMul T (leftInverse Y b r) m r b

def multiplier (T Y m b r : PTm n) := globalScale (extension T Y m b r) m b

def integerExtension (T Y m b r : PTm n) :=
  scaleMat (multiplier T Y m b r) (extension T Y m b r) m b

ipra_subst extension [subst_matMul,subst_leftInverse]
ipra_subst multiplier [subst_globalScale,subst_extension]
ipra_subst integerExtension [subst_scaleMat,subst_multiplier,subst_extension]

theorem extends_values (T m : PTm n) (rank : Γ ⊢[PRAAx] fullColumns Y b r) :
    Γ ⊢[PRAAx] matEq (matMul (extension T Y m b r) Y m b r) T m r :=
  matEq_trans (matMul_assoc _ _ _ _ _ _ _)
    (matEq_trans (matMul_congr_right T m r r (left_inverse Y b r rank)) (matMul_id_right _ _ _))

theorem integer_extension (T m : PTm n) (rank : Γ ⊢[PRAAx] fullColumns Y b r) :
    let a := multiplier T Y m b r
    let E := integerExtension T Y m b r
    Γ ⊢[PRAAx] nonzero a ⋏ integerRect E m b ⋏
      matEq (scaleMat a T m r) (matMul E Y m b r) m r := by
  intro a E
  exact .andI (globalScale_nonzero _ _ _) (.andI (integer_globalScale _ _ _)
    (matEq_symm (matEq_trans (scaleMat_mul_right _ _ _ _ _ _)
      (scaleMat_congr_matEq (rationalEq_refl _) (extends_values T m rank)))))

theorem scaled_extension {A V s c : PTm n} (rank : Γ ⊢[PRAAx] fullColumns Y b r) :
    let Z := scaleMat c A m s
    let T := matMul Z V m s r
    let a := multiplier T Y m b r
    let E := integerExtension T Y m b r
    Γ ⊢[PRAAx] nonzero a ⋏ integerRect E m b ⋏
      matEq (matMul (scaleMat c (scaleMat a A m s) m s) V m s r) (matMul E Y m b r) m r := by
  intro Z T a E
  have h := integer_extension T m rank
  exact .andI h.andE₁ (.andI h.andE₂.andE₁
    (matEq_trans (matMul_congr_left V m s r (scale_comm c a A m s))
      (matEq_trans (scaleMat_mul_right _ _ _ _ _ _) h.andE₂.andE₂)))

#print axioms integer_globalScale
#print axioms scale_comm
#print axioms integer_extension
#print axioms scaled_extension

end LeanProofs.IPRA.Analysis.RationalMatrixValuation
