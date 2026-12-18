import IPRADerivations.Analysis.LinearAlgebra.Local.RationalKernelSplitting
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIntegralProduct
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalRestrictedTarget
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalBlockLeftInverse
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalFullRows

/-! # Integral inputs satisfying homogeneous rational constraints

The integral splitting gives a single basis for the kernel at every
prime. Its local saturated columns remain in the kernel, so testing
an operator on the original basis suffices. -/

set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 14500

namespace LeanProofs.IPRA.Analysis.RationalIntegralSplitting

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalBlockLeftInverse (prefix_inverse)
open RationalBlockTriangular (zeroMat matMul_zero_left)
open RationalFullRankSolver (fullColumns full_of_left_inverse leftInverse left_inverse)
open RationalIndependentColumns (right_of_equal_width)
open RationalIntegralBlocks (integral_of_integer)
open RationalLocalLattice (rowBasis rowBasisSpan row_basis_full width_le
  rowBasis_span_eq rowBasisSpan_integral)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {p B F X A b m d t r : PTm n}

theorem head_full (B b m : PTm n) :
    Γ ⊢[PRAAx] fullColumns (head B b m) m (nullity B b m) := by
  have h := construct (Γ := Γ) B b m
  unfold splitting at h
  ipra_rcases h as ⟨_,_,_,_,_,_,_,inv,_⟩
  exact full_of_left_inverse (prefix_inverse _ _ _ _ _ _ inv)

theorem head_zero (B b m : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul B (head B b m) b m (nullity B b m))
      (zeroMat b (nullity B b m)) b (nullity B b m) :=
  (construct B b m).andE₂.andE₂.andE₂.andE₂.andE₂.andE₁

theorem saturated_columns (hp : Γ ⊢[PRAAx] prime p)
    (hf : Γ ⊢[PRAAx] fullColumns F m d) :
    Γ ⊢[PRAAx] matEq (matMul F (leftInverse (rowBasis p F m d) d d) m d d)
      (rowBasisSpan p F m d) m d := by
  let S := rowBasisSpan p F m d
  let R := rowBasis p F m d
  let T := leftInverse R d d
  have inv := right_of_equal_width (.eqRefl _) (left_inverse R d d (row_basis_full hp hf))
  exact matEq_trans (matMul_congr_left T m d d (rowBasis_span_eq p F m d hp (width_le hf)))
    (matEq_trans (matMul_assoc S R T m d d d)
      (matEq_trans (matMul_congr_right S m d d inv) (matMul_id_right S m d)))

theorem saturated_zero (hp : Γ ⊢[PRAAx] prime p)
    (hf : Γ ⊢[PRAAx] fullColumns F m d)
    (hb : Γ ⊢[PRAAx] matEq (matMul B F b m d) (zeroMat b d) b d) :
    Γ ⊢[PRAAx] matEq (matMul B (rowBasisSpan p F m d) b m d) (zeroMat b d) b d := by
  let T := leftInverse (rowBasis p F m d) d d
  exact matEq_trans (matMul_congr_right B b m d (matEq_symm (saturated_columns hp hf)))
    (matEq_trans (matEq_symm (matMul_assoc B F T b m d d))
      (matEq_trans (matMul_congr_left T b d d hb) (matMul_zero_left _ _ _ _)))

theorem integral_on_kernel (hp : Γ ⊢[PRAAx] prime p)
    (ha : Γ ⊢[PRAAx] integralRect p (matMul A (head B b m) r m (nullity B b m)) r (nullity B b m))
    (hx : Γ ⊢[PRAAx] integralRect p X m t)
    (eq : Γ ⊢[PRAAx] matEq (matMul B X b m t) (zeroMat b t) b t) :
    Γ ⊢[PRAAx] integralRect p (matMul A X r m t) r t := by
  let d := nullity B b m
  let F := head B b m
  let W := matMul (coords B b m) X d m t
  have split := construct (Γ := Γ) B b m
  have iw := integralRect_matMul _ _ _ _ _ _ hp
    (integral_of_integer hp split.andE₂.andE₂.andE₂.andE₁) hx
  have prod := matEq_trans (matMul_assoc A F W r m d t)
    (matMul_congr_right A r m t (recover split eq))
  exact integralRect_congr_matEq _ _ _ _ _ hp (wellFormedRect_matMul _ _ _ _ _) (matEq_symm prod)
    (integralRect_matMul _ _ _ _ _ _ hp ha iw)

theorem integral_saturated (hp : Γ ⊢[PRAAx] prime p)
    (ha : Γ ⊢[PRAAx] integralRect p (matMul A (head B b m) r m (nullity B b m)) r (nullity B b m)) :
    let d := nullity B b m
    Γ ⊢[PRAAx] integralRect p (matMul A (rowBasisSpan p (head B b m) m d) r m d) r d := by
  have hf := head_full (Γ := Γ) B b m
  exact integral_on_kernel hp ha (rowBasisSpan_integral _ _ _ _ hp (width_le hf))
    (saturated_zero hp hf (head_zero B b m))

#print axioms head_full
#print axioms saturated_zero
#print axioms integral_on_kernel
#print axioms integral_saturated

end LeanProofs.IPRA.Analysis.RationalIntegralSplitting
