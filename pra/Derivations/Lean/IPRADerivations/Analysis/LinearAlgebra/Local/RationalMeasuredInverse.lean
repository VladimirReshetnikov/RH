import IPRADerivations.Analysis.LinearAlgebra.Local.RationalMeasuredSlices

/-! # A weighted left inverse of a measurement

Suppose an integral map H recovers an invertible square frame F from
a rectangular measurement R. Multiplying H by the inverse of F gives
a left inverse of R with the same local bound as the inverse frame. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalGraphColumns

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalFullRankSolver (leftInverse fullColumns left_inverse)
open RationalLocalInversion (scaleMat scaleMat_mul_right wellFormedRect_scaleMat)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {p q F H R m L : PTm n}

theorem measured_inverse (hp : Γ ⊢[PRAAx] prime p)
    (full : Γ ⊢[PRAAx] fullColumns F m m)
    (back : Γ ⊢[PRAAx] matEq F (matMul H R m L m) m m)
    (hi : Γ ⊢[PRAAx] integralRect p H m L)
    (inv : Γ ⊢[PRAAx] integralRect p (scaleMat q (leftInverse F m m) m m) m m) :
    let E := matMul (leftInverse F m m) H m m L
    Γ ⊢[PRAAx] matEq (matMul E R m L m) (identityMat m) m m ⋏
      integralRect p (scaleMat q E m L) m L := by
  have e := matEq_trans (matMul_congr_right (leftInverse F m m) m m m (matEq_symm back))
    (left_inverse _ _ _ full)
  exact .andI (matEq_trans (matMul_assoc _ _ _ _ _ _ _) e)
    (integralRect_congr_matEq _ _ _ _ _ hp (wellFormedRect_scaleMat _ _ _ _)
      (matEq_symm (scaleMat_mul_right _ _ _ _ _ _))
      (integralRect_matMul _ _ _ _ _ _ hp inv hi))

#print axioms measured_inverse

end LeanProofs.IPRA.Analysis.RationalGraphColumns
