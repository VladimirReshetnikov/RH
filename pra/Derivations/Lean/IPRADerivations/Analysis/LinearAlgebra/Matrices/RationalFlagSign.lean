import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalFlagFieldCharacter
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalNaturalScaling
import IPRADerivations.Analysis.RationalArithmetic.Representations.RationalCharacterDichotomy

/-! # Common flag shears with half-integral character difference

Rescale a test shear to produce a sign change whenever its original
trace difference fails the integrality test. A nonzero rational matrix
cannot be invariant under this sign change. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 19000

namespace LeanProofs.IPRA.Analysis

open_ipra
open RationalArgmin (rationalEq subst_rationalEq)
open RationalBlockTriangular (matNeg matAdd_congr_matEq matAdd_neg_cancel zeroMat matMul_zero_right)
open RationalCharacterTest (halfTurn subst_halfTurn difference_cases)
open RationalDivision (divide subtract subtract_congr subst_subtract rationalEq_refl)
open RationalLocalInversion (scaleMat scaleMat_congr_matEq scaleMat_eq_mul_left scaleMat_one)
open RationalMatrixAlgebra
open RationalSupMetric (denominatorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)} {M m k A B d U V j h : PTm n}

namespace RationalNaturalScaling

theorem zero_of_self_negative (eq : Γ ⊢[PRAAx] matEq M (matNeg M m k) m k) :
    Γ ⊢[PRAAx] matEq M (zeroMat m k) m k := by
  have dbl := matEq_trans (matEq_symm (scale_succ (Γ := Γ) one M m k))
    (matEq_trans (matAdd_congr_matEq (scaleMat_one M m k) eq) (matAdd_neg_cancel M m k))
  exact matEq_trans (matEq_symm (divide_scale two M m k Common.one_le_two))
    (matEq_trans (scaleMat_congr_matEq (rationalEq_refl _) dbl)
      (matEq_trans (scaleMat_eq_mul_left _ _ _ _) (matMul_zero_right _ _ _ _)))

#print axioms zero_of_self_negative

end RationalNaturalScaling

namespace RationalTailSystem

def signDifference (A B U V d j h : PTm n) :=
  rationalEq (subtract (rootTrace A U d j h) (rootTrace B V d j h)) halfTurn

ipra_subst signDifference [subst_rationalEq,subst_subtract,subst_rootTrace,subst_halfTurn]

theorem root_cases (A B U V d j h : PTm n) :
    let a := rootTrace A U d j h
    let b := rootTrace B V d j h
    let s := divide halfTurn (subtract a b)
    let L := scaleMat s U (j+h) d
    let R := scaleMat s V (j+h) d
    Γ ⊢[PRAAx] denominatorOf (subtract a b) ≐ one ⋎ signDifference A B L R d j h := by
  intro a b s L R
  have test := difference_cases (Γ := Γ) a b halfTurn
  have eq := subtract_congr (root_scale (Γ := Γ) s A U d j h) (root_scale s B V d j h)
  unfold signDifference
  ipra_rw [eq] using [subst_rationalEq]
  exact test

#print axioms root_cases

end RationalTailSystem
end LeanProofs.IPRA.Analysis
