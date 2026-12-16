import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLevelStationary
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLevelLengthDrop

/-! # Track the length bound and recover the initial kernel condition -/

set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 10600

namespace LeanProofs.IPRA.Analysis.RationalLatticeBox

open_ipra
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open RationalArgmin (rationalEq rationalLE subst_rationalEq subst_rationalLE)
open RationalBlockTriangular (zeroMat subst_zeroMat)
open RationalDeterminantPrimeIntegral (integerMatrix subst_integerMatrix)
open RationalIntegralBlocks (integerRect subst_integerRect integer_mul)
open RationalLocalInversion (scaleMat subst_scaleMat)
open RationalMatrixAlgebra
open RationalPositiveDefiniteInverse (quadForm subst_quadForm)
open RationalSymmetricFactorization (symmetric positivePivots subst_symmetric subst_positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)} {G U A M m X Y Z k T : PTm n}

def descent (G A X m T k Y : PTm n) :=
  integerRect Y m one ⋏ le (k+squaredLength G Y m) T ⋏
    (matEq (matMul A Y m m one) (zeroMat m one) m one ⟶
      matEq (matMul A X m m one) (zeroMat m one) m one)

ipra_subst descent [subst_integerRect,subst_squaredLength,subst_matEq,subst_matMul,subst_zeroMat]

theorem descend (sg : Γ ⊢[PRAAx] symmetric G m) (pg : Γ ⊢[PRAAx] positivePivots G m)
    (ig : Γ ⊢[PRAAx] integerMatrix G m) (hm : Γ ⊢[PRAAx] lt two M)
    (h : Γ ⊢[PRAAx] levelIsometry G U A M m) (step : Γ ⊢[PRAAx] lt k T)
    (d : Γ ⊢[PRAAx] descent G A X m T k Y) :
    Γ ⊢[PRAAx] descent G A X m T (succ k) (matMul A Y m m one) := by
  have pos : Γ ⊢[PRAAx] le one M := by ipra_le! with [hm]
  have cap := length_drop hm (contraction sg pg ig h d.andE₁) d.andE₂.andE₁ step
  refine .andI (integer_mul h.andE₁ d.andE₁) (.andI cap (.impI ?_))
  exact d.andE₂.andE₂.wk.impE (stationary sg.wk pg.wk pos.wk h.wk .hyp0)

theorem descent_end (sg : Γ ⊢[PRAAx] symmetric G m) (pg : Γ ⊢[PRAAx] positivePivots G m)
    (ig : Γ ⊢[PRAAx] integerMatrix G m) (d : Γ ⊢[PRAAx] descent G A X m T T Y) :
    Γ ⊢[PRAAx] matEq (matMul A X m m one) (zeroMat m one) m one := by
  have van : Γ ⊢[PRAAx] le (squaredLength G Y m) zero := by ipra_le! with [d.andE₂.andE₁]
  have nil := length_zero sg pg ig d.andE₁ van
  exact d.andE₂.andE₂.impE (matEq_trans (matMul_congr_right A m m one nil)
    (RationalBlockTriangular.matMul_zero_right m m one A))

#print axioms descend
#print axioms descent_end

end LeanProofs.IPRA.Analysis.RationalLatticeBox
