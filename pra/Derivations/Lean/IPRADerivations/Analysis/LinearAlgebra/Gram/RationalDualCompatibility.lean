import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalJointCuts
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalStackDifference
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTwoMetric
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalMotionRows

/-! # Compatibility of the two trace-dual tests

The inverse trace metric cancels on both row blocks. The tests
read a common coordinate before and after applying each map,
so their difference factors through the difference of the maps. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 9200

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.TracePair

open_ipra
open GaussianRationalRowIndependence (subst_transpose)
open GaussianRationalSyntheticBounds (natCode)
open RationalBlockTriangular (matEq_vcatMat)
open RationalLocalInversion (scaleMat subst_scaleMat scaleMat_mul_right)
open RationalLocalOptimalCarry (transpose_congr_matEq)
open RationalMatrixAlgebra
open RationalPositiveDefiniteInverse (ratInv)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalSelectedTests

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {H h N U V Z W W' L b e : PTm n}

theorem test_rows (s : TracePair n)
    (cols : Γ ⊢[PRAAx] b ≐ s.v*h) (rows : Γ ⊢[PRAAx] e ≐ two*h)
    (nz : Γ ⊢[PRAAx] nonzero (determinant (s.trace h) h))
    (move : Γ ⊢[PRAAx] s.motion H h N U Z W L) :
    Γ ⊢[PRAAx] matEq (forms H (s.tests h) b e)
      (stackRows (scaleMat (natCode N) L h b) U h b) e b := by
  ipra_rw [cols,rows] using [subst_matEq,forms,subst_matMul,subst_transpose,subst_stackRows,subst_scaleMat]
  have dim : Γ ⊢[PRAAx] two*h ≐ h+h := by ipra_ring
  have raw := matEq_trans (s.motion_rows move) (two_metric _ _ _ h (s.v*h))
  refine matEq_trans raw ?_
  ipra_rw [dim] using [subst_matEq]
  exact matEq_vcatMat (cancel_scaled_rows N L _ nz)
    (matEq_trans (cancel_scaled_rows N _ _ nz) (matEq_symm (scaleMat_mul_right _ L U h _ _)))

theorem compatible (s t : TracePair n) (x y : Side n)
    (cols : Γ ⊢[PRAAx] b ≐ s.v*h) (cols' : Γ ⊢[PRAAx] b ≐ t.v*h)
    (rows : Γ ⊢[PRAAx] e ≐ two*h)
    (reg : Γ ⊢[PRAAx] s.regular H h) (reg' : Γ ⊢[PRAAx] t.regular H h)
    (left : Γ ⊢[PRAAx] s.motion H h N U Z W L)
    (right : Γ ⊢[PRAAx] t.motion H h N V Z W' L)
    (xt : Γ ⊢[PRAAx] matEq x.tests (s.tests h) b e)
    (yt : Γ ⊢[PRAAx] matEq y.tests (t.tests h) b e) :
    Γ ⊢[PRAAx] x.compatible y H U V (correctionRows (scaleMat (natCode N) L h b) h b) b e := by
  have eq := matEq_trans (matMul_congr_left H e b b (transpose_congr_matEq xt))
    (s.test_rows cols rows reg.andE₂.andE₂.andE₁ left)
  have eq' := matEq_trans (matMul_congr_left H e b b (transpose_congr_matEq yt))
    (t.test_rows cols' rows reg'.andE₂.andE₂.andE₁ right)
  exact stack_difference eq eq' (rows.eqTrans (by ipra_ring))

#print axioms test_rows
#print axioms compatible

end LeanProofs.IPRA.Analysis.PairedDiscriminants.TracePair
