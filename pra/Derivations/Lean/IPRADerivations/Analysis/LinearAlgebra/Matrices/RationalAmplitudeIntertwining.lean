import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPairingKernel
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalEqualGramKernel
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalInducedMetric
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalIntertwiningAdjoint

/-! # Two compressed products detect an adjoint intertwiner

Write L = A*. To prove L U = V L, it suffices to test the two
maps on the columns of A and U* A. Indeed, the columns of the
adjoint difference U* A − A V* lie in the span of these two
families. Positive definiteness then forces that difference to
vanish, even when A has dependent columns. -/

set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 20000

namespace LeanProofs.IPRA.Analysis.RationalMetricTraceInequalities

open_ipra
open RationalBlockTriangular (zeroMat matMul_zero_right)
open RationalIndependentColumns (adjoint_gram)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram matSub matSub_self matMul_sub_left matMul_sub_right
  matSub_congr_matEq)
open RationalMetricPairing (matEq_of_matSub_zero zero_of_gram)
open RationalPositiveDefiniteInverse (ratInv ratInv_mul_right)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalSymmetricFactorization (symmetric positivePivots symmetric_positive_nonzero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {G H U V A X Y L R m s : PTm n}

theorem zero_of_adjoint_product (gs : Γ ⊢[PRAAx] symmetric G m)
    (gp : Γ ⊢[PRAAx] positivePivots G m) (hn : Γ ⊢[PRAAx] nonzero (determinant H s))
    (h : Γ ⊢[PRAAx] matEq (matMul (rectMetricAdjoint G H X m s) X s m s) (zeroMat s s) s s) :
    Γ ⊢[PRAAx] matEq X (zeroMat m s) m s := by
  have z := matEq_trans (matEq_symm (adjoint_gram G H X m s)) h
  let T := metricGram G X m s
  refine zero_of_gram gs gp (matEq_trans (matEq_symm (matMul_id_left T s s)) ?_)
  refine matEq_trans (matMul_congr_left T s s s (matEq_symm (ratInv_mul_right H s hn))) ?_
  exact matEq_trans (matMul_assoc H (ratInv H s) T s s s s)
    (matEq_trans (matMul_congr_right H s s s z) (matMul_zero_right _ _ _ _))

private theorem sub_vanishes (h : Γ ⊢[PRAAx] matEq (matMul L X s m s) (matMul R X s m s) s s) :
    Γ ⊢[PRAAx] matEq (matMul (matSub L R s m) X s m s) (zeroMat s s) s s :=
  matEq_trans (matMul_sub_left _ _ _ _ _ _)
    (matEq_trans (matSub_congr_matEq h (matEq_refl _ _ _)) (matSub_self _ _ _))

theorem equal_on_adjoint_images (gs : Γ ⊢[PRAAx] symmetric G m)
    (gp : Γ ⊢[PRAAx] positivePivots G m) (hn : Γ ⊢[PRAAx] nonzero (determinant H s))
    (lx : Γ ⊢[PRAAx] matEq (rectMetricAdjoint G H X m s) L s m)
    (ry : Γ ⊢[PRAAx] matEq (rectMetricAdjoint G H Y m s) R s m)
    (hx : Γ ⊢[PRAAx] matEq (matMul L X s m s) (matMul R X s m s) s s)
    (hy : Γ ⊢[PRAAx] matEq (matMul L Y s m s) (matMul R Y s m s) s s) :
    Γ ⊢[PRAAx] matEq L R s m := by
  have d := matEq_trans (rectMetricAdjoint_sub G H X Y m s) (matSub_congr_matEq lx ry)
  have e := matEq_trans (matMul_congr_left (matSub X Y m s) s m s d)
    (matEq_trans (matMul_sub_right _ _ _ _ _ _)
      (matEq_trans (matSub_congr_matEq (sub_vanishes hx) (sub_vanishes hy)) (matSub_self _ _ _)))
  have xy := matEq_of_matSub_zero (zero_of_adjoint_product gs gp hn e)
  exact matEq_trans (matEq_symm lx) (matEq_trans (rectMetricAdjoint_congr_matEq xy) ry)

def amplitudeLaw (G H U V A m s : PTm n) :=
  let L := rectMetricAdjoint G H A m s
  let X := matMul (rectMetricAdjoint G G U m m) A m m s
  let P := matMul L A s m s
  matEq (matMul L (matMul U A m m s) s m s) (matMul V P s s s) s s ⋏
    matEq P (matMul V (matMul L X s m s) s s s) s s

ipra_subst amplitudeLaw [subst_matEq,subst_matMul,subst_rectMetricAdjoint]

theorem adjoint_of_amplitudes (gs : Γ ⊢[PRAAx] symmetric G m)
    (gp : Γ ⊢[PRAAx] positivePivots G m) (hs : Γ ⊢[PRAAx] symmetric H s)
    (hn : Γ ⊢[PRAAx] nonzero (determinant H s))
    (iu : Γ ⊢[PRAAx] isMetricIsometry G U m) (h : Γ ⊢[PRAAx] amplitudeLaw G H U V A m s) :
    let L := rectMetricAdjoint G H A m s
    Γ ⊢[PRAAx] matEq (matMul L U s m m) (matMul V L s s m) s m := by
  intro L
  let T := rectMetricAdjoint G G U m m
  let W := rectMetricAdjoint H H V s s
  let X := matMul T A m m s
  have gn := symmetric_positive_nonzero _ _ gs gp
  have lx := matEq_trans (rectMetricAdjoint_mul G G H T A m m s gn)
    (matMul_congr_right L s m m (rectMetricAdjoint_invol G G U m m gs gn gs gn))
  have ry := matEq_trans (rectMetricAdjoint_mul G H H A W m s s hn)
    (matMul_congr_left L s s m (rectMetricAdjoint_invol H H V s s hs hn hs hn))
  refine equal_on_adjoint_images gs gp hn lx ry ?_ ?_
  · have ux := matEq_trans (matEq_symm (matMul_assoc U T A m m m s))
      (matEq_trans (matMul_congr_left A m m s (adjoint_isometry_right gn iu)) (matMul_id_left A m s))
    exact matEq_trans (matMul_assoc L U X s m m s) (matEq_trans (matMul_congr_right L s m s ux)
      (matEq_trans h.andE₂ (matEq_symm (matMul_assoc V L X s s m s))))
  · have onA := matEq_trans (matMul_assoc L U A s m m s)
      (matEq_trans h.andE₁ (matEq_symm (matMul_assoc V L A s s m s)))
    exact matEq_trans (matEq_symm (matMul_assoc _ A W s m s s))
      (matEq_trans (matMul_congr_left W s s s onA) (matMul_assoc _ A W s m s s))

theorem intertwining_of_amplitudes (gs : Γ ⊢[PRAAx] symmetric G m)
    (gp : Γ ⊢[PRAAx] positivePivots G m) (hs : Γ ⊢[PRAAx] symmetric H s)
    (hn : Γ ⊢[PRAAx] nonzero (determinant H s))
    (iu : Γ ⊢[PRAAx] isMetricIsometry G U m) (iv : Γ ⊢[PRAAx] isMetricIsometry H V s)
    (h : Γ ⊢[PRAAx] amplitudeLaw G H U V A m s) :
    Γ ⊢[PRAAx] matEq (matMul U A m m s) (matMul A V m s s) m s := by
  have gn := symmetric_positive_nonzero _ _ gs gp
  have t := adjoint_of_amplitudes gs gp hs hn iu h
  have e := intertwining_adjoint hn gn iv iu (matEq_symm t)
  have a := rectMetricAdjoint_invol G H A m s gs gn hs hn
  exact matEq_trans (matMul_congr_right U m m s (matEq_symm a))
    (matEq_trans (matEq_symm e) (matMul_congr_left V m s s a))

#print axioms intertwining_of_amplitudes
#print axioms zero_of_adjoint_product
#print axioms equal_on_adjoint_images
#print axioms adjoint_of_amplitudes

end LeanProofs.IPRA.Analysis.RationalMetricTraceInequalities
