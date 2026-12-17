import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalFieldAnnihilator
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalFlagShear

/-! # Change both projections in the adjacent block comparison

The new left projection must preserve the old annihilator. The new
right projection must fix the old joint kernel. Both identities
follow from the form of the projections, independently of how the
two retractions were computed. -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 17000

namespace LeanProofs.IPRA.Analysis.RationalTailSystem

open_ipra
open RationalBlockMatrices (subMat)
open RationalBlockPartitions (upper lower)
open RationalBlockRank (projection projection_fixed leftProjection scan)
open RationalInnerInverse (annihilator_zero kernel kernel_zero residual_fixed)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {L P Q K A B d j h u v : PTm n}

private theorem recover_test (A S : PTm n)
    (left : Γ ⊢[PRAAx] matEq (matMul Q L d d d) Q d d) :
    let w := j+h
    let m := w+w
    (Γ ⊢[PRAAx] matEq (matMul P K m m m) K m m) →
    (Γ ⊢[PRAAx] matEq
      (matMul Q (matMul (matMul (nextRows L A S d j h) P d m m) K d m m) d d m)
      (matMul (nextRows Q A S d j h) K d m m) d m) := by
  intro w m right
  let X := subMat A zero w d h
  let H := lower j h
  let R := matMul L X d d h
  let T := matMul R H d h w
  let Y := nextRows L A S d j h
  have hit := matEq_trans (matMul_assoc Y P K d m m m) (matMul_congr_right Y d m m right)
  refine matEq_trans (matMul_congr_right Q d d m hit) ?_
  refine matEq_trans (matEq_symm (matMul_assoc Q Y K d d m m)) (matMul_congr_left K d m m ?_)
  refine matEq_trans (matEq_symm (matMul_assoc Q T S d d w m)) (matMul_congr_left S d w m ?_)
  refine matEq_trans (matEq_symm (matMul_assoc Q R H d d h w)) (matMul_congr_left H d h w ?_)
  exact matEq_trans (matEq_symm (matMul_assoc Q L X d d d h)) (matMul_congr_left X d d h left)

theorem agreement_of_projections
    (left : Γ ⊢[PRAAx] matEq (matMul (test A B d (j+h) (j+h)) L d d d)
      (test A B d (j+h) (j+h)) d d) :
    let w := j+h
    let m := w+w
    let K := kernel (system B A d w w) d m
    (Γ ⊢[PRAAx] matEq (matMul P K m m m) K m m) →
    (Γ ⊢[PRAAx] matEq (matMul (nextRows L A (upper w w) d j h) P d m m)
      (matMul (nextRows L B (lower w w) d j h) P d m m) d m) →
    (Γ ⊢[PRAAx] agreement A B d j h) := by
  intro w m K right eq
  have both := matMul_congr_right (test A B d w w) d d m (matMul_congr_left K d m m eq)
  exact matEq_trans (matEq_symm (recover_test (j := j) (h := h) A (upper w w) left right))
    (matEq_trans both (recover_test (j := j) (h := h) B (lower w w) left right))

theorem agreement_of_block_projections (cols : Γ ⊢[PRAAx] j+h+(j+h) ≐ v*h) :
    let d := u*h
    let w := j+h
    let m := w+w
    let P := projection (system B A d w w) u v h
    let L := leftProjection (system A B d w w) u v h
    (Γ ⊢[PRAAx] matEq (matMul (nextRows L A (upper w w) d j h) P d m m)
      (matMul (nextRows L B (lower w w) d j h) P d m m) d m) →
    (Γ ⊢[PRAAx] agreement A B d j h) := by
  intro d w m P L eq
  let X := system A B d w w
  let Y := system B A d w w
  let K := kernel Y d m
  have left : Γ ⊢[PRAAx] matEq (matMul (test A B d w w) L d d d) (test A B d w w) d d := by
    have nil : Γ ⊢[PRAAx] matEq (matMul (test A B d w w) X d d (v*h))
        (RationalBlockTriangular.zeroMat d (v*h)) d (v*h) := by
      ipra_rw [← cols] using [subst_matEq,subst_matMul,RationalBlockTriangular.subst_zeroMat]
      exact annihilator_zero X d m
    exact residual_fixed (fstT (scan X u v h v)) nil
  have right : Γ ⊢[PRAAx] matEq (matMul P K m m m) K m m := by
    have ker := kernel_zero (Γ := Γ) Y d m
    unfold m w at ker
    ipra_rw [cols] at ker using [subst_matEq,subst_matMul,RationalInnerInverse.subst_kernel,
      RationalBlockTriangular.subst_zeroMat]
    unfold K m w
    ipra_rw [cols] using [subst_matEq,subst_matMul,RationalInnerInverse.subst_kernel]
    exact projection_fixed ker
  exact agreement_of_projections left right eq

#print axioms agreement_of_projections
#print axioms agreement_of_block_projections

end LeanProofs.IPRA.Analysis.RationalTailSystem
