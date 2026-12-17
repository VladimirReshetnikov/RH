import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalFlagOccurrence
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalKernelIntersections

/-! # Propagate leading coefficients by a kernel comparison

On the kernel of [A, −B] at width w = j+h, read the last h rows of
each coefficient family. Compare their contributions to the next
block modulo the two prefixes. Agreement on this single matrix
suffices for all pairs of leading coefficients at position j. -/

set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 17000

namespace LeanProofs.IPRA.Analysis.RationalTailSystem

open_ipra
open RationalBlockMatrices (subMat vcatMat subst_subMat subst_hcatMat)
open RationalBlockPartitions (upper lower top bot subst_upper subst_lower)
open RationalBlockTriangular (zeroMat subst_matNeg)
open RationalInnerInverse (agrees subst_agrees on_kernel image_iff_annihilator)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matMul_sub_right matSub_self matSub_congr_matEq subst_matSub)
open private matEq_subMat_zero_id from IPRADerivations.Analysis.LinearAlgebra.Local.RationalLocalDefect
open private product from IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTailSystem

variable {n : ℕ} {Γ : List (Fm PTm n)} {A B C D d j h m : PTm n}

def nextRows (L A S d j h : PTm n) :=
  let w := j+h
  matMul (matMul (matMul L (subMat A zero w d h) d d h) (lower j h) d h w) S d w (w+w)

def agreement (A B d j h : PTm n) :=
  let w := j+h
  let L := test A B d w w
  agrees (nextRows L A (upper w w) d j h) (nextRows L B (lower w w) d j h)
    (system B A d w w) d d (w+w)

ipra_subst nextRows [subst_matMul,subst_subMat,subst_lower]
ipra_subst agreement [subst_agrees,subst_nextRows,subst_upper,subst_lower,test,
  RationalInnerInverse.annihilator,subst_matSub,subst_matMul,subst_identityMat,
  RationalInnerInverse.subst_inverse,system,subst_hcatMat,subst_matNeg,subst_subMat]

theorem occurs_of_test :
    let L := test A B d j j
    (Γ ⊢[PRAAx] matEq (matMul L (leading A C d j h m) d d m)
      (matMul L (leading B D d j h m) d d m) d m) →
    (Γ ⊢[PRAAx] occurs A B C D d j h m) := by
  intro L eq
  exact image_iff_annihilator.mpr (matEq_trans (matMul_sub_right L _ _ d d m)
    (matEq_trans (matSub_congr_matEq eq (matEq_refl _ _ _)) (matSub_self _ d m)))

private theorem read_next (L A : PTm n) {S X U : PTm n}
    (sel : Γ ⊢[PRAAx] matEq (matMul S X (j+h) (j+h+(j+h)) m) (vcatMat U C j h m) (j+h) m) :
    let w := j+h
    Γ ⊢[PRAAx] matEq (matMul (nextRows L A S d j h) X d (w+w) m)
      (matMul L (leading A C d w h m) d d m) d m := by
  intro w
  let R := matMul L (subMat A zero w d h) d d h
  have low := matEq_trans (matMul_congr_right (lower j h) h w m sel) (bot U C j h m)
  refine matEq_trans (matMul_assoc _ S X d w (w+w) m) ?_
  exact matEq_trans (matMul_assoc R _ _ d h w m)
    (matEq_trans (matMul_congr_right R d h m low) (matMul_assoc L _ C d d h m))

theorem advance_columns {U V : PTm n}
    (agree : Γ ⊢[PRAAx] agreement A B d j h)
    (eq : Γ ⊢[PRAAx] matEq (matMul A (vcatMat U C j h m) d (j+h) m)
      (matMul B (vcatMat V D j h m) d (j+h) m) d m) :
    Γ ⊢[PRAAx] occurs A B C D d (j+h) h m := by
  let w := j+h
  let X := vcatMat U C j h m
  let Y := vcatMat V D j h m
  let L := test A B d w w
  have right := matMul_congr_left Y d w m (matEq_subMat_zero_id (Γ := Γ) B d w)
  have ker := matEq_trans (product B A X Y d w m w)
    (matEq_trans (matSub_congr_matEq eq right) (matSub_self _ d m))
  have next := on_kernel agree ker
  exact occurs_of_test (matEq_trans (matEq_symm (read_next L A (top X Y w w m)))
    (matEq_trans next (read_next L B (bot X Y w w m))))

theorem advance_occurrence (agree : Γ ⊢[PRAAx] agreement A B d j h)
    (prior : Γ ⊢[PRAAx] occurs A B C D d j h m) :
    Γ ⊢[PRAAx] occurs A B C D d (j+h) h m :=
  advance_columns agree (occurrence_columns prior)

#print axioms occurs_of_test
#print axioms advance_columns
#print axioms advance_occurrence

end LeanProofs.IPRA.Analysis.RationalTailSystem
