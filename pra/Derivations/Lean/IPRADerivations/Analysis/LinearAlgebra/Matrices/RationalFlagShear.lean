import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalFlagAgreement
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPrefixKernel
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTraceTests

/-! # Common square-zero transformations on two flags

The kernel of the joint column matrix supplies the common image,
and the annihilator supplies a linear form killing both prefixes.
Insert any rectangular matrix between these two projections.
The trace on the adjacent block is the corresponding dual test. -/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.Analysis.RationalTailSystem

open_ipra
open RationalBlockMatrices (subMat subst_subMat)
open RationalBlockPartitions (upper lower subst_lower split_rows)
open RationalBlockTriangular (zeroMat subst_zeroMat matMul_zero_left matMul_zero_right)
open RationalInnerInverse (kernel kernel_zero)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matTrace subst_matTrace matTrace_congr_matEq
  matTrace_mul_cyclic)
open RationalMetricPairing (matEq_of_matSub_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A B U V d w : PTm n}

def commonShear (A B U V d w : PTm n) :=
  matEq (matMul A U d w d) (matMul B V d w d) d d ⋏
    matEq (matMul U A w d w) (zeroMat w w) w w ⋏
    matEq (matMul V B w d w) (zeroMat w w) w w

def rootTrace (A U d j h : PTm n) :=
  let w := j+h
  matTrace (matMul (matMul (lower j h) U h w d) (subMat A zero w d h) h d h) h

ipra_subst commonShear [subst_matEq,subst_matMul,subst_zeroMat]
ipra_subst rootTrace [subst_matTrace,subst_matMul,subst_lower,subst_subMat]

def shearRows (S P W L d w : PTm n) :=
  matMul (matMul S (matMul P W (w+w) (w+w) d) w (w+w) d) L w d d

theorem common_shear_of_projections {A B P L d w : PTm n} (W : PTm n)
    (ker : Γ ⊢[PRAAx] matEq (matMul (system B A d w w) P d (w+w) (w+w))
      (zeroMat d (w+w)) d (w+w))
    (kills : Γ ⊢[PRAAx] kills L A d w ⋏ kills L B d w) :
    Γ ⊢[PRAAx] commonShear A B (shearRows (upper w w) P W L d w)
      (shearRows (lower w w) P W L d w) d w := by
  let K := system B A d w w
  let Z := matMul P W (w+w) (w+w) d
  let X := matMul (upper w w) Z w (w+w) d
  let Y := matMul (lower w w) Z w (w+w) d
  have nil := matEq_trans (matEq_symm (matMul_assoc (Γ := Γ) K P W d (w+w) (w+w) d))
    (matEq_trans (matMul_congr_left W d (w+w) d ker) (matMul_zero_left _ _ _ _))
  have same := matEq_of_matSub_zero (matEq_trans (matEq_symm (joint_product A B X Y d w d))
    (matEq_trans (matMul_congr_right K d (w+w) d (matEq_symm (split_rows Z w w d))) nil))
  refine .andI (matEq_trans (matEq_symm (matMul_assoc A X L d w d d))
    (matEq_trans (matMul_congr_left L d d d same) (matMul_assoc B Y L d w d d))) (.andI ?_ ?_)
  · exact matEq_trans (matMul_assoc X L A w d d w)
      (matEq_trans (matMul_congr_right X w d w kills.andE₁) (matMul_zero_right _ _ _ _))
  exact matEq_trans (matMul_assoc Y L B w d d w)
    (matEq_trans (matMul_congr_right Y w d w kills.andE₂) (matMul_zero_right _ _ _ _))

theorem common_shear (A B W d w : PTm n) :
    let P := kernel (system B A d w w) d (w+w)
    let L := test A B d w w
    let U := shearRows (upper w w) P W L d w
    let V := shearRows (lower w w) P W L d w
    Γ ⊢[PRAAx] commonShear A B U V d w :=
  common_shear_of_projections W (kernel_zero _ _ _) (test_zero A B d w w)

theorem shear_trace (A S P W L d j h : PTm n) :
    let w := j+h
    Γ ⊢[PRAAx] matTrace (matMul (matMul (nextRows L A S d j h) P d (w+w) (w+w)) W d (w+w) d) d
      ≐ rootTrace A (shearRows S P W L d w) d j h := by
  intro w
  let D := subMat A zero w d h
  let H := lower j h
  let T := matMul L D d d h
  let R := matMul T H d h w
  let Z := matMul P W (w+w) (w+w) d
  let X := matMul S Z w (w+w) d
  let Y := matMul H X h w d
  refine (matTrace_congr_matEq (matMul_assoc _ P W d (w+w) (w+w) d)).eqTrans ?_
  refine (matTrace_congr_matEq (matMul_assoc R S Z d w (w+w) d)).eqTrans ?_
  refine (matTrace_congr_matEq (matMul_assoc T H X d h w d)).eqTrans ?_
  refine (matTrace_mul_cyclic T Y d h).eqTrans ?_
  refine (matTrace_congr_matEq (matMul_assoc Y L D h d d h)).eqSymm.eqTrans ?_
  exact matTrace_congr_matEq (matMul_congr_left D h d h (matMul_assoc H X L h w d d))

#print axioms common_shear_of_projections
#print axioms common_shear
#print axioms shear_trace

end LeanProofs.IPRA.Analysis.RationalTailSystem
