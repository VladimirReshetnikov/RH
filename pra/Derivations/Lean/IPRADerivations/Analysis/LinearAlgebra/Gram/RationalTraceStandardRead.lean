import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceJointProjection
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceReadRepresentative

/-! # Reading a vector modulo the standard isotropic columns

The entire middle block kills the standard columns. Adding a standard
combination leaves the constraint, negative coordinate and original
coordinate unchanged. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 19000

namespace LeanProofs.IPRA.Analysis

open_ipra
open RationalBlockMatrices (vcatMat)
open RationalBlockPartitions (split_rows)
open RationalBlockTriangular (zeroMat matAdd matMul_zero_left matEq_hcatMat
  matAdd_congr_matEq matAdd_zero_left subst_zeroMat)
open RationalLocalExceptional (matMul_add_right)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {p h r d b w S W L X : PTm n}

namespace RationalIntegralPlane

private theorem split_width {X Y C a : PTm n} (dim : Γ ⊢[PRAAx] d ≐ a)
    (eq : Γ ⊢[PRAAx] matEq C (vcatMat X Y p h a) (p+h) a) :
    Γ ⊢[PRAAx] matEq (vcatMat X Y p h d) C (p+h) d := by
  ipra_rw [dim] using [subst_matEq,RationalBlockMatrices.subst_vcatMat]
  exact matEq_symm eq

theorem middle_kernel (A : PTm n) (dim : Γ ⊢[PRAAx] d ≐ p+h+(r+r))
    (width : Γ ⊢[PRAAx] b ≐ p+h) :
    let x := rows A p h r
    Γ ⊢[PRAAx] matEq (matMul (vcatMat x.pos x.negPart p h d)
      (standardColumns p h r d) b d r) (zeroMat b r) b r := by
  intro x
  have split := RationalLocalDefect.matEq_hcat_subMat (Γ := Γ) A (p+h) p h
  have both := matEq_hcatMat split (matEq_symm (RationalLocalJacobi.hcatMat_zeroMat (p+h) r r))
  have middle := split_width dim (split_rows (extend A (p+h) (r+r)) p h (p+h+(r+r)))
  have block := RationalLocalJacobi.matEq_dim_congr (.eqRefl _) dim.eqSymm both
  have eq := matEq_trans middle block
  ipra_rw [width] using [subst_matEq,subst_matMul,subst_zeroMat]
  exact matEq_trans (matMul_congr_left _ _ _ _ eq) (projection_kernel _ _ _ _ dim)

theorem unchanged {C : PTm n}
    (ker : Γ ⊢[PRAAx] matEq (matMul C S b d r) (zeroMat b r) b r)
    (split : Γ ⊢[PRAAx] matEq W (matAdd (matMul S L d r w) X d w) d w) :
    Γ ⊢[PRAAx] matEq (matMul C W b d w) (matMul C X b d w) b w := by
  have vanish := matEq_trans (matEq_symm (matMul_assoc C S L b d r w))
    (matEq_trans (matMul_congr_left L b r w ker) (matMul_zero_left b r w L))
  refine matEq_trans (matMul_congr_right C b d w split) (matEq_trans (matMul_add_right C _ X b d w) ?_)
  exact matEq_trans (matAdd_congr_matEq vanish (matEq_refl _ b w)) (matAdd_zero_left _ b w)

end RationalIntegralPlane

namespace PairedDiscriminants.FrameModel

open RationalIntegralPlane

theorem reads_standard {P N g u Z : PTm n} {z : FrameModel n}
    (chart : z.chart = coordinates P N g z.blocks h)
    (size : Γ ⊢[PRAAx] u ≐ g+one+(z.blocks+z.blocks))
    (read : Γ ⊢[PRAAx] z.reads X Z g u h w)
    (split : let d := u*h
             let r := z.blocks*h
             Γ ⊢[PRAAx] matEq W (matAdd (matMul (standardColumns (g*h) h r d) L d r w) X d w) d w) :
    Γ ⊢[PRAAx] z.reads W Z g u h w := by
  have dim : Γ ⊢[PRAAx] u*h ≐ g*h+h+(z.blocks*h+z.blocks*h) := by ipra_rw [size]; ipra_ring
  have width : Γ ⊢[PRAAx] (g+one)*h ≐ g*h+h := by ipra_ring
  unfold reads original at read ⊢
  rw [chart] at read ⊢
  exact .andI (matEq_trans (unchanged (constraint_kernel _ dim) split) read.andE₁)
    (.andI (matEq_trans (unchanged (negative_kernel _ dim) split) read.andE₂.andE₁)
      (matEq_trans (unchanged (middle_kernel _ dim width) split) read.andE₂.andE₂))

#print axioms reads_standard
#print axioms RationalIntegralPlane.middle_kernel

end PairedDiscriminants.FrameModel
end LeanProofs.IPRA.Analysis
