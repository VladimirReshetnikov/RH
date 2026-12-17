import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceTestRestriction
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalKernelIntersections

/-! # The two negative coordinates vanish on the common kernel

Read the two scaled negative rows on any family killed by the
constraints and by the moving tests. The second row gives the original
negative coordinate, the first gives the transported one. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.Analysis

open_ipra
open GaussianRationalSyntheticBounds (natCode)
open RationalBlockMatrices (vcatMat)
open RationalBlockRank (unstack_zero)
open RationalBlockTriangular (matMul_vcat_left matEq_vcatMat zeroMat matMul_zero_right subst_zeroMat)
open RationalDivision (rationalEq_refl)
open RationalInnerInverse (agrees common_zero kernel_zero)
open RationalLevelBasis (cancel_scale)
open RationalLocalInversion (scaleMat scaleMat_congr_matEq scaleMat_mul_right scaleMat_eq_mul_left)
open RationalMatrixAlgebra
open RationalMetricGraph (reader last_coordinate)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {X d w N b p h Y W : PTm n}

namespace PairedDiscriminants.FrameModel

private theorem read_zero (dim : Γ ⊢[PRAAx] b ≐ p+h) (hn : Γ ⊢[PRAAx] le one N)
    (eq : Γ ⊢[PRAAx] matEq (matMul (matMul (scaleMat (natCode N) (reader p h) h b)
      (vcatMat W Y p h d) h b d) X h d w) (zeroMat h w) h w) :
    Γ ⊢[PRAAx] matEq (matMul Y X h d w) (zeroMat h w) h w := by
  have last := last_coordinate dim (matEq_refl (vcatMat W Y p h d) b d)
  have read := matEq_trans (scaleMat_mul_right (natCode N) _ _ h b d)
    (scaleMat_congr_matEq (rationalEq_refl _) last)
  have raw := matEq_trans (matEq_symm (scaleMat_mul_right _ Y X h d w))
    (matEq_trans (matMul_congr_left X h d w (matEq_symm read)) eq)
  exact cancel_scale hn (matEq_trans raw (matEq_symm (matEq_trans
    (scaleMat_eq_mul_left _ _ h w) (matMul_zero_right _ _ _ _))))

theorem negatives_zero {z : FrameModel n} {g u : PTm n}
    (hn : Γ ⊢[PRAAx] le one N)
    (vals : Γ ⊢[PRAAx] matEq (matMul (z.testValues g u h N) X (two*h) (u*h) w)
      (zeroMat (two*h) w) (two*h) w) :
    let L := z.chart.negPart
    let m := u*h
    Γ ⊢[PRAAx] matEq (matMul L X h m w) (zeroMat h w) h w ⋏
      matEq (matMul L (matMul z.motion X m m w) h m w) (zeroMat h w) h w := by
  intro L m
  have dim : Γ ⊢[PRAAx] (g+one)*h ≐ g*h+h := by ipra_ring
  have rows : Γ ⊢[PRAAx] two*h ≐ h+h := by ipra_ring
  ipra_rw [rows] at vals using [subst_matEq,subst_matMul,subst_zeroMat]
  have both := unstack_zero vals
  exact .andI (read_zero dim hn both.andE₂)
    (matEq_trans (matEq_symm (matMul_assoc L z.motion X h m m w)) (read_zero dim hn both.andE₁))

theorem common_negative {z : FrameModel n} {g u R Q M a : PTm n}
    (hn : Γ ⊢[PRAAx] le one N) (width : Γ ⊢[PRAAx] d ≐ u*h)
    (values : R = z.testValues g u h N)
    (ok : Γ ⊢[PRAAx] agrees M R Q (two*h) a d) :
    let K := RationalInnerInverse.kernel (vcatMat Q M a (two*h) d) (a+two*h) d
    let L := z.chart.negPart
    let m := u*h
    Γ ⊢[PRAAx] matEq (matMul L K h m d) (zeroMat h d) h d ⋏
      matEq (matMul L (matMul z.motion K m m d) h m d) (zeroMat h d) h d := by
  intro K L m
  have vals := common_zero ok (kernel_zero _ _ _)
  rw [values] at vals
  have rows : Γ ⊢[PRAAx] matEq (matMul (z.testValues g u h N) K (two*h) (u*h) d)
      (zeroMat (two*h) d) (two*h) d := by
    change Γ ⊢[PRAAx] matEq (matMul (z.testValues g u h N) K (two*h) d d)
      (zeroMat (two*h) d) (two*h) d at vals
    ipra_rw [←width] using [subst_matEq,subst_matMul,subst_zeroMat]
    exact vals
  exact negatives_zero hn rows

/-- Use the original negative coordinate on the common kernel in place
of the transported one. This makes the middle map independent of the motion. -/
def original (z : FrameModel n) (p h d : PTm n) :=
  vcatMat z.chart.pos z.chart.negPart p h d

theorem original_on_kernel {z : FrameModel n} {g u R Q M a S : PTm n}
    (hn : Γ ⊢[PRAAx] le one N) (width : Γ ⊢[PRAAx] d ≐ u*h)
    (values : R = z.testValues g u h N)
    (ok : Γ ⊢[PRAAx] agrees M R Q (two*h) a d)
    (src : Γ ⊢[PRAAx] matEq (z.projected (g*h) h (u*h)) S ((g+one)*h) (u*h)) :
    let K := RationalInnerInverse.kernel (vcatMat Q M a (two*h) d) (a+two*h) d
    let b := (g+one)*h
    let m := u*h
    Γ ⊢[PRAAx] matEq (matMul z.chart.negPart K h m d) (zeroMat h d) h d ⋏
      matEq (matMul S K b m d) (matMul (z.original (g*h) h m) K b m d) b d := by
  intro K b m
  have zero := common_negative hn width values ok
  refine .andI zero.andE₁ (matEq_trans (matMul_congr_left K b m d (matEq_symm src)) ?_)
  have dim : Γ ⊢[PRAAx] b ≐ g*h+h := by unfold b; ipra_ring
  have same := matEq_trans (matMul_assoc z.chart.negPart z.motion K h m m d)
    (matEq_trans zero.andE₂ (matEq_symm zero.andE₁))
  ipra_rw [dim] using [subst_matEq,subst_matMul]
  exact matEq_trans (matMul_vcat_left z.chart.pos _ K (g*h) h m d)
    (matEq_trans (matEq_vcatMat (matEq_refl _ _ _) same)
      (matEq_symm (matMul_vcat_left z.chart.pos z.chart.negPart K (g*h) h m d)))

#print axioms original_on_kernel
#print axioms common_negative
#print axioms negatives_zero

end PairedDiscriminants.FrameModel

end LeanProofs.IPRA.Analysis
