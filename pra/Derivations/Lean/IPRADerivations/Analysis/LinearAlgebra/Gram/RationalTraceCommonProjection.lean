import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceCommonNegative

/-! # Compare a single projection on the original middle space

For both motions it suffices to compare the metric and the map on
the kernel of the original negative coordinate. Only the level image
condition depends on the particular lift. -/

set_option autoImplicit false
set_option maxHeartbeats 940000
set_option maxRecDepth 19000

namespace LeanProofs.IPRA.Analysis

open_ipra
open RationalBlockTriangular (zeroMat)
open RationalInnerInverse (agrees on_kernel inverse kernel)
open RationalKernelComplement (fixes_kernel)
open RationalKernelGram (sameRestriction)
open RationalLiftChainExchange (metricGram_congr_matEq metricGram_right_factor)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A B L X d h m : PTm n}

theorem RationalKernelGram.on_kernel (eq : Γ ⊢[PRAAx] sameRestriction A B L h m)
    (zero : Γ ⊢[PRAAx] matEq (matMul L X h m d) (zeroMat h d) h d) :
    Γ ⊢[PRAAx] matEq (metricGram A X m d) (metricGram B X m d) d d := by
  have fixed := fixes_kernel (inverse L h m) zero
  have fix (G : PTm n) := matEq_trans
    (metricGram_congr_matEq (matEq_refl G m m) (matEq_symm fixed))
    (metricGram_right_factor G (kernel L h m) X m m d)
  exact matEq_trans (fix A)
    (matEq_trans (metricGram_congr_matEq eq (matEq_refl X m d)) (matEq_symm (fix B)))

namespace PairedDiscriminants.FrameModel

open RationalIntegralBlocks (integerRect)
open RationalBlockMatrices (vcatMat)

variable {z : FrameModel n} {g u N R Q M a S H J O W j : PTm n}

def sharedProjection (z : FrameModel n) (W H J O g u h j : PTm n) :=
  let b := (g+one)*h
  let m := u*h
  let L := z.chart.negPart
  let D := z.original (g*h) h m
  integerRect W j m ⋏ sameRestriction (metricGram H D b m) (metricGram J W j m) L h m ⋏
    agrees W (matMul O D j b m) L j h m

-- Change only the middle dimension, keeping the test matrix K and its column count r fixed.
private theorem projection_width {K b r : PTm n} (width : Γ ⊢[PRAAx] d ≐ m)
    (integral : Γ ⊢[PRAAx] integerRect W j m)
    (cmp : Γ ⊢[PRAAx] matEq (metricGram (metricGram H S b m) K m r)
      (metricGram (metricGram J W j m) K m r) r r)
    (map : Γ ⊢[PRAAx] matEq (matMul W K j m r) (matMul (matMul O S j b m) K j m r) j r) :
    Γ ⊢[PRAAx] integerRect W j d ⋏
      matEq (metricGram (metricGram H S b d) K d r) (metricGram (metricGram J W j d) K d r) r r ⋏
      matEq (matMul W K j d r) (matMul (matMul O S j b d) K j d r) j r := by
  ipra_rw [width] using [RationalIntegralBlocks.subst_integerRect, subst_matEq, subst_matMul,
    RationalMatrixTraceAndProjectors.subst_metricGram]
  exact .andI integral (.andI cmp map)

theorem restrict_projection (hn : Γ ⊢[PRAAx] le one N) (width : Γ ⊢[PRAAx] d ≐ u*h)
    (values : R = z.testValues g u h N)
    (ok : Γ ⊢[PRAAx] agrees M R Q (two*h) a d)
    (src : Γ ⊢[PRAAx] matEq (z.projected (g*h) h (u*h)) S ((g+one)*h) (u*h))
    (common : Γ ⊢[PRAAx] z.sharedProjection W H J O g u h j) :
    let T := vcatMat Q M a (two*h) d
    let b := (g+one)*h
    Γ ⊢[PRAAx] integerRect W j d ⋏
      sameRestriction (metricGram H S b d) (metricGram J W j d) T (a+two*h) d ⋏
      agrees W (matMul O S j b d) T j (a+two*h) d := by
  intro T b
  let m := u*h
  let K := kernel T (a+two*h) d
  let D := z.original (g*h) h m
  have both := original_on_kernel hn width values ok src
  have gr := RationalKernelGram.on_kernel common.andE₂.andE₁ both.andE₁
  have proj := on_kernel common.andE₂.andE₂ both.andE₁
  have cmp := matEq_trans (matEq_symm (metricGram_right_factor H S K b m d))
    (matEq_trans (metricGram_congr_matEq (matEq_refl H b b) both.andE₂)
      (matEq_trans (metricGram_right_factor H D K b m d) gr))
  have map := matEq_trans proj (matEq_trans (matMul_assoc O D K j b m d)
    (matEq_trans (matMul_congr_right O j b d (matEq_symm both.andE₂))
      (matEq_symm (matMul_assoc O S K j b m d))))
  exact projection_width (K := K) (b := b) (r := d) (S := S) (W := W) (j := j)
    (H := H) (J := J) (O := O) width common.andE₁ cmp map

#print axioms restrict_projection

end PairedDiscriminants.FrameModel

end LeanProofs.IPRA.Analysis
