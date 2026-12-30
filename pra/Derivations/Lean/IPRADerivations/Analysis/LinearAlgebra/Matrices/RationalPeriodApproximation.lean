import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPeriodKernel
import IPRADerivations.Analysis.RationalArithmetic.Norms.GaussianBounds.GaussianKernelComparison
import IPRADerivations.Analysis.FiniteOperations.FiniteSums.GaussianUniformFiniteSumBound

/-! # Variation of the period test with the rotation

Each rotation may use a different row combination of the periods.
The period matrix is fixed. On a column of its kernel each of the
row combinations vanishes, so only the approximation errors remain. -/

set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.RationalColumnPeak

open_ipra

open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalFiniteSum (sum subst_sum)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (bounded distanceBounded subst_bounded subst_distanceBounded)
open GaussianRationalRelativeNormAlgebra (kernelSum kernelBody kernelBody_at)
open GaussianUniformFiniteSumBound (uniform_sum_bound summandsBounded)
open RationalInnerInverse (kernel subst_kernel)
open RationalMatrixAlgebra (matMul subst_matMul)

variable {n : ℕ} {Γ : List (Fm PTm n)} {P D t R : PTm 2}
  {J b k j N M x B T : PTm n}

def periodErrors (P D t R : PTm 2) (J b k j N M x B T : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    let z := inst2 t (var 0) (Syn.shift x)
    let rows := inst2 R (var 0) (Syn.shift x)
    let K := kernel (Syn.shift J) (Syn.shift b) (Syn.shift k)
    let Z := matMul (Syn.shift J) K (Syn.shift b) (Syn.shift k) (Syn.shift k)
    distanceBounded (sum (qmul P D) (Syn.shift M) z)
      (pairedValue (matMul rows Z (one*two) (Syn.shift b) (Syn.shift k)) zero (Syn.shift j))
      (Syn.shift B) (Syn.shift T))

ipra_subst periodErrors [Syn.shift_subst,Syn.subst_shift,subst_inst2,subst_kernel,subst_matMul,
  subst_distanceBounded,subst_sum,subst_pairedValue,PTm.subst_mul,InductTactics.subst_two]

theorem period_error_bound (ht : Γ ⊢[PRAAx] le one T) (hj : Γ ⊢[PRAAx] lt j k)
    (h : Γ ⊢[PRAAx] periodErrors P D t R J b k j N M x B T) :
    Γ ⊢[PRAAx] bounded (kernelSum P D t N M x) (N*B) T := by
  refine uniform_sum_bound (kernelBody P D t) N (pairT M x) B T ht ?_
  unfold summandsBounded
  ipra_enter [hi] with [ht,hj] using [subst_bounded,subst_pairT,subst_inst2]
  have near := h.allOpen.wk.impE hi
  exact bounded_of_period ht (le_refl one) hj (distance_congr
    (kernelBody_at P D t _ _ _).eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _) near)

#print axioms period_error_bound

end LeanProofs.IPRA.Analysis.RationalColumnPeak
