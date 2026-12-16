import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockPartitions
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixTraceAndProjectors

/-! # The split metric on three row blocks

The outer blocks form a hyperbolic pair. The middle block carries G. -/

set_option autoImplicit false
set_option maxHeartbeats 430000

namespace LeanProofs.IPRA.Analysis.RationalSplitColumn

open_ipra
open GaussianRationalRowIndependence (transpose subst_transpose)
open RationalBlockMatrices (vcatMat hcatMat subst_vcatMat subst_hcatMat)
open RationalBlockPartitions (upper lower subst_upper subst_lower top bot)
open RationalBlockTriangular (zeroMat subst_zeroMat matAdd subst_matAdd matMul_vcat_left
  matEq_vcatMat matMul_hcat_vcat matAdd_congr_matEq matMul_zero_left matAdd_zero_left matAdd_zero_right)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram subst_metricGram)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def stack (R A J p b t : PTm n) := vcatMat R (vcatMat A J b p t) p (b+p) t

def metric (G p b : PTm n) :=
  stack (hcatMat (zeroMat p p) (lower b p) p p (b+p))
    (hcatMat (zeroMat b p) (hcatMat G (zeroMat b p) b b p) b p (b+p))
    (upper p (b+p)) p b (p+(b+p))

def form (G R A J p b t : PTm n) :=
  matAdd (matAdd (matMul (transpose R p t) J t p t) (matMul (transpose J p t) R t p t) t t)
    (metricGram G A b t) t t

ipra_subst stack [subst_vcatMat]
ipra_subst metric [subst_stack,subst_hcatMat,subst_zeroMat,subst_upper,subst_lower]
ipra_subst form [subst_matAdd,subst_matMul,subst_transpose,subst_metricGram]

private theorem drop_zero (X Y Z a c d t : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul (hcatMat (zeroMat a c) X a c d) (vcatMat Y Z c d t) a (c+d) t)
      (matMul X Z a d t) a t :=
  matEq_trans (matMul_hcat_vcat _ X Y Z a c d t)
    (matEq_trans (matAdd_congr_matEq (matMul_zero_left a c t Y) (matEq_refl _ a t))
      (matAdd_zero_left _ a t))

theorem metric_mul (G R A J p b t : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul (metric G p b) (stack R A J p b t) (p+(b+p)) (p+(b+p)) t)
      (stack J (matMul G A b b t) R p b t) (p+(b+p)) t := by
  refine matEq_trans (matMul_vcat_left _ _ _ p (b+p) (p+(b+p)) t) (matEq_vcatMat ?_ ?_)
  · exact matEq_trans (drop_zero _ R _ p p (b+p) t) (bot A J b p t)
  refine matEq_trans (matMul_vcat_left _ _ _ b p (p+(b+p)) t) (matEq_vcatMat ?_ (top R _ p (b+p) t))
  refine matEq_trans (drop_zero _ R _ b p (b+p) t) ?_
  exact matEq_trans (matMul_hcat_vcat G _ A J b b p t)
    (matEq_trans (matAdd_congr_matEq (matEq_refl _ b t) (matMul_zero_left b p t J))
      (matAdd_zero_right _ b t))

#print axioms metric_mul

end LeanProofs.IPRA.Analysis.RationalSplitColumn
