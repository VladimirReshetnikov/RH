import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalImageRetraction
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCyclicCommutation

/-! # Factor the orthogonal projector through its original columns -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalImageProjector

open_ipra

open RationalBlockTriangular (zeroMat matMul_zero_left)
open RationalMetricPairing (nonzero_det_of_left_inverse)
open RationalCyclicAction (commutes)
open RationalIndependentColumns
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricAdjoint metricAdjoint_mul metricAdjoint_invol
  metricAdjoint_eq_of_self_adjoint)
open RationalMetricTraceInequalities (orthProjector subst_orthProjector rectMetricAdjoint_congr_matEq)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalSymmetricFactorization (symmetric positivePivots symmetric_positive_nonzero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {G X P B M m k : PTm n}

def sectionMap (G X m k : PTm n) :=
  let r := selectedRank G X m k
  matMul (columnSelector G X m k r) (reader G X m k r) k r m

def projects (G X B P m k : PTm n) :=
  orthProjector G P m ⋏ matEq (matMul X B m k m) P m m ⋏ matEq (matMul P X m m k) X m k

ipra_subst projects [subst_orthProjector,subst_matEq,subst_matMul]

theorem image (X k : PTm n) (sym : Γ ⊢[PRAAx] symmetric G m) (piv : Γ ⊢[PRAAx] positivePivots G m) :
    Γ ⊢[PRAAx] projects G X (sectionMap G X m k) (selectedProjector G X m k) m k := by
  have data := selected_projector G X m k sym piv
  have fac := selected_factorization G X m k sym piv
  refine .andI data.andE₁ (.andI ?_ data.andE₂.andE₂)
  exact matEq_trans (matEq_symm (matMul_assoc _ _ _ _ _ _ _))
    (matEq_trans (matMul_congr_left _ _ _ _ fac.andE₁) (metric_right _ _ _ _))

theorem invariant (pr : Γ ⊢[PRAAx] projects G X B P m m)
    (comm : Γ ⊢[PRAAx] commutes M X m) :
    Γ ⊢[PRAAx] matEq (matMul P (matMul M P m m m) m m m) (matMul M P m m m) m m := by
  have span := matEq_trans (matMul_congr_right M m m m (matEq_symm pr.andE₂.andE₁))
    (matEq_trans (matEq_symm (matMul_assoc _ _ _ _ _ _ _))
      (matEq_trans (matMul_congr_left B m m m comm) (matMul_assoc _ _ _ _ _ _ _)))
  exact matEq_trans (matMul_congr_right _ _ _ _ span)
    (matEq_trans (fixes_product _ pr.andE₂.andE₂) (matEq_symm span))

theorem zero_image (pr : Γ ⊢[PRAAx] projects G X B P m k)
    (e : Γ ⊢[PRAAx] matEq P (zeroMat m m) m m) :
    Γ ⊢[PRAAx] matEq X (zeroMat m k) m k :=
  matEq_trans (matEq_symm pr.andE₂.andE₂)
    (matEq_trans (matMul_congr_left _ _ _ _ e) (matMul_zero_left _ _ _ _))

theorem full_image (pr : Γ ⊢[PRAAx] projects G X B P m m)
    (e : Γ ⊢[PRAAx] matEq P (identityMat m) m m) :
    Γ ⊢[PRAAx] nonzero (determinant X m) :=
  nonzero_det_of_left_inverse B X m (right_of_equal_width (.eqRefl _) (matEq_trans pr.andE₂.andE₁ e))

#print axioms image
#print axioms invariant
#print axioms zero_image
#print axioms full_image

end LeanProofs.IPRA.Analysis.RationalImageProjector
