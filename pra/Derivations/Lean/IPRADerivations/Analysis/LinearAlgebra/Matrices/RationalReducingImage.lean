import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalImageCommutation
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalImageStability

/-! # Commutation from invariance of rectangular column spans

It suffices that both an operator and its adjoint preserve the span
of the chosen columns. The columns need not be independent when the
projector and its factorization are already given. -/

set_option autoImplicit false
set_option maxHeartbeats 690000

namespace LeanProofs.IPRA.Analysis.RationalImageProjector

open_ipra
open RationalCyclicAction (commutes)
open RationalIndependentColumns (fixes_product metricLeft metric_right)
open RationalInnerInverse (inImage image_apply of_factor)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricAdjoint metricAdjoint_invol metricAdjoint_eq_of_self_adjoint
  metricProjector metricProjector_mul_V metricGram)
open RationalMetricTraceInequalities (orthProjector_metricProjector)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalSymmetricFactorization (symmetric)

variable {n : ℕ} {Γ : List (Fm PTm n)} {G V B P M N m k : PTm n}

theorem invariant_image (pr : Γ ⊢[PRAAx] projects G V B P m k)
    (stable : Γ ⊢[PRAAx] inImage V (matMul M V m m k) m k k) :
    Γ ⊢[PRAAx] matEq (matMul P (matMul M P m m m) m m m) (matMul M P m m m) m m := by
  have span := image_apply stable (of_factor (matEq_symm pr.andE₂.andE₁))
  exact matEq_trans (matMul_congr_right P m m m span)
    (matEq_trans (fixes_product _ pr.andE₂.andE₂) (matEq_symm span))

theorem commutes_of_stable (sym : Γ ⊢[PRAAx] symmetric G m)
    (nz : Γ ⊢[PRAAx] nonzero (determinant G m))
    (pr : Γ ⊢[PRAAx] projects G V B P m k)
    (adj : Γ ⊢[PRAAx] matEq (metricAdjoint G M m) N m m)
    (forward : Γ ⊢[PRAAx] inImage V (matMul M V m m k) m k k)
    (back : Γ ⊢[PRAAx] inImage V (matMul N V m m k) m k k) :
    Γ ⊢[PRAAx] commutes M P m := by
  have p := metricAdjoint_eq_of_self_adjoint G P m nz pr.andE₁.andE₂
  have reverse := matEq_trans (matEq_symm (adjoint_congr G adj)) (metricAdjoint_invol G M m sym nz)
  have left := adjoint_product nz reverse p
  have both := adjoint_product nz p left
  exact matEq_trans (matEq_symm (invariant_image pr forward))
    (matEq_trans (matEq_symm (matMul_assoc P M P m m m m))
      (matEq_trans (matEq_symm both) (matEq_trans (adjoint_congr G (invariant_image pr back)) left)))

theorem metric_projects (sym : Γ ⊢[PRAAx] symmetric G m)
    (nz : Γ ⊢[PRAAx] nonzero (determinant (metricGram G V m k) k)) :
    Γ ⊢[PRAAx] projects G V (metricLeft G V m k) (metricProjector G V m k) m k :=
  .andI (orthProjector_metricProjector _ _ _ _ sym nz)
    (.andI (metric_right _ _ _ _) (metricProjector_mul_V _ _ _ _ nz))

theorem commutes_metric (sym : Γ ⊢[PRAAx] symmetric G m)
    (hn : Γ ⊢[PRAAx] nonzero (determinant G m))
    (nz : Γ ⊢[PRAAx] nonzero (determinant (metricGram G V m k) k))
    (forward : Γ ⊢[PRAAx] inImage V (matMul M V m m k) m k k)
    (back : Γ ⊢[PRAAx] inImage V (matMul (metricAdjoint G M m) V m m k) m k k) :
    Γ ⊢[PRAAx] commutes M (metricProjector G V m k) m :=
  commutes_of_stable sym hn (metric_projects sym nz) (matEq_refl _ _ _) forward back

#print axioms invariant_image
#print axioms commutes_of_stable
#print axioms commutes_metric

end LeanProofs.IPRA.Analysis.RationalImageProjector
