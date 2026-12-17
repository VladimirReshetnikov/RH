import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalImageProjector

/-! # An operator and its adjoint preserving the image give a commuting projector -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalImageProjector

open_ipra

open RationalCyclicAction (commutes)
open RationalIndependentColumns
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricAdjoint metricAdjoint_mul metricAdjoint_invol
  metricAdjoint_eq_of_self_adjoint)
open RationalMetricTraceInequalities (orthProjector subst_orthProjector rectMetricAdjoint_congr_matEq)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalSymmetricFactorization (symmetric positivePivots symmetric_positive_nonzero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {G X P B M N m : PTm n}

theorem adjoint_congr (G : PTm n) (eq : Γ ⊢[PRAAx] matEq M N m m) :
    Γ ⊢[PRAAx] matEq (metricAdjoint G M m) (metricAdjoint G N m) m m :=
  rectMetricAdjoint_congr_matEq eq

theorem adjoint_product (nz : Γ ⊢[PRAAx] nonzero (determinant G m))
    {A D : PTm n}
    (a : Γ ⊢[PRAAx] matEq (metricAdjoint G M m) A m m)
    (b : Γ ⊢[PRAAx] matEq (metricAdjoint G N m) D m m) :
    Γ ⊢[PRAAx] matEq (metricAdjoint G (matMul M N m m m) m) (matMul D A m m m) m m :=
  matEq_trans (metricAdjoint_mul _ _ _ _ nz)
    (matEq_trans (matMul_congr_left _ _ _ _ b) (matMul_congr_right _ _ _ _ a))

theorem commutation (sym : Γ ⊢[PRAAx] symmetric G m)
    (nz : Γ ⊢[PRAAx] nonzero (determinant G m))
    (pr : Γ ⊢[PRAAx] projects G X B P m m)
    (adj : Γ ⊢[PRAAx] matEq (metricAdjoint G M m) N m m)
    (forward : Γ ⊢[PRAAx] commutes M X m)
    (back : Γ ⊢[PRAAx] commutes N X m) :
    Γ ⊢[PRAAx] commutes M P m := by
  have p := metricAdjoint_eq_of_self_adjoint G P m nz pr.andE₁.andE₂
  have reverse := matEq_trans (matEq_symm (adjoint_congr G adj)) (metricAdjoint_invol G M m sym nz)
  have left := adjoint_product nz reverse p
  have both := adjoint_product nz p left
  exact matEq_trans (matEq_symm (invariant pr forward))
    (matEq_trans (matEq_symm (matMul_assoc P M P m m m m))
      (matEq_trans (matEq_symm both) (matEq_trans (adjoint_congr G (invariant pr back)) left)))

#print axioms commutation

end LeanProofs.IPRA.Analysis.RationalImageProjector
