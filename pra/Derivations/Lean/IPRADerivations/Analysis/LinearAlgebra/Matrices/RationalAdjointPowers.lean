import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCyclicCommutation

/-! # Powers of scaled adjoint pairs

Use G S = δ Tᵀ G directly. Composition reverses the order of the
unscaled factors and multiplies their scalars. This works for
singular G and for arbitrary rational δ, including zero. -/

set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 14000

namespace LeanProofs.IPRA.Analysis.RationalMetricTraceInequalities

open_ipra
open GaussianRationalRowIndependence (transpose subst_transpose)
open RationalArithmetic (multiply)
open RationalCyclicAction (power subst_power power_zero power_succ commute_power)
open RationalMatrixAlgebra
open RationalMatrixScaling (scaleMat subst_scaleMat scaleMat_one scaleMat_scaleMat)

variable {n : ℕ} {Γ : List (Fm PTm n)} {G T S U V δ ε m : PTm n}

def scaledAdjoint (G T S δ m : PTm n) :=
  matEq (matMul G S m m m) (scaleMat δ (matMul (transpose T m m) G m m m) m m) m m

ipra_subst scaledAdjoint [subst_matEq,subst_matMul,subst_scaleMat,subst_transpose]

theorem scaledAdjoint_mul (h : Γ ⊢[PRAAx] scaledAdjoint G T S δ m)
    (k : Γ ⊢[PRAAx] scaledAdjoint G U V ε m) :
    Γ ⊢[PRAAx] scaledAdjoint G (matMul U T m m m) (matMul S V m m m) (multiply δ ε) m := by
  unfold scaledAdjoint at h k ⊢
  refine matEq_trans ?_ (scaleMat_scaleMat δ ε _ m m)
  ipra_mat_expr [h,k]

theorem scaledAdjoint_power (i : PTm n) (h : Γ ⊢[PRAAx] scaledAdjoint G T S δ m) :
    Γ ⊢[PRAAx] scaledAdjoint G (power T m i) (power S m i)
      (RationalScalarPowerGaussianEmbedding.power δ i) m := by
  ipra_binduct i using [subst_scaledAdjoint,subst_power,RationalScalarPowerGaussianEmbedding.subst_power]
  · ipra_rw* [power_zero,RationalScalarPowerGaussianEmbedding.power_zero] using [subst_scaledAdjoint]
    exact matEq_trans (selfAdjoint_id _ _) (matEq_symm (scaleMat_one _ _ _))
  · ipra_step [ih] with [h] using [subst_scaledAdjoint,subst_power,RationalScalarPowerGaussianEmbedding.subst_power]
    ipra_rw* [power_succ,RationalScalarPowerGaussianEmbedding.power_succ] using [subst_scaledAdjoint]
    ipra_scope j sh Δ shifting [S,m]
    have c := commute_power (Γ := Δ) (A := S') (T := S') (m := m') j (matEq_refl _ _ _)
    exact matEq_trans (matMul_congr_right _ _ _ _ c) (scaledAdjoint_mul ih h)

#print axioms scaledAdjoint_mul
#print axioms scaledAdjoint_power

end LeanProofs.IPRA.Analysis.RationalMetricTraceInequalities
