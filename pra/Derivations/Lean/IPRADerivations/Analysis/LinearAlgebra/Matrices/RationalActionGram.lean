import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSampledAction

/-! # The Gram matrix of a sum of isometries

Every summand fixes the action sum S on the left. Its transpose
therefore fixes GS. Summing this identity gives SᵀGS = N GS for
any preserved form G, including a degenerate one. -/

set_option autoImplicit false
set_option maxHeartbeats 460000

namespace LeanProofs.IPRA.Analysis.RationalProjectedEnergy

open_ipra
open GaussianRationalRowIndependence (transpose subst_transpose)
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open RationalBlockTriangular (matAdd_congr_matEq matMul_zero_left transpose_zeroMat)
open RationalGreedySubspaceSelection (matSum matSum_zero matSum_succ subst_matSum)
open RationalIndependentColumns (isometries subst_isometries isometry_at)
open RationalLocalExceptional (matMul_add_left)
open RationalLocalInversion (scaleMat subst_scaleMat)
open RationalLocalOptimalCarry (transpose_congr_matEq)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (transpose_matAdd)
open RationalMetricTraceInequalities (isMetricIsometry subst_isMetricIsometry)
open RationalNaturalScaling (scale_zero scale_succ)
open RationalSignedPairing (moved moved_at)

variable {n : ℕ} {Γ : List (Fm PTm n)} {U p q t : PTm 2}
  {N m x y G i M z A S : PTm n}

theorem sampled_isometries (iso : Γ ⊢[PRAAx] isometries U G N m x)
    (h : Γ ⊢[PRAAx] inInterval t M N z) :
    Γ ⊢[PRAAx] isometries (moved t U) G M m (pairT z x) := by
  unfold isometries
  ipra_enter [hi] with [iso,h] using [subst_isometries,subst_inInterval,subst_inst2,
    subst_isMetricIsometry,subst_pairT]
  ipra_rw [moved_at] using [subst_isMetricIsometry]
  exact isometry_at iso (interval_at h hi)

theorem transpose_fixed (iso : Γ ⊢[PRAAx] isMetricIsometry G A m)
    (h : Γ ⊢[PRAAx] matEq (matMul A S m m m) S m m) :
    Γ ⊢[PRAAx] matEq (matMul (transpose A m m) (matMul G S m m m) m m m) (matMul G S m m m) m m := by
  refine matEq_trans (matEq_symm (matMul_assoc _ _ _ _ _ _ _)) ?_
  refine matEq_trans (matMul_congr_right _ _ _ _ (matEq_symm h)) ?_
  exact matEq_trans (matEq_symm (matMul_assoc _ _ _ _ _ _ _)) (matMul_congr_left _ _ _ _ iso)

theorem action_sum_gram (act : Γ ⊢[PRAAx] leftAction U p q N m x y)
    (iso : Γ ⊢[PRAAx] isometries U G N m x) :
    let S := matSum U N x m
    let GS := matMul G S m m m
    Γ ⊢[PRAAx] matEq (matMul (transpose S m m) GS m m m) (scaleMat (natCode N) GS m m) m m := by
  dsimp only
  have step (j : PTm n) : Γ ⊢[PRAAx] le j N ⟶ matEq
      (matMul (transpose (matSum U j x m) m m) (matMul G (matSum U N x m) m m m) m m m)
      (scaleMat (natCode j) (matMul G (matSum U N x m) m m m) m m) m m := by
    ipra_binduct j using [subst_matEq,subst_matMul,subst_matSum,subst_transpose,subst_scaleMat,subst_natCode]
    · refine .impI ?_
      have z := matEq_trans (transpose_congr_matEq (matSum_zero (Γ := Γ) U x m)) (transpose_zeroMat _ _)
      exact matEq_trans (matMul_congr_left _ _ _ _ z.wk)
        (matEq_trans (matMul_zero_left _ _ _ _) (matEq_symm (scale_zero _ _ _)))
    · ipra_step [ih] with [act,iso] using [subst_leftAction,subst_isometries,subst_matEq,
        subst_matMul,subst_matSum,subst_transpose,subst_scaleMat,subst_natCode]
      refine .impI ?_
      refine matEq_trans (matMul_congr_left _ _ _ _ (transpose_congr_matEq (matSum_succ _ _ _ _))) ?_
      refine matEq_trans (matMul_congr_left _ _ _ _ (transpose_matAdd _ _ _ _)) ?_
      refine matEq_trans (matMul_add_left _ _ _ _ _ _) ?_
      exact matEq_trans (matAdd_congr_matEq (ih.wk.impE (le_of_lt Prf.hyp0))
        (transpose_fixed (isometry_at iso.wk Prf.hyp0) (action_sum_fixed act.wk Prf.hyp0)))
        (scale_succ _ _ _ _)
  exact (step N).impE (le_refl _)

#print axioms sampled_isometries
#print axioms transpose_fixed
#print axioms action_sum_gram

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy
