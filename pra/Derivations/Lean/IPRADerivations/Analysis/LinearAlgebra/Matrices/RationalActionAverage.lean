import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixReindex
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalNaturalScaling
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalProjectionCommutation
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrbitSecondMoment

/-! # Averaging a finite family of left translations

Left multiplication permutes the summands. Consequently the action
sum squares to the order times itself, its average is idempotent, and
it commutes with every operator commuting with the action. -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 14500

namespace LeanProofs.IPRA.Analysis.RationalProjectedEnergy

open_ipra
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open RationalBlockTriangular (matMul_zero_left matAdd_congr_matEq)
open RationalCyclicAction (commutes subst_commutes commute_scale commute_zero commute_add commute_congr)
open RationalDivision (rationalEq_refl)
open RationalGreedySubspaceSelection (matSum matSum_zero matSum_succ subst_matSum matAvg)
open RationalIndependentColumns (idempotent)
open RationalLocalExceptional (matMul_add_left)
open RationalLocalInversion (scaleMat subst_scaleMat scaleMat_mul_left scaleMat_mul_right
  scaleMat_congr_matEq)
open RationalMatrixAlgebra
open RationalMatrixFamilies (sum_left corresponds)
open RationalNaturalScaling (scale_zero scale_succ divide_scale)

variable {n : ℕ} {Γ : List (Fm PTm n)} {U p q : PTm 2} {N m x y i E : PTm n}

theorem action_sum_fixed (h : Γ ⊢[PRAAx] leftAction U p q N m x y)
    (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] matEq (matMul (inst2 U i x) (matSum U N x m) m m m) (matSum U N x m) m m := by
  have t := action_at h hi
  have c : Γ ⊢[PRAAx] corresponds U U p (inst2 U i x) m N x x (pairT i y) := by
    unfold corresponds
    ipra_enter [hj] using [subst_matEq,subst_matMul,subst_inst2,subst_pairT]
    exact t.andE₂.allOpen.wk.impE hj
  exact matEq_symm (sum_left t.andE₁ c)

private theorem partial_fixed (h : Γ ⊢[PRAAx] leftAction U p q N m x y) (j : PTm n) :
    Γ ⊢[PRAAx] le j N ⟶ matEq (matMul (matSum U j x m) (matSum U N x m) m m m)
      (scaleMat (natCode j) (matSum U N x m) m m) m m := by
  ipra_binduct j using [subst_matEq,subst_matMul,subst_matSum,subst_scaleMat,subst_natCode]
  · refine .impI ?_
    refine matEq_trans (matMul_congr_left _ m m m (matSum_zero U x m)) ?_
    exact matEq_trans (matMul_zero_left m m m _) (matEq_symm (scale_zero _ _ _))
  · ipra_step [ih] with [h] using [subst_leftAction,subst_matEq,subst_matMul,
      subst_matSum,subst_scaleMat,subst_natCode]
    refine .impI ?_
    refine matEq_trans (matMul_congr_left _ _ _ _ (matSum_succ U _ _ _)) ?_
    refine matEq_trans (matMul_add_left _ _ _ _ _ _) ?_
    exact matEq_trans (matAdd_congr_matEq (ih.wk.impE (le_of_lt Prf.hyp0))
      (action_sum_fixed h.wk Prf.hyp0)) (scale_succ _ _ _ _)

theorem action_sum_square (h : Γ ⊢[PRAAx] leftAction U p q N m x y) :
    let S := matSum U N x m
    Γ ⊢[PRAAx] matEq (matMul S S m m m) (scaleMat (natCode N) S m m) m m :=
  (partial_fixed h N).impE (le_refl _)

theorem average_idempotent (hn : Γ ⊢[PRAAx] le one N)
    (h : Γ ⊢[PRAAx] leftAction U p q N m x y) :
    Γ ⊢[PRAAx] idempotent (matAvg U N x m) m := by
  let S := matSum U N x m
  let t := RationalDivision.reciprocal (natCode N)
  have e := matEq_trans (scaleMat_mul_left (Γ := Γ) t S S m m m)
    (matEq_trans (scaleMat_congr_matEq (rationalEq_refl t) (action_sum_square h))
      (divide_scale N S m m hn))
  exact matEq_trans (scaleMat_mul_right t S _ m m m)
    (scaleMat_congr_matEq (rationalEq_refl t) e)

theorem commute_matSum (h : Γ ⊢[PRAAx] preserves U E N m x) :
    Γ ⊢[PRAAx] commutes E (matSum U N x m) m := by
  ipra_binduct_upto N using [subst_commutes,subst_matSum]
  · exact commute_congr (matSum_zero _ _ _) (commute_zero _ _)
  · ipra_step [ih,hi] with [h] using [subst_preserves,subst_commutes,subst_matSum]
    exact commute_congr (matSum_succ _ _ _ _) (commute_add ih (preserves_at h hi))

theorem commute_average (h : Γ ⊢[PRAAx] preserves U E N m x) :
    Γ ⊢[PRAAx] commutes E (matAvg U N x m) m :=
  commute_scale _ (commute_matSum h)

#print axioms action_sum_fixed
#print axioms action_sum_square
#print axioms average_idempotent
#print axioms commute_matSum
#print axioms commute_average

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy
