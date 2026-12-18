import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRealRotationRows
import IPRADerivations.Core.InductTactics

/-! # Realification commutes with rationally weighted sums -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 20000

namespace LeanProofs.IPRA.Analysis.RationalRealification

open_ipra
open RationalBlockTriangular (zeroMat matAdd matAdd_congr_matEq)
open RationalGreedySubspaceSelection (matSum_zero matSum_succ)
open RationalKroneckerProduct (matKron_scale_left)
open RationalLocalExceptional (scaleMat_add)
open RationalLocalInversion (scaleMat scaleMat_congr_matEq)
open RationalMatrixAlgebra
open RationalMatrixAverages (weighted weighted_at subst_weighted)
open RationalMatrixTraceAndProjectors (matSub_self)

variable {n : ℕ} {Γ : List (Fm PTm n)} {V X Y : PTm 2} {N s v x y : PTm n}

theorem realify_zero (m s : PTm n) :
    Γ ⊢[PRAAx] matEq (realify (zeroMat m s) (zeroMat m s) m s)
      (zeroMat (m*two) (s*two)) (m*two) (s*two) := by
  let Z := zeroMat m s
  exact matEq_trans (realify_congr (matEq_symm (matSub_self Z m s)) (matEq_symm (matSub_self Z m s)))
    (matEq_trans (matEq_symm (realify_sub _ _ _ _ _ _)) (matSub_self _ _ _))

theorem realify_scale (a A B m s : PTm n) :
    Γ ⊢[PRAAx] matEq (scaleMat a (realify A B m s) (m*two) (s*two))
      (realify (scaleMat a A m s) (scaleMat a B m s) m s) (m*two) (s*two) :=
  matEq_trans (scaleMat_add _ _ _ _ _) (matEq_symm
    (matAdd_congr_matEq (matKron_scale_left _ _ _ _ _ _ _) (matKron_scale_left _ _ _ _ _ _ _)))

private theorem weighted_step (c F : PTm 2) (i w x m : PTm n) :
    Γ ⊢[PRAAx] matEq (weighted c F (succ i) w x m)
      (matAdd (weighted c F i w x m) (scaleMat (inst2 c i w) (inst2 F i x) m m) m m) m m :=
  matEq_trans (matSum_succ _ _ _ _)
    (matAdd_congr_matEq (matEq_refl _ _ _) (matEq_of_eq (weighted_at _ _ _ _ _ _)))

theorem realify_weighted (c : PTm 2) (w : PTm n)
    (h : Γ ⊢[PRAAx] pairedRows V X Y s N v x y) :
    Γ ⊢[PRAAx] matEq (weighted c V N w v (s*two))
      (realify (weighted c X N w x s) (weighted c Y N w y s) s s) (s*two) (s*two) := by
  ipra_binduct_upto N using [subst_matEq,subst_realify,subst_weighted]
  · exact matEq_trans (matSum_zero _ _ _) (matEq_symm (matEq_trans
      (realify_congr (matSum_zero _ _ _) (matSum_zero _ _ _)) (realify_zero s s)))
  · ipra_step [ih,hi] with [h] using [subst_matEq,subst_realify,subst_weighted,subst_pairedRows]
    refine matEq_trans (weighted_step _ _ _ _ _ _) ?_
    refine matEq_trans (matAdd_congr_matEq ih (matEq_trans
      (scaleMat_congr_matEq (RationalDivision.rationalEq_refl _) (pairedRows_at h hi)) (realify_scale _ _ _ _ _))) ?_
    exact matEq_trans (realify_add _ _ _ _ _ _) (matEq_symm
      (realify_congr (weighted_step _ _ _ _ _ _) (weighted_step _ _ _ _ _ _)))

#print axioms realify_scale
#print axioms realify_weighted

end LeanProofs.IPRA.Analysis.RationalRealification
