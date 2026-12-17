import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixSumSplit
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrbitComparison
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTableExt

/-! # Agreement of the codes of cross Gram matrices

Entrywise rational equality of the approximating matrices preserves
the actual codes used to clear denominators in the defect estimate. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 19000

namespace LeanProofs.IPRA.Analysis.RationalMatrixFamilies

open_ipra
open GaussianPolynomialDeterminantTerms (cell)
open RationalMatrixAlgebra
open RationalMatrixAverages (defectBody defectData defect_at subst_defectData)
open RationalMatrixTraceAndProjectors (matSub_congr_matEq)
open RationalMetricTraceInequalities (hsInner_congr_matEq)
open RationalTableExt (table_ext sameCells sameList)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {X Y V W : PTm 2} {N s x y v w : PTm n}

private theorem cross_cell (G H : PTm n) {i j : PTm n}
    (left : Γ ⊢[PRAAx] agrees X V N x v s) (right : Γ ⊢[PRAAx] agrees Y W N y w s)
    (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] cell (cross X Y G H s N x y) i j ≐ cell (cross V W G H s N v w) i j :=
  (cross_at X Y G H s x y hi hj).eqTrans
    ((hsInner_congr_matEq (agrees_at left hi) (agrees_at right hj)).eqTrans
      (cross_at V W G H s v w hi hj).eqSymm)

theorem cross_agrees (G H : PTm n)
    (left : Γ ⊢[PRAAx] agrees X V N x v s) (right : Γ ⊢[PRAAx] agrees Y W N y w s) :
    Γ ⊢[PRAAx] cross X Y G H s N x y ≐ cross V W G H s N v w := by
  have cells : Γ ⊢[PRAAx] sameCells (cross X Y G H s N x y) (cross V W G H s N v w) N N := by
    unfold sameCells sameList
    ipra_enter [hi,hj] with [left,right] using [subst_cross,subst_agrees]
    exact cross_cell _ _ left right hi hj
  exact table_ext _ _ _ _ _ _ cells

theorem defect_agrees (U : PTm 2) (L R m a : PTm n) (h : Γ ⊢[PRAAx] agrees X V N x v s) :
    Γ ⊢[PRAAx] agrees (defectBody U X) (defectBody U V) N
      (defectData L R s m a x) (defectData L R s m a v) s := by
  unfold agrees
  ipra_enter [hi] with [h] using [subst_agrees,subst_matEq,subst_inst2,subst_defectData]
  exact matEq_trans (matEq_of_eq (defect_at U X _ _ _ _ _ _ _)) (matEq_trans
    (matSub_congr_matEq (matEq_refl _ _ _) (agrees_at h hi))
    (matEq_of_eq (defect_at U V _ _ _ _ _ _ _).eqSymm))

#print axioms cross_agrees
#print axioms defect_agrees

end LeanProofs.IPRA.Analysis.RationalMatrixFamilies
